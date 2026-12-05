import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter3.OscillationMeasureZero
import TratadoIntegracion.Chapter3.LebesgueVitaliCantor
import TratadoIntegracion.Chapter3.MultipleRiemann
import TratadoIntegracion.Chapter4.SmithVolterraCantor

/-!
# Capítulo 5, Sección 5.5 — La medida exterior y la medida de Lebesgue en `ℝ` y `ℝⁿ`

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §5.5
de `TINT-C05 v1.0.0`:

- `TINT-DEF-00022` (§5.5.1, `choice-use: none`): Medida exterior de Lebesgue `λ_n*`,
  conjuntos Lebesgue-medibles `ℒ(ℝⁿ) := ℳ(λ_n*)` y medida de Lebesgue `λ_n`.
- `TINT-PRO-00027` (§5.5.2, `choice-use: AC_omega`): `λ_n*` es una medida exterior en `ℝⁿ`
  (usando la biyección triangular de `TINT-THM-00022`) y equivale en los conjuntos nulos de `ℝ`
  a la medida nula elemental `TINT_DEF_00007_HasElementalMeasureZero`.
- `TINT-LEM-00008` (§5.5.3, `choice-use: none`): Subaditividad finita del volumen elemental
  de cajas en `ℝⁿ` mediante rejillas producto de `MultipleRiemann.lean`.
- `TINT-THM-00025` (§5.5.4, `choice-use: AC_omega`): `λ_n*(Q) = vol(Q)` para cajas cerradas,
  abiertas y semiabiertas, inclusión `ℬ(ℝⁿ) ⊆ ℒ(ℝⁿ)`, completitud, `σ`-finitud y extensión
  exacta del contenido de Peano–Jordan (`TINT-DEF-00009`, `TINT-THM-00015`).
- `TINT-COR-00006` (§5.5.5, `choice-use: AC_omega`): Medida de Lebesgue de `ℚ` (`0`), del
  conjunto ternario de Cantor `C` (`0`) y del conjunto de Smith–Volterra–Cantor `K` (`1/2`,
  no Jordan-medible).

Sin importaciones de teoría de la medida, reales extendidos preconstruidos ni integración
de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter5.LebesgueMeasure

open Function
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter3
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter4.SmithVolterraCantor
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory

/-! ### `TINT-DEF-00022` (§5.5.1): Medida exterior de Lebesgue `λ_n*` -/

/-- Conjunto abierto asociado a una caja abierta admisible `Option (Rect n)` (`none ↦ ∅`). -/
def TINT_DEF_00022_boxSet {n : ℕ} : Option (TINT_DEF_00008_Rect n) → Set (Fin n → ℝ)
  | none => ∅
  | some R => R.toOpenSet

/-- Volumen elemental en `[0, +∞]` asociado a `Option (Rect n)` (`none ↦ 0`). -/
noncomputable def TINT_DEF_00022_boxVol {n : ℕ} :
    Option (TINT_DEF_00008_Rect n) → TINT_DEF_00015_NNExtReal
  | none => 0
  | some R => finite R.vol (le_of_lt R.vol_pos)

/-- `TINT-DEF-00022`: Medida exterior de Lebesgue `λ_n*(E)` en `ℝⁿ` como ínfimo de las
series de volúmenes de cubrimientos numerables por cajas abiertas (o `∅`). -/
noncomputable def TINT_DEF_00022_lebesgueOuterVal {n : ℕ} (E : Set (Fin n → ℝ)) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnInf
    { s | ∃ U : ℕ → Option (TINT_DEF_00008_Rect n),
        E ⊆ (⋃ k, TINT_DEF_00022_boxSet (U k)) ∧
        s = TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) }

/-- Equivalencia canónica `ℝ ≃ (Fin 1 → ℝ)` para trabajar indistintamente en `ℝ` y `ℝ¹`. -/
def TINT_DEF_00022_embed1D : ℝ ≃ (Fin 1 → ℝ) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; rw [Fin.eq_zero i]

/-! ### `TINT-PRO-00027` (§5.5.2, `choice-use: AC_omega`): `λ_n*` es medida exterior y nulos -/

private lemma lebesgueOuterVal_empty (n : ℕ) :
    TINT_DEF_00022_lebesgueOuterVal (∅ : Set (Fin n → ℝ)) = 0 := by
  refine le_antisymm ?_ (zero_le _)
  have hmem : (0 : TINT_DEF_00015_NNExtReal) ∈
      { s | ∃ U : ℕ → Option (TINT_DEF_00008_Rect n),
          (∅ : Set (Fin n → ℝ)) ⊆ (⋃ k, TINT_DEF_00022_boxSet (U k)) ∧
          s = TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) } :=
    ⟨fun _ => none, Set.empty_subset _, TINT_DEF_00016_extSeries_zero.symm⟩
  exact nnInf_le hmem

private lemma lebesgueOuterVal_mono {n : ℕ} {A B : Set (Fin n → ℝ)} (hAB : A ⊆ B) :
    TINT_DEF_00022_lebesgueOuterVal A ≤ TINT_DEF_00022_lebesgueOuterVal B := by
  refine nnInf_mono ?_
  rintro s ⟨U, hcov, rfl⟩
  exact ⟨U, hAB.trans hcov, rfl⟩

private lemma lebesgueOuterVal_iUnion_le {n : ℕ} (E : ℕ → Set (Fin n → ℝ)) :
    TINT_DEF_00022_lebesgueOuterVal (⋃ m, E m) ≤
      TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueOuterVal (E m)) := by
  by_cases hinf : TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueOuterVal (E m)) = posInf
  · rw [hinf]; exact le_posInf _
  · have hsum_fin : TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueOuterVal (E m)) < posInf :=
      ne_posInf_iff_lt_posInf.mp hinf
    obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hsum_fin
    have hE_fin : ∀ m, TINT_DEF_00022_lebesgueOuterVal (E m) < posInf := fun m =>
      lt_of_le_of_lt (TINT_DEF_00016_term_le_extSeries (fun k => TINT_DEF_00022_lebesgueOuterVal (E k)) m) hsum_fin
    -- Basta probar `λ_n*(⋃_m E_m) ≤ S + ε` para todo `ε > 0`
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        TINT_DEF_00022_lebesgueOuterVal (⋃ m, E m) ≤ ofReal (S + ε) := by
      intro ε hε
      -- Invocación explícita de `AC_omega`: para cada `m`, existe un cubrimiento casi óptimo `U_m`
      have hex_cov : ∀ m : ℕ, ∃ U : ℕ → Option (TINT_DEF_00008_Rect n),
          E m ⊆ (⋃ k, TINT_DEF_00022_boxSet (U k)) ∧
          TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) <
            TINT_DEF_00022_lebesgueOuterVal (E m) +
              finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity) := by
        intro m
        obtain ⟨rm, hrm, hEm⟩ := (lt_posInf_iff_exists_finite _).mp (hE_fin m)
        have hlt : TINT_DEF_00022_lebesgueOuterVal (E m) <
            TINT_DEF_00022_lebesgueOuterVal (E m) +
              finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity) := by
          rw [hEm, finite_add_finite]
          show rm < rm + ε * (1 / 2 : ℝ) ^ (m + 1)
          have hpos : 0 < ε * (1 / 2 : ℝ) ^ (m + 1) := by positivity
          linarith
        obtain ⟨_, ⟨U, hcov, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
        exact ⟨U, hcov, hUlt⟩
      classical
      let U : ℕ → ℕ → Option (TINT_DEF_00008_Rect n) := fun m => (hex_cov m).choose
      have hU_cov : ∀ m, E m ⊆ ⋃ k, TINT_DEF_00022_boxSet (U m k) := fun m =>
        (hex_cov m).choose_spec.1
      have hU_sum : ∀ m,
          TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U m k)) ≤
            TINT_DEF_00022_lebesgueOuterVal (E m) +
              finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity) := fun m =>
        le_of_lt (hex_cov m).choose_spec.2
      -- Emparejamiento biyectivo canónico `φ := κ⁻¹ : ℕ ≃ ℕ × ℕ` del Teorema 5.2.5(4)
      let φ : ℕ ≃ ℕ × ℕ := TINT_THM_00022_cantorEquiv.symm
      let W : ℕ → Option (TINT_DEF_00008_Rect n) := fun r => U (φ r).1 (φ r).2
      have hW_cov : (⋃ m, E m) ⊆ ⋃ r, TINT_DEF_00022_boxSet (W r) := by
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
          have h1 : HasSum (fun m : ℕ => (ε / 2) * (1 / 2 : ℝ) ^ m) ((ε / 2) * 2) :=
            h0.mul_left (ε / 2)
          have h2 : (ε / 2) * 2 = ε := by ring
          rw [h2] at h1
          refine h1.congr_fun fun m => ?_
          rw [pow_succ]; ring
        rw [extSeries_ofReal_eq_tsum (fun m => by positivity) hhas.summable, hhas.tsum_eq,
            ofReal_of_nonneg (le_of_lt hε)]
      calc TINT_DEF_00022_lebesgueOuterVal (⋃ m, E m)
          ≤ TINT_DEF_00016_extSeries (fun r => TINT_DEF_00022_boxVol (W r)) :=
              nnInf_le ⟨W, hW_cov, rfl⟩
        _ = TINT_DEF_00016_extSeries
              (fun m => TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U m k))) :=
              (TINT_THM_00022_discrete_tonelli
                (fun m k => TINT_DEF_00022_boxVol (U m k)) φ).2.symm
        _ ≤ TINT_DEF_00016_extSeries
              (fun m => TINT_DEF_00022_lebesgueOuterVal (E m) +
                finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)) :=
              TINT_THM_00022_mono hU_sum
        _ = TINT_DEF_00016_extSeries (fun m => TINT_DEF_00022_lebesgueOuterVal (E m)) +
              TINT_DEF_00016_extSeries
                (fun m => finite (ε * (1 / 2 : ℝ) ^ (m + 1)) (by positivity)) :=
              TINT_THM_00022_add _ _
        _ = finite S hS + finite ε (le_of_lt hε) := by rw [hSeq, hgeo]
        _ = ofReal (S + ε) := (ofReal_of_nonneg (by linarith)).symm
    rw [hSeq]
    have hfinU : TINT_DEF_00022_lebesgueOuterVal (⋃ m, E m) < posInf :=
      lt_of_le_of_lt (hle_eps 1 zero_lt_one) (finite_lt_posInf _ _)
    obtain ⟨Uval, hUval, hUeq⟩ := (lt_posInf_iff_exists_finite _).mp hfinU
    rw [hUeq]
    show Uval ≤ S
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle_eps ε hε
    rw [hUeq, ofReal_of_nonneg (by linarith)] at h1
    exact h1

/-- `TINT-PRO-00027` (`choice-use: AC_omega`): `λ_n*` es una medida exterior sobre `ℝⁿ`. -/
noncomputable def TINT_PRO_00027_lebesgueOuter (n : ℕ) :
    TINT_DEF_00021_OuterMeasure (Fin n → ℝ) where
  toFun := TINT_DEF_00022_lebesgueOuterVal
  empty := lebesgueOuterVal_empty n
  mono := lebesgueOuterVal_mono
  iUnion_le := lebesgueOuterVal_iUnion_le

/-- `TINT-DEF-00022`: `σ`-álgebra `ℒ(ℝⁿ) := ℳ(λ_n*)` de conjuntos Lebesgue-medibles. -/
noncomputable def TINT_DEF_00022_lebesgueSigma (n : ℕ) :
    TINT_DEF_00017_SigmaAlgebra (Fin n → ℝ) :=
  TINT_THM_00024_caratheodorySigma (TINT_PRO_00027_lebesgueOuter n)

/-- `TINT-DEF-00022`: Medida de Lebesgue `n`-dimensional `λ_n` sobre `(ℝⁿ, ℒ(ℝⁿ))`. -/
noncomputable def TINT_DEF_00022_lebesgueMeasure (n : ℕ) :
    TINT_DEF_00020_Measure (TINT_DEF_00022_lebesgueSigma n) :=
  TINT_THM_00024_caratheodoryMeasure (TINT_PRO_00027_lebesgueOuter n)

/-- Medida exterior de Lebesgue 1-dimensional `λ*` sobre `ℝ` (vía `embed1D`). -/
noncomputable def TINT_DEF_00022_lebesgueOuter1D : TINT_DEF_00021_OuterMeasure ℝ where
  toFun E := TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' E)
  empty := by simp [(TINT_PRO_00027_lebesgueOuter 1).empty]
  mono hAB := (TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hAB)
  iUnion_le E := by
    rw [Set.image_iUnion]
    exact (TINT_PRO_00027_lebesgueOuter 1).iUnion_le _

/-- `σ`-álgebra `ℒ(ℝ)` y medida `λ₁` sobre `ℝ`. -/
noncomputable def TINT_DEF_00022_lebesgueSigma1D : TINT_DEF_00017_SigmaAlgebra ℝ :=
  TINT_THM_00024_caratheodorySigma TINT_DEF_00022_lebesgueOuter1D

noncomputable def TINT_DEF_00022_lebesgueMeasure1D :
    TINT_DEF_00020_Measure TINT_DEF_00022_lebesgueSigma1D :=
  TINT_THM_00024_caratheodoryMeasure TINT_DEF_00022_lebesgueOuter1D

/-- `TINT-PRO-00027` (Parte 3a): En `ℝ`, `λ₁*(E) = 0` si y sólo si `E` tiene medida nula
elemental (Definición 3.2.3). -/
theorem TINT_PRO_00027_null_iff_elementalMeasureZero (E : Set ℝ) :
    TINT_DEF_00022_lebesgueOuter1D E = 0 ↔ TINT_DEF_00007_HasElementalMeasureZero E := by
  constructor
  · intro h0 ε hε
    have hlt : TINT_DEF_00022_lebesgueOuterVal (TINT_DEF_00022_embed1D '' E) <
        finite (ε / 2) (by linarith) := by
      change TINT_DEF_00022_lebesgueOuter1D E < finite (ε / 2) (by linarith)
      rw [h0, zero_def]
      exact half_pos hε
    obtain ⟨_, ⟨U, hcov, rfl⟩, hUlt⟩ := exists_lt_of_nnInf_lt hlt
    let a : ℕ → ℝ := fun k => match U k with
      | some R => R.lower 0
      | none => 0
    let b : ℕ → ℝ := fun k => match U k with
      | some R => R.upper 0
      | none => ε * (1 / 2 : ℝ) ^ (k + 2)
    have hab : ∀ k, a k < b k := fun k => by
      dsimp only [a, b]
      cases h : U k with
      | some R => exact R.lt 0
      | none => positivity
    have hcov' : E ⊆ ⋃ k, Set.Ioo (a k) (b k) := by
      intro x hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov ⟨x, hx, rfl⟩)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [a, b]
      cases h : U k with
      | none => rw [h] at hxk; exact False.elim hxk
      | some R =>
        rw [h] at hxk
        exact hxk 0
    have hle_term : ∀ k, ofReal (b k - a k) ≤
        TINT_DEF_00022_boxVol (U k) + finite (ε * (1 / 2 : ℝ) ^ (k + 2)) (by positivity) := by
      intro k
      dsimp only [a, b]
      cases h : U k with
      | some R =>
        have hvol : R.vol = R.upper 0 - R.lower 0 := by simp [TINT_DEF_00008_Rect.vol]
        rw [ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (R.lt 0)))]
        simp only [TINT_DEF_00022_boxVol, hvol]
        exact le_add_right _ _
      | none =>
        rw [sub_zero, ofReal_of_nonneg (by positivity)]
        simp [TINT_DEF_00022_boxVol]
    have hgeo : TINT_DEF_00016_extSeries
        (fun k => finite (ε * (1 / 2 : ℝ) ^ (k + 2)) (by positivity)) =
        finite (ε / 2) (by linarith) := by
      have hrew : (fun k : ℕ => finite (ε * (1 / 2 : ℝ) ^ (k + 2)) (by positivity)) =
          (fun k : ℕ => ofReal (ε * (1 / 2 : ℝ) ^ (k + 2))) :=
        funext fun k => (ofReal_of_nonneg (by positivity)).symm
      rw [hrew]
      have hhas : HasSum (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 2)) (ε / 2) := by
        have h0 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
          have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
          have hv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
          rwa [hv] at h
        have h1 := h0.mul_left (ε / 4)
        have h2 : (ε / 4) * 2 = ε / 2 := by ring
        rw [h2] at h1
        refine h1.congr_fun fun k => ?_
        rw [pow_succ, pow_succ]; ring
      rw [extSeries_ofReal_eq_tsum (fun k => by positivity) hhas.summable, hhas.tsum_eq,
          ofReal_of_nonneg (by linarith)]
    have hser_lt : TINT_DEF_00016_extSeries (fun k => ofReal (b k - a k)) <
        finite ε (le_of_lt hε) := by
      have h1 : TINT_DEF_00016_extSeries (fun k => ofReal (b k - a k)) ≤
          TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) +
            finite (ε / 2) (by linarith) := by
        rw [← hgeo, ← TINT_THM_00022_add]
        exact TINT_THM_00022_mono hle_term
      have h2 : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) +
          finite (ε / 2) (by linarith) < finite (ε / 2) (by linarith) + finite (ε / 2) (by linarith) := by
        obtain ⟨r, hr, hrEq⟩ :=
          (lt_posInf_iff_exists_finite _).mp (lt_trans hUlt (finite_lt_posInf _ _))
        rw [hrEq] at hUlt ⊢
        show r + ε / 2 < ε / 2 + ε / 2
        have hlt_r : r < ε / 2 := hUlt
        linarith
      have h3 : finite (ε / 2) (by linarith) + finite (ε / 2) (by linarith) =
          finite ε (le_of_lt hε) := ext_finite (by ring)
      exact lt_of_le_of_lt h1 (h3 ▸ h2)
    have ⟨hsumm, htsum⟩ := summable_of_extSeries_lt_posInf
      (fun k => sub_nonneg.mpr (le_of_lt (hab k))) (lt_trans hser_lt (finite_lt_posInf _ _))
    refine ⟨a, b, hab, hcov', hsumm, ?_⟩
    rw [htsum, ofReal_of_nonneg (tsum_nonneg fun k => sub_nonneg.mpr (le_of_lt (hab k)))] at hser_lt
    exact hser_lt
  · intro hmz
    refine le_antisymm ?_ (zero_le _)
    have hle_eps : ∀ ε : ℝ, 0 < ε → TINT_DEF_00022_lebesgueOuter1D E ≤ ofReal ε := by
      intro ε hε
      obtain ⟨a, b, hab, hcov, hsumm, hlt⟩ := hmz ε hε
      let U : ℕ → Option (TINT_DEF_00008_Rect 1) := fun k =>
        some ⟨fun _ => a k, fun _ => b k, fun _ => hab k⟩
      have hcov' : TINT_DEF_00022_embed1D '' E ⊆ ⋃ k, TINT_DEF_00022_boxSet (U k) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hx)
        exact Set.mem_iUnion.mpr ⟨k, fun _ => hxk⟩
      have hvol_eq : (fun k => TINT_DEF_00022_boxVol (U k)) =
          (fun k => ofReal (b k - a k)) := by
        ext k
        simp only [TINT_DEF_00022_boxVol, U, TINT_DEF_00008_Rect.vol, Fin.prod_univ_one]
        rw [ofReal_of_nonneg (sub_nonneg.mpr (le_of_lt (hab k)))]
      calc TINT_DEF_00022_lebesgueOuter1D E
          ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) :=
              nnInf_le ⟨U, hcov', rfl⟩
        _ = ofReal (∑' k, (b k - a k)) := by
              rw [hvol_eq]
              exact extSeries_ofReal_eq_tsum (fun k => sub_nonneg.mpr (le_of_lt (hab k))) hsumm
        _ ≤ ofReal ε := by
              rw [ofReal_of_nonneg (tsum_nonneg fun k => sub_nonneg.mpr (le_of_lt (hab k))),
                  ofReal_of_nonneg (le_of_lt hε)]
              exact le_of_lt hlt
    have hfin : TINT_DEF_00022_lebesgueOuter1D E < posInf :=
      lt_of_le_of_lt (hle_eps 1 zero_lt_one) (finite_lt_posInf _ _)
    obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    rw [hrEq, zero_def]
    show r ≤ 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle_eps ε hε
    rw [hrEq, ofReal_of_nonneg (le_of_lt hε)] at h1
    have h2 : r ≤ ε := h1
    linarith

/-- `TINT-PRO-00027` (Parte 3b): En cualquier dimensión `n ≥ 1`, todo conjunto numerable
tiene medida exterior `0` y es Lebesgue-medible. -/
theorem TINT_PRO_00027_countable_null {n : ℕ} (hn : 1 ≤ n) {E : Set (Fin n → ℝ)}
    (hE : E.Countable) :
    TINT_PRO_00027_lebesgueOuter n E = 0 ∧ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
  have h0 : TINT_PRO_00027_lebesgueOuter n E = 0 := by
    by_cases hne : E.Nonempty
    · obtain ⟨x, hxE⟩ := hE.exists_eq_range hne
      refine le_antisymm ?_ (zero_le _)
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          TINT_PRO_00027_lebesgueOuter n E ≤ ofReal ε := by
        intro ε hε
        let r : ℕ → ℝ := fun k => min (1 / 2) (ε * (1 / 2 : ℝ) ^ (k + 2))
        have hr_pos : ∀ k, 0 < r k := fun k => lt_min (by norm_num) (by positivity)
        let U : ℕ → Option (TINT_DEF_00008_Rect n) := fun k =>
          some ⟨fun i => x k i - r k, fun i => x k i + r k, fun i => by linarith [hr_pos k]⟩
        have hcov : E ⊆ ⋃ k, TINT_DEF_00022_boxSet (U k) := by
          intro y hy
          rw [hxE] at hy
          obtain ⟨k, rfl⟩ := hy
          refine Set.mem_iUnion.mpr ⟨k, fun i => ?_⟩
          exact ⟨by linarith [hr_pos k], by linarith [hr_pos k]⟩
        have hvol_le : ∀ k, TINT_DEF_00022_boxVol (U k) ≤
            ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) := by
          intro k
          simp only [TINT_DEF_00022_boxVol, U, TINT_DEF_00008_Rect.vol]
          rw [ofReal_of_nonneg (by positivity)]
          show (∏ i : Fin n, (x k i + r k - (x k i - r k))) ≤ ε * (1 / 2 : ℝ) ^ (k + 1)
          have h2r_le1 : 2 * r k ≤ 1 := by
            have := min_le_left (1 / 2 : ℝ) (ε * (1 / 2 : ℝ) ^ (k + 2)); linarith
          have h2r_nn : 0 ≤ 2 * r k := by linarith [hr_pos k]
          have hpow_aux : ∀ m : ℕ, (2 * r k) ^ (m + 1) ≤ 2 * r k := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ]
              nlinarith [pow_nonneg h2r_nn (m + 1)]
          have hpow_le : (2 * r k) ^ n ≤ 2 * r k := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
            rw [hm]
            exact hpow_aux m
          have hprod : (∏ i : Fin n, (x k i + r k - (x k i - r k))) = (2 * r k) ^ n := by
            have h1 : ∀ i : Fin n, x k i + r k - (x k i - r k) = 2 * r k := fun _ => by ring
            simp [h1]
          rw [hprod]
          have h2r_eps : 2 * r k ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
            have := min_le_right (1 / 2 : ℝ) (ε * (1 / 2 : ℝ) ^ (k + 2))
            have heq : 2 * (ε * (1 / 2 : ℝ) ^ (k + 2)) = ε * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]; ring
            linarith
          exact le_trans hpow_le h2r_eps
        have hhas : HasSum (fun k : ℕ => ε * (1 / 2 : ℝ) ^ (k + 1)) ε := by
          have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
          have hv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
          rw [hv] at h0
          have h1 := h0.mul_left (ε / 2)
          have h2 : (ε / 2) * 2 = ε := by ring
          rw [h2] at h1
          refine h1.congr_fun fun k => ?_
          rw [pow_succ]; ring
        calc TINT_PRO_00027_lebesgueOuter n E
            ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) :=
                nnInf_le ⟨U, hcov, rfl⟩
          _ ≤ TINT_DEF_00016_extSeries (fun k => ofReal (ε * (1 / 2 : ℝ) ^ (k + 1))) :=
                TINT_THM_00022_mono hvol_le
          _ = ofReal ε := by
                rw [extSeries_ofReal_eq_tsum (fun k => by positivity) hhas.summable, hhas.tsum_eq]
      have hfin : TINT_PRO_00027_lebesgueOuter n E < posInf :=
        lt_of_le_of_lt (hle_eps 1 zero_lt_one) (finite_lt_posInf _ _)
      obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hrEq, zero_def]
      show r ≤ 0
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := hle_eps ε hε
      rw [hrEq, ofReal_of_nonneg (le_of_lt hε)] at h1
      have h2 : r ≤ ε := h1
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact (TINT_PRO_00027_lebesgueOuter n).empty
  exact ⟨h0, (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 E h0⟩

/-! ### `TINT-LEM-00008` (§5.5.3, `choice-use: none`): Subaditividad finita del volumen de cajas -/

/-- Suma exacta de anchuras de los subintervalos de una partición 1D contenidos en `[u, v]`
cuando `u, v ∈ P.nodes`. -/
private lemma sum_widths_in_subinterval {A B u v : ℝ} {hAB : A < B}
    (P : TINT_DEF_00003_Partition A B hAB) (huv : u ≤ v)
    (hu : u ∈ P.nodes) (hv : v ∈ P.nodes) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => u ≤ P.leftPt k ∧ P.rightPt k ≤ v),
      P.width k = v - u := by
  obtain ⟨iu, hiu⟩ := P.exists_pts_eq hu
  obtain ⟨iv, hiv⟩ := P.exists_pts_eq hv
  have hiuv : iu ≤ iv := P.pts_strictMono.le_iff_le.mp (by rw [hiu, hiv]; exact huv)
  have hfilt : Finset.univ.filter (fun k : Fin P.n => u ≤ P.leftPt k ∧ P.rightPt k ≤ v) =
      Finset.univ.filter (fun k : Fin P.n => iu.val ≤ k.val ∧ k.val < iv.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hiu, ← hiv]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : iu ≤ k.castSucc := P.pts_strictMono.le_iff_le.mp h1
      have h2' : k.succ ≤ iv := P.pts_strictMono.le_iff_le.mp h2
      exact ⟨h1', h2'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨P.pts_strictMono.monotone (show iu ≤ k.castSucc from h1),
             P.pts_strictMono.monotone (show k.succ ≤ iv from h2)⟩
  rw [hfilt]
  -- Telescopaje por inducción sobre `iv.val - iu.val`
  have htel : ∀ (m l : ℕ), (hlm : l ≤ m) → (hmn : m ≤ P.n) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m), P.width k =
        P.pts ⟨m, by omega⟩ - P.pts ⟨l, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro l hlm _
      have hl0 : l = 0 := by omega
      subst hl0
      have hemp : Finset.univ.filter (fun k : Fin P.n => 0 ≤ k.val ∧ k.val < 0) = ∅ := by
        ext k; simp
      rw [hemp, Finset.sum_empty, sub_self]
    | succ m ih =>
      intro l hlm hmn
      by_cases hlt : l ≤ m
      · let km : Fin P.n := ⟨m, by omega⟩
        have hsplit : Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m + 1) =
            insert km (Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, km]
          omega
        have hnot : km ∉ Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m) := by
          simp [km]
        rw [hsplit, Finset.sum_insert hnot, ih l hlt (by omega)]
        have hw : P.width km = P.pts ⟨m + 1, by omega⟩ - P.pts ⟨m, by omega⟩ := rfl
        rw [hw]; ring
      · have hle : l = m + 1 := by omega
        subst hle
        have hemp : Finset.univ.filter (fun k : Fin P.n => m + 1 ≤ k.val ∧ k.val < m + 1) = ∅ := by
          ext k; simp
        rw [hemp, Finset.sum_empty, sub_self]
  have h1 := htel iv.val iu.val hiuv (Nat.le_of_lt_succ iv.isLt)
  rw [h1]
  have hiu' : P.pts ⟨iu.val, by omega⟩ = u := hiu
  have hiv' : P.pts ⟨iv.val, by omega⟩ = v := hiv
  rw [hiu', hiv']

/-- Suma exacta de volúmenes de los subrectángulos de una partición producto contenidos en
una caja `[u, v]` cuyos vértices son nodos de `P`. -/
private lemma sum_subRect_vol_in_box {n : ℕ} {Q₀ : TINT_DEF_00008_Rect n}
    (P : TINT_DEF_00008_ProdPartition Q₀) (u v : Fin n → ℝ) (huv : ∀ i, u i ≤ v i)
    (hu : ∀ i, u i ∈ (P i).nodes) (hv : ∀ i, v i ∈ (P i).nodes) :
    ∑ k ∈ Finset.univ.filter (fun k : TINT_DEF_00008_SubIdx P =>
        ∀ i : Fin n, u i ≤ (P i).leftPt (k i) ∧ (P i).rightPt (k i) ≤ v i),
      (TINT_DEF_00008_subRect P k).vol = ∏ i : Fin n, (v i - u i) := by
  classical
  let Si : ∀ i : Fin n, Finset (Fin (P i).n) := fun i =>
    Finset.univ.filter (fun j : Fin (P i).n => u i ≤ (P i).leftPt j ∧ (P i).rightPt j ≤ v i)
  have hpi : Finset.univ.filter (fun k : TINT_DEF_00008_SubIdx P =>
      ∀ i : Fin n, u i ≤ (P i).leftPt (k i) ∧ (P i).rightPt (k i) ≤ v i) =
      Fintype.piFinset Si := by
    ext k
    simp [Fintype.mem_piFinset, Si]
  rw [hpi]
  simp_rw [subRect_vol_eq]
  rw [← Finset.prod_univ_sum (t := Si) (f := fun i j => (P i).width j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact sum_widths_in_subinterval (P i) (huv i) (hu i) (hv i)

/-- `TINT-LEM-00008` (`choice-use: none`): Subaditividad finita del volumen elemental de
cajas cerradas cubiertas por una familia finita de cajas abiertas (o `∅`) en `ℝⁿ`. -/
theorem TINT_LEM_00008_finite_box_subadd {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    {m : ℕ} (U : Fin m → Option (TINT_DEF_00008_Rect n))
    (hcov : TINT_DEF_00018_closedBox a b ⊆ ⋃ r : Fin m, TINT_DEF_00022_boxSet (U r)) :
    ofReal (∏ i : Fin n, (b i - a i)) ≤ ∑ r : Fin m, TINT_DEF_00022_boxVol (U r) := by
  classical
  have hvol_nn : 0 ≤ ∏ i : Fin n, (b i - a i) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hab i)
  by_cases hdeg : ∃ i : Fin n, a i = b i
  · obtain ⟨i₀, hi₀⟩ := hdeg
    have h0 : ∏ i : Fin n, (b i - a i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith)
    rw [h0, ofReal_of_nonneg (le_refl 0), ← zero_def]
    exact zero_le _
  · push Not at hdeg
    have hab_lt : ∀ i : Fin n, a i < b i := fun i => lt_of_le_of_ne (hab i) (hdeg i)
    -- Recolectamos todos los extremos finitos en cada eje `i`
    let ends : Fin n → Finset ℝ := fun i =>
      {a i, b i} ∪ Finset.univ.biUnion fun r : Fin m =>
        match U r with
        | none => ∅
        | some R => {R.lower i, R.upper i}
    have ha_ends : ∀ i, a i ∈ ends i := fun i => Finset.mem_union_left _ (by simp)
    have hb_ends : ∀ i, b i ∈ ends i := fun i => Finset.mem_union_left _ (by simp)
    have hne_ends : ∀ i, (ends i).Nonempty := fun i => ⟨a i, ha_ends i⟩
    let A : Fin n → ℝ := fun i => (ends i).min' (hne_ends i)
    let B : Fin n → ℝ := fun i => (ends i).max' (hne_ends i)
    have hAB : ∀ i, A i < B i := fun i =>
      lt_of_le_of_lt (Finset.min'_le _ _ (ha_ends i))
        (lt_of_lt_of_le (hab_lt i) (Finset.le_max' _ _ (hb_ends i)))
    let Q₀ : TINT_DEF_00008_Rect n := ⟨A, B, hAB⟩
    let P : TINT_DEF_00008_ProdPartition Q₀ := fun i =>
      { nodes := ends i
        left_mem := Finset.min'_mem (ends i) (hne_ends i)
        right_mem := Finset.max'_mem (ends i) (hne_ends i)
        subset_Icc := fun z hz => ⟨Finset.min'_le _ z hz, Finset.le_max' _ z hz⟩ }
    let SQ : Finset (TINT_DEF_00008_SubIdx P) :=
      Finset.univ.filter fun k => ∀ i : Fin n, a i ≤ (P i).leftPt (k i) ∧ (P i).rightPt (k i) ≤ b i
    let SR : Fin m → Finset (TINT_DEF_00008_SubIdx P) := fun r =>
      match U r with
      | none => ∅
      | some R =>
          Finset.univ.filter fun k =>
            ∀ i : Fin n, R.lower i ≤ (P i).leftPt (k i) ∧ (P i).rightPt (k i) ≤ R.upper i
    have hSQ_vol : ∑ k ∈ SQ, (TINT_DEF_00008_subRect P k).vol = ∏ i : Fin n, (b i - a i) :=
      sum_subRect_vol_in_box P a b hab ha_ends hb_ends
    have hSR_vol : ∀ r : Fin m,
        ∑ k ∈ SR r, (TINT_DEF_00008_subRect P k).vol =
          match U r with | none => 0 | some R => R.vol := by
      intro r
      dsimp only [SR]
      cases hU : U r with
      | none => simp
      | some R =>
        have hlo : ∀ i, R.lower i ∈ (P i).nodes := fun i =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [hU]⟩)
        have hhi : ∀ i, R.upper i ∈ (P i).nodes := fun i =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [hU]⟩)
        exact sum_subRect_vol_in_box P R.lower R.upper (fun i => le_of_lt (R.lt i)) hlo hhi
    -- Todo subrectángulo `k ∈ SQ` cae en algún `SR r` vía su centro geométrico
    have hSQ_sub : SQ ⊆ Finset.univ.biUnion SR := by
      intro k hk
      have hk_ab := (Finset.mem_filter.mp hk).2
      let z : Fin n → ℝ := fun i => ((P i).leftPt (k i) + (P i).rightPt (k i)) / 2
      have hzQ : z ∈ TINT_DEF_00018_closedBox a b := fun i => by
        have hLR := (P i).leftPt_lt_rightPt (k i)
        dsimp only [z]
        exact ⟨by linarith [(hk_ab i).1], by linarith [(hk_ab i).2]⟩
      obtain ⟨r, hzr⟩ := Set.mem_iUnion.mp (hcov hzQ)
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
      dsimp only [SR]
      cases hU : U r with
      | none => rw [hU] at hzr; exact False.elim hzr
      | some R =>
        rw [hU] at hzr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun i => ?_⟩
        have hlo : R.lower i ∈ (P i).nodes :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [hU]⟩)
        have hhi : R.upper i ∈ (P i).nodes :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by simp [hU]⟩)
        have hzi := hzr i
        have h1 : R.lower i ≤ (P i).leftPt (k i) := by
          by_contra hgt; push Not at hgt
          have hlt2 : R.lower i < (P i).rightPt (k i) := by
            have := (P i).leftPt_lt_rightPt (k i); dsimp only [z] at hzi; linarith [hzi.1]
          exact (P i).no_node_strictly_between (k i) hlo ⟨hgt, hlt2⟩
        have h2 : (P i).rightPt (k i) ≤ R.upper i := by
          by_contra hgt; push Not at hgt
          have hlt1 : (P i).leftPt (k i) < R.upper i := by
            have := (P i).leftPt_lt_rightPt (k i); dsimp only [z] at hzi; linarith [hzi.2]
          exact (P i).no_node_strictly_between (k i) hhi ⟨hlt1, hgt⟩
        exact ⟨h1, h2⟩
    have hbiU_le : ∀ (s : Finset (Fin m)),
        ∑ k ∈ s.biUnion SR, (TINT_DEF_00008_subRect P k).vol ≤
          ∑ r ∈ s, ∑ k ∈ SR r, (TINT_DEF_00008_subRect P k).vol := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hUI := Finset.sum_union_inter (s₁ := SR a) (s₂ := s.biUnion SR)
          (f := fun k => (TINT_DEF_00008_subRect P k).vol)
        have hInn : 0 ≤ ∑ k ∈ SR a ∩ s.biUnion SR, (TINT_DEF_00008_subRect P k).vol :=
          Finset.sum_nonneg fun k _ => le_of_lt (TINT_DEF_00008_subRect P k).vol_pos
        linarith
    have hineq : (∏ i : Fin n, (b i - a i)) ≤
        ∑ r : Fin m, (match U r with | none => (0 : ℝ) | some R => R.vol) := by
      calc ∏ i : Fin n, (b i - a i)
          = ∑ k ∈ SQ, (TINT_DEF_00008_subRect P k).vol := hSQ_vol.symm
        _ ≤ ∑ k ∈ Finset.univ.biUnion SR, (TINT_DEF_00008_subRect P k).vol :=
            Finset.sum_le_sum_of_subset_of_nonneg hSQ_sub fun k _ _ => le_of_lt (TINT_DEF_00008_subRect P k).vol_pos
        _ ≤ ∑ r : Fin m, ∑ k ∈ SR r, (TINT_DEF_00008_subRect P k).vol := hbiU_le Finset.univ
        _ = ∑ r : Fin m, (match U r with | none => (0 : ℝ) | some R => R.vol) :=
            Finset.sum_congr rfl fun r _ => hSR_vol r
    have hsum_nn : ∀ r ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ (match U r with | none => (0 : ℝ) | some R => R.vol) := fun r _ => by
      cases U r with
      | none => exact le_refl 0
      | some R => exact le_of_lt R.vol_pos
    have hrhs_eq : (∑ r : Fin m, TINT_DEF_00022_boxVol (U r)) =
        ofReal (∑ r : Fin m, match U r with | none => (0 : ℝ) | some R => R.vol) := by
      rw [← sum_finite Finset.univ _ hsum_nn]
      refine Finset.sum_congr rfl fun r _ => ?_
      cases U r with
      | none => simp [TINT_DEF_00022_boxVol, ofReal, zero_def]
      | some R => simp [TINT_DEF_00022_boxVol, ofReal_of_nonneg (le_of_lt R.vol_pos)]
    rw [hrhs_eq, ofReal_of_nonneg hvol_nn, ofReal_of_nonneg (Finset.sum_nonneg hsum_nn)]
    exact hineq

/-! ### `TINT-THM-00025` (§5.5.4, `choice-use: AC_omega`): Volumen, Borel y Peano–Jordan -/

/-- Desigualdad auxiliar de expansión de productos `∏ (L_i + δ) → ∏ L_i`. -/
private lemma prod_add_tendsto {n : ℕ} (L : Fin n → ℝ) :
    Filter.Tendsto (fun δ : ℝ => ∏ i : Fin n, (L i + 2 * δ)) (nhds 0) (nhds (∏ i : Fin n, L i)) := by
  have h1 : ∀ i : Fin n,
      Filter.Tendsto (fun δ : ℝ => L i + 2 * δ) (nhds 0) (nhds (L i)) := fun i => by
    have h : Filter.Tendsto (fun δ : ℝ => L i + 2 * δ) (nhds 0) (nhds (L i + 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul Filter.tendsto_id)
    simpa using h
  exact tendsto_finsetProd Finset.univ fun i _ => h1 i

private lemma prod_sub_tendsto {n : ℕ} (L : Fin n → ℝ) :
    Filter.Tendsto (fun δ : ℝ => ∏ i : Fin n, (L i - 2 * δ)) (nhds 0) (nhds (∏ i : Fin n, L i)) := by
  have h1 : ∀ i : Fin n,
      Filter.Tendsto (fun δ : ℝ => L i - 2 * δ) (nhds 0) (nhds (L i)) := fun i => by
    have h : Filter.Tendsto (fun δ : ℝ => L i - 2 * δ) (nhds 0) (nhds (L i - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul Filter.tendsto_id)
    simpa using h
  exact tendsto_finsetProd Finset.univ fun i _ => h1 i

/-- `TINT-THM-00025` (Parte 1): Volumen exacto de cajas cerradas, abiertas y semiabiertas. -/
theorem TINT_THM_00025_box_vol {n : ℕ} :
    (∀ (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox a b) =
        ofReal (∏ i : Fin n, (b i - a i))) ∧
    (∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox a b) =
        ofReal (∏ i : Fin n, (b i - a i))) ∧
    (∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_halfOpenBox a b) =
        ofReal (∏ i : Fin n, (b i - a i))) := by
  have hclosed : ∀ (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
      TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox a b) =
        ofReal (∏ i : Fin n, (b i - a i)) := by
    intro a b hab
    have hvol_nn : 0 ≤ ∏ i : Fin n, (b i - a i) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hab i)
    refine le_antisymm ?_ ?_
    · -- Cota superior: cubrimos `∏ [a_i, b_i]` por la caja abierta `∏ (a_i - δ, b_i + δ)`
      have hle_delta : ∀ δ : ℝ, 0 < δ →
          TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox a b) ≤
            ofReal (∏ i : Fin n, ((b i - a i) + 2 * δ)) := by
        intro δ hδ
        let R : TINT_DEF_00008_Rect n :=
          ⟨fun i => a i - δ, fun i => b i + δ, fun i => by linarith [hab i]⟩
        let U : ℕ → Option (TINT_DEF_00008_Rect n)
          | 0 => some R
          | _ + 1 => none
        have hcov : TINT_DEF_00018_closedBox a b ⊆ ⋃ k, TINT_DEF_00022_boxSet (U k) := by
          intro x hx
          refine Set.mem_iUnion.mpr ⟨0, fun i => ?_⟩
          exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
        have hsum : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) =
            ofReal (∏ i : Fin n, ((b i - a i) + 2 * δ)) := by
          rw [extSeries_eq_finset_sum_of_vanish (m := 1) (fun k hk => by
            cases k with | zero => omega | succ _ => rfl)]
          simp only [Finset.sum_range_one, U, TINT_DEF_00022_boxVol, TINT_DEF_00008_Rect.vol, R]
          have hrew : ∀ i : Fin n, (b i + δ) - (a i - δ) = (b i - a i) + 2 * δ := fun _ => by ring
          simp_rw [hrew]
          rw [ofReal_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [hab i])]
        exact hsum ▸ nnInf_le ⟨U, hcov, rfl⟩
      have hfin : TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox a b) < posInf :=
        lt_of_le_of_lt (hle_delta 1 zero_lt_one) (finite_lt_posInf _ _)
      obtain ⟨V, hV, hVeq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hVeq, ofReal_of_nonneg hvol_nn]
      show V ≤ ∏ i : Fin n, (b i - a i)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have htend := prod_add_tendsto (fun i => b i - a i)
      rw [Metric.tendsto_nhds_nhds] at htend
      obtain ⟨δ₀, hδ₀, hδ_prop⟩ := htend ε hε
      let δ := δ₀ / 2
      have hδ : 0 < δ := half_pos hδ₀
      have hdist : dist δ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; dsimp only [δ]; linarith
      have hclose := hδ_prop hdist
      rw [Real.dist_eq] at hclose
      have hle := hle_delta δ hδ
      rw [hVeq, ofReal_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [hab i])] at hle
      have hVle : V ≤ ∏ i : Fin n, ((b i - a i) + 2 * δ) := hle
      linarith [(abs_lt.mp hclose).2]
    · -- Cota inferior: Heine–Borel + Lema 5.5.3
      refine le_nnInf ?_
      rintro _ ⟨U, hcov, rfl⟩
      have hcomp := TINT_THM_00023_heine_borel_box a b hab
      have hopen : ∀ k, TINT_DEF_00018_IsOpenN (TINT_DEF_00022_boxSet (U k)) := fun k => by
        cases U k with
        | none => exact isOpenN_empty n
        | some R => exact isOpenN_openBox R.lower R.upper
      obtain ⟨F, hFcov⟩ := hcomp.elim_indexed_cover (fun k => TINT_DEF_00022_boxSet (U k)) hopen hcov
      let e := F.equivFin
      let U' : Fin F.card → Option (TINT_DEF_00008_Rect n) := fun r => U (e.symm r).val
      have hcov' : TINT_DEF_00018_closedBox a b ⊆ ⋃ r : Fin F.card, TINT_DEF_00022_boxSet (U' r) := by
        intro x hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hFcov hx)
        obtain ⟨hkF, hxk⟩ := Set.mem_iUnion.mp hk
        refine Set.mem_iUnion.mpr ⟨e ⟨k, hkF⟩, ?_⟩
        simpa [U'] using hxk
      have hsub := TINT_LEM_00008_finite_box_subadd a b hab U' hcov'
      have hsum_eq : ∑ r : Fin F.card, TINT_DEF_00022_boxVol (U' r) =
          ∑ k ∈ F, TINT_DEF_00022_boxVol (U k) := by
        rw [← Finset.sum_attach F]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum_eq] at hsub
      exact le_trans hsub (finset_sum_le_extSeries _ F)
  -- Cajas abiertas y semiabiertas por sándwich con cajas cerradas interiores
  have hopen_ge : ∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      ofReal (∏ i : Fin n, (b i - a i)) ≤
        TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox a b) := by
    intro a b hab
    have hvol_nn : 0 ≤ ∏ i : Fin n, (b i - a i) :=
      Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (hab i))
    have hle_top : TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox a b) ≤
        ofReal (∏ i : Fin n, (b i - a i)) := by
      have hsub : TINT_DEF_00018_openBox a b ⊆ TINT_DEF_00018_closedBox a b :=
        fun _ hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
      exact (hclosed a b fun i => le_of_lt (hab i)) ▸ (TINT_PRO_00027_lebesgueOuter n).mono hsub
    obtain ⟨V, hV, hVeq⟩ :=
      (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hle_top (finite_lt_posInf _ _))
    rw [hVeq, ofReal_of_nonneg hvol_nn]
    show (∏ i : Fin n, (b i - a i)) ≤ V
    by_cases hn : n = 0
    · subst hn
      have hne : (TINT_DEF_00018_openBox a b) = TINT_DEF_00018_closedBox a b := by
        ext x; simp [TINT_DEF_00018_openBox, TINT_DEF_00018_closedBox]
      have h1 := hclosed a b (fun i => Fin.elim0 i)
      rw [← hne] at h1
      rw [hVeq, ofReal_of_nonneg hvol_nn] at h1
      exact le_of_eq (finite.inj h1).symm
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let d := Finset.univ.inf' hne (fun i : Fin n => b i - a i)
      have hd : 0 < d := by rw [Finset.lt_inf'_iff]; intro i _; exact sub_pos.mpr (hab i)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have htend := prod_sub_tendsto (fun i => b i - a i)
      rw [Metric.tendsto_nhds_nhds] at htend
      obtain ⟨δ₀, hδ₀, hδ_prop⟩ := htend ε hε
      let δ := min (δ₀ / 2) (d / 4)
      have hδ : 0 < δ := lt_min (half_pos hδ₀) (by linarith)
      have hdist : dist δ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
        linarith [min_le_left (δ₀ / 2) (d / 4)]
      have hclose := hδ_prop hdist
      rw [Real.dist_eq] at hclose
      have hle_box : ∀ i : Fin n, a i + δ ≤ b i - δ := fun i => by
        have hdi : d ≤ b i - a i := Finset.inf'_le _ (Finset.mem_univ i)
        have hδd : δ ≤ d / 4 := min_le_right _ _
        linarith
      have hsub_in : TINT_DEF_00018_closedBox (fun i => a i + δ) (fun i => b i - δ) ⊆
          TINT_DEF_00018_openBox a b := fun _ hx i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
      have hge := (TINT_PRO_00027_lebesgueOuter n).mono hsub_in
      rw [hclosed _ _ hle_box, hVeq] at hge
      have hrew : ∀ i : Fin n, (b i - δ) - (a i + δ) = (b i - a i) - 2 * δ := fun _ => by ring
      simp_rw [hrew] at hge
      rw [ofReal_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [hle_box i])] at hge
      have hle_V : ∏ i : Fin n, ((b i - a i) - 2 * δ) ≤ V := hge
      linarith [(abs_lt.mp hclose).1]
  refine ⟨hclosed, fun a b hab => le_antisymm ?_ (hopen_ge a b hab), fun a b hab => le_antisymm ?_ ?_⟩
  · have hsub : TINT_DEF_00018_openBox a b ⊆ TINT_DEF_00018_closedBox a b :=
      fun _ hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    exact (hclosed a b fun i => le_of_lt (hab i)) ▸ (TINT_PRO_00027_lebesgueOuter n).mono hsub
  · have hsub : TINT_DEF_00018_halfOpenBox a b ⊆ TINT_DEF_00018_closedBox a b :=
      fun _ hx i => ⟨le_of_lt (hx i).1, (hx i).2⟩
    exact (hclosed a b fun i => le_of_lt (hab i)) ▸ (TINT_PRO_00027_lebesgueOuter n).mono hsub
  · have hsub : TINT_DEF_00018_openBox a b ⊆ TINT_DEF_00018_halfOpenBox a b :=
      fun _ hx i => ⟨(hx i).1, le_of_lt (hx i).2⟩
    exact le_trans (hopen_ge a b hab) ((TINT_PRO_00027_lebesgueOuter n).mono hsub)

/-- Lema auxiliar para Borel ⊆ Lebesgue: todo semiespacio abierto `{x | x i > c}` es
Carathéodory-medible para `λ_n*`. -/
private lemma halfSpace_gt_lebesgueMeasurable {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    { x : Fin n → ℝ | c < x i₀ } ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
  classical
  set H : Set (Fin n → ℝ) := { x | c < x i₀ }
  change TINT_DEF_00021_CaratheodoryMeasurable (TINT_PRO_00027_lebesgueOuter n) H
  rw [caratheodory_iff_le]
  intro A
  -- Basta probar `λ*(A ∩ H) + λ*(A \ H) ≤ ∑_k vol(U_k)` para todo cubrimiento `(U_k)` de `A`
  refine le_nnInf ?_
  rintro _ ⟨U, hcov, rfl⟩
  have hsplit_box : ∀ R : TINT_DEF_00008_Rect n,
      TINT_PRO_00027_lebesgueOuter n (R.toOpenSet ∩ H) +
        TINT_PRO_00027_lebesgueOuter n (R.toOpenSet \ H) ≤ finite R.vol (le_of_lt R.vol_pos) := by
    intro R
    by_cases h1 : R.upper i₀ ≤ c
    · have hemp : R.toOpenSet ∩ H = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxH; change c < x i₀ at hxH; linarith [(hx i₀).2, hxH]
      have hsub : R.toOpenSet \ H ⊆ TINT_DEF_00018_openBox R.lower R.upper := Set.sdiff_subset
      rw [hemp, (TINT_PRO_00027_lebesgueOuter n).empty, zero_add]
      calc TINT_PRO_00027_lebesgueOuter n (R.toOpenSet \ H)
          ≤ TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox R.lower R.upper) :=
              (TINT_PRO_00027_lebesgueOuter n).mono hsub
        _ = ofReal R.vol := TINT_THM_00025_box_vol.2.1 R.lower R.upper R.lt
        _ = finite R.vol (le_of_lt R.vol_pos) := ofReal_of_nonneg (le_of_lt R.vol_pos)
    · by_cases h2 : c ≤ R.lower i₀
      · have hemp : R.toOpenSet \ H = ∅ := by
          ext x; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hx; show c < x i₀; linarith [(hx i₀).1]
        have hsub : R.toOpenSet ∩ H ⊆ TINT_DEF_00018_openBox R.lower R.upper := Set.inter_subset_left
        rw [hemp, (TINT_PRO_00027_lebesgueOuter n).empty, add_zero]
        calc TINT_PRO_00027_lebesgueOuter n (R.toOpenSet ∩ H)
            ≤ TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox R.lower R.upper) :=
                (TINT_PRO_00027_lebesgueOuter n).mono hsub
          _ = ofReal R.vol := TINT_THM_00025_box_vol.2.1 R.lower R.upper R.lt
          _ = finite R.vol (le_of_lt R.vol_pos) := ofReal_of_nonneg (le_of_lt R.vol_pos)
      · push Not at h1 h2
        -- Caso interior: `R.lower i₀ < c < R.upper i₀`
        let loR : Fin n → ℝ := Function.update R.lower i₀ c
        let hiL : Fin n → ℝ := Function.update R.upper i₀ c
        have hsubR : R.toOpenSet ∩ H ⊆ TINT_DEF_00018_openBox loR R.upper := by
          intro x ⟨hxR, hxH⟩ i
          by_cases hi : i = i₀
          · subst hi; simp only [loR, Function.update_self]; exact ⟨hxH, (hxR i).2⟩
          · simp [loR, hi, (hxR i).1, (hxR i).2]
        have hsubL : R.toOpenSet \ H ⊆ TINT_DEF_00018_closedBox R.lower hiL := by
          intro x ⟨hxR, hxnotH⟩ i
          have hxle : x i₀ ≤ c := le_of_not_gt hxnotH
          by_cases hi : i = i₀
          · subst hi; simp [hiL, le_of_lt (hxR i).1, hxle]
          · simp [hiL, hi, le_of_lt (hxR i).1, le_of_lt (hxR i).2]
        have hltR : ∀ i, loR i < R.upper i := fun i => by
          by_cases hi : i = i₀
          · subst hi; simp [loR, h1]
          · simp [loR, hi, R.lt i]
        have hleL : ∀ i, R.lower i ≤ hiL i := fun i => by
          by_cases hi : i = i₀
          · subst hi; simp [hiL, le_of_lt h2]
          · simp [hiL, hi, le_of_lt (R.lt i)]
        have hvol_sum : (∏ i : Fin n, (R.upper i - loR i)) +
            (∏ i : Fin n, (hiL i - R.lower i)) = R.vol := by
          unfold TINT_DEF_00008_Rect.vol
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hrestR : ∏ i ∈ Finset.univ.erase i₀, (R.upper i - loR i) =
              ∏ i ∈ Finset.univ.erase i₀, (R.upper i - R.lower i) :=
            Finset.prod_congr rfl fun i hi => by simp [loR, (Finset.mem_erase.mp hi).1]
          have hrestL : ∏ i ∈ Finset.univ.erase i₀, (hiL i - R.lower i) =
              ∏ i ∈ Finset.univ.erase i₀, (R.upper i - R.lower i) :=
            Finset.prod_congr rfl fun i hi => by simp [hiL, (Finset.mem_erase.mp hi).1]
          rw [hrestR, hrestL]
          simp only [loR, hiL, Function.update_self]
          ring
        have hRnn : 0 ≤ ∏ i : Fin n, (R.upper i - loR i) :=
          Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (hltR i))
        have hLnn : 0 ≤ ∏ i : Fin n, (hiL i - R.lower i) :=
          Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hleL i)
        calc TINT_PRO_00027_lebesgueOuter n (R.toOpenSet ∩ H) +
              TINT_PRO_00027_lebesgueOuter n (R.toOpenSet \ H)
            ≤ TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox loR R.upper) +
              TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox R.lower hiL) :=
                add_le_add' ((TINT_PRO_00027_lebesgueOuter n).mono hsubR)
                  ((TINT_PRO_00027_lebesgueOuter n).mono hsubL)
          _ = ofReal (∏ i : Fin n, (R.upper i - loR i)) +
              ofReal (∏ i : Fin n, (hiL i - R.lower i)) := by
                rw [TINT_THM_00025_box_vol.2.1 _ _ hltR, TINT_THM_00025_box_vol.1 _ _ hleL]
          _ = finite R.vol (le_of_lt R.vol_pos) := by
                rw [ofReal_of_nonneg hRnn, ofReal_of_nonneg hLnn, finite_add_finite]
                exact ext_finite hvol_sum
  have hcovH : A ∩ H ⊆ ⋃ k, TINT_DEF_00022_boxSet (U k) ∩ H := by
    intro x ⟨hxA, hxH⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxA)
    exact Set.mem_iUnion.mpr ⟨k, hxk, hxH⟩
  have hcovHc : A \ H ⊆ ⋃ k, TINT_DEF_00022_boxSet (U k) \ H := by
    intro x ⟨hxA, hxH⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxA)
    exact Set.mem_iUnion.mpr ⟨k, hxk, hxH⟩
  calc TINT_PRO_00027_lebesgueOuter n (A ∩ H) + TINT_PRO_00027_lebesgueOuter n (A \ H)
      ≤ TINT_PRO_00027_lebesgueOuter n (⋃ k, TINT_DEF_00022_boxSet (U k) ∩ H) +
        TINT_PRO_00027_lebesgueOuter n (⋃ k, TINT_DEF_00022_boxSet (U k) \ H) :=
          add_le_add' ((TINT_PRO_00027_lebesgueOuter n).mono hcovH)
            ((TINT_PRO_00027_lebesgueOuter n).mono hcovHc)
    _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00022_boxSet (U k) ∩ H)) +
        TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00022_boxSet (U k) \ H)) :=
          add_le_add' ((TINT_PRO_00027_lebesgueOuter n).iUnion_le _)
            ((TINT_PRO_00027_lebesgueOuter n).iUnion_le _)
    _ = TINT_DEF_00016_extSeries (fun k =>
          TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00022_boxSet (U k) ∩ H) +
          TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00022_boxSet (U k) \ H)) :=
          (TINT_THM_00022_add _ _).symm
    _ ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) := by
          refine TINT_THM_00022_mono fun k => ?_
          cases hU : U k with
          | none => simp [TINT_DEF_00022_boxSet, TINT_DEF_00022_boxVol,
              (TINT_PRO_00027_lebesgueOuter n).empty]
          | some R => exact hsplit_box R

/-- `TINT-THM-00025` (Parte 2): Todo conjunto de Borel en `ℝⁿ` es Lebesgue-medible:
`ℬ(ℝⁿ) ⊆ ℒ(ℝⁿ)`. -/
theorem TINT_THM_00025_borel_subset_lebesgue (n : ℕ) :
    (TINT_DEF_00019_borelSigma n).sets ⊆ (TINT_DEF_00022_lebesgueSigma n).sets := by
  have hgen := (TINT_PRO_00025_borel_generators_Rn n).2.2.2.2
  rw [← hgen]
  refine (TINT_PRO_00024_generate_minimal _ (∅ : Set _) (∅ : Set _) (TINT_DEF_00022_lebesgueSigma n)).2.1 ?_
  rintro _ ⟨a, b, _, rfl⟩
  -- Toda caja semiabierta `∏ (a_i, b_i]` es intersección finita de `{x | x i > a i} \ {x | x i > b i}`
  have hEq : TINT_DEF_00018_halfOpenBox a b =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        ({ x : Fin n → ℝ | a i < x i } \ { x : Fin n → ℝ | b i < x i }) := by
    ext x
    simp [TINT_DEF_00018_halfOpenBox, not_lt]
  rw [hEq]
  exact (TINT_DEF_00022_lebesgueSigma n).biInter_finset_mem Finset.univ _ fun i _ =>
    (TINT_DEF_00022_lebesgueSigma n).sdiff_mem
      (halfSpace_gt_lebesgueMeasurable i (a i))
      (halfSpace_gt_lebesgueMeasurable i (b i))

/-- `TINT-THM-00025` (Parte 3): `(ℝⁿ, ℒ(ℝⁿ), λ_n)` es completo y `σ`-finito. -/
theorem TINT_THM_00025_complete_and_sigmaFinite (n : ℕ) :
    TINT_DEF_00020_IsComplete (TINT_DEF_00022_lebesgueMeasure n) ∧
    TINT_DEF_00020_IsSigmaFinite (TINT_DEF_00022_lebesgueMeasure n) := by
  refine ⟨(TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).2, ?_⟩
  let Q : ℕ → Set (Fin n → ℝ) := fun m =>
    TINT_DEF_00018_closedBox (fun _ => -((m : ℝ) + 1)) (fun _ => (m : ℝ) + 1)
  refine ⟨Q, fun m => TINT_THM_00025_borel_subset_lebesgue n
    (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)), ?_, fun m => ?_⟩
  · ext x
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
  · change TINT_PRO_00027_lebesgueOuter n (Q m) < posInf
    rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => by linarith)]
    exact finite_lt_posInf _ _

/-- `TINT-THM-00025` (Parte 4): La medida de Lebesgue extiende el contenido de Peano–Jordan:
todo conjunto acotado `E ⊆ Q` Jordan-medible en `ℝⁿ` (`n ≥ 1`) pertenece a `ℒ(ℝⁿ)` y cumple
`λ_n(E) = c_J(E)`. -/
theorem TINT_THM_00025_extends_peano_jordan {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ℝ)} {Q : TINT_DEF_00008_Rect n}
    (hEQ : E ⊆ Q.toSet)
    (hJ : TINT_DEF_00009_indicator E ∈ TINT_DEF_00008_RiemannSet Q) :
    E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n E = ofReal (TINT_DEF_00009_jordanContent Q E) := by
  classical
  -- Paso 1: `∂E` tiene contenido nulo en `ℝⁿ` (`TINT-THM-00015`), luego `λ_n*(∂E) = 0`
  have hJmeas : TINT_DEF_00009_JordanMeasurable E := ⟨Q, hEQ, hJ⟩
  have hbdy_c0 : TINT_DEF_00009_HasContentZeroN (TINT_DEF_00009_boundary E) :=
    (TINT_THM_00015_jordanMeasurable_iff_boundary_contentZero hn ⟨Q, hEQ⟩).mp hJmeas
  have hbdy_null : TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00009_boundary E) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00009_boundary E) ≤ ofReal ε := by
      intro ε hε
      obtain ⟨m, U, _, hcov, hsum⟩ := hbdy_c0 ε hε
      let U' : ℕ → Option (TINT_DEF_00008_Rect n) := fun k =>
        if h : k < m then some (U ⟨k, h⟩) else none
      have hcov' : TINT_DEF_00009_boundary E ⊆ ⋃ k, TINT_DEF_00022_boxSet (U' k) := by
        intro x hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
        exact Set.mem_iUnion.mpr ⟨j.val, by dsimp only [U']; rw [dif_pos j.isLt]; exact hj⟩
      have hser : TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U' k)) =
          ofReal (∑ j : Fin m, (U j).vol) := by
        rw [extSeries_eq_finset_sum_of_vanish (m := m) (fun k hk => by
          dsimp only [U']; rw [dif_neg (by omega)]; rfl)]
        rw [← Fin.sum_univ_eq_sum_range (fun k => TINT_DEF_00022_boxVol (U' k)) m]
        rw [← sum_finite Finset.univ (fun j : Fin m => (U j).vol) (fun j _ => le_of_lt (U j).vol_pos)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [U']
        rw [dif_pos j.isLt, TINT_DEF_00022_boxVol, ofReal_of_nonneg (le_of_lt (U j).vol_pos)]
      calc TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00009_boundary E)
          ≤ TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U' k)) :=
              nnInf_le ⟨U', hcov', rfl⟩
        _ = ofReal (∑ j : Fin m, (U j).vol) := hser
        _ ≤ ofReal ε := by
              rw [ofReal_of_nonneg (Finset.sum_nonneg fun j _ => le_of_lt (U j).vol_pos),
                  ofReal_of_nonneg (le_of_lt hε)]
              exact le_of_lt hsum
    have hfin : TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00009_boundary E) < posInf :=
      lt_of_le_of_lt (hle_eps 1 zero_lt_one) (finite_lt_posInf _ _)
    obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
    rw [hrEq, zero_def]
    show r ≤ 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hle_eps ε hε; rw [hrEq, ofReal_of_nonneg (le_of_lt hε)] at h1
    have h2 : r ≤ ε := h1; linarith
  -- Paso 2: `E = E° ∪ (E ∩ ∂E)` con `E°` abierto (boreliano) y `E ∩ ∂E` nulo → `E ∈ ℒ(ℝⁿ)`
  let Eint : Set (Fin n → ℝ) := { x ∈ E | ∃ r > 0, TINT_DEF_00008_ballInf x r ⊆ E }
  have hEint_open : TINT_DEF_00018_IsOpenN Eint := by
    rintro x ⟨_, r, hr, hball⟩
    refine ⟨r, hr, fun y hy => ⟨hball hy, ?_⟩⟩
    obtain ⟨δ, hδ, hsub⟩ := isOpenN_ballInf x r y hy
    exact ⟨δ, hδ, hsub.trans hball⟩
  have hE_eq : E = Eint ∪ (E ∩ TINT_DEF_00009_boundary E) := by
    ext x
    constructor
    · intro hx
      by_cases hint : ∃ r > 0, TINT_DEF_00008_ballInf x r ⊆ E
      · exact Or.inl ⟨hx, hint⟩
      · right
        refine ⟨hx, fun r hr => ⟨⟨x, fun i => by simp [hr], hx⟩, ?_⟩⟩
        by_contra hno
        rw [Set.not_nonempty_iff_eq_empty] at hno
        apply hint
        refine ⟨r, hr, fun y hy => ?_⟩
        by_contra hynot
        have hmem : y ∈ TINT_DEF_00008_ballInf x r ∩ Eᶜ := ⟨hy, hynot⟩
        rw [hno] at hmem
        exact hmem
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hEint_meas : Eint ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hEint_open)
  have hEbdy_meas : E ∩ TINT_DEF_00009_boundary E ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    (TINT_THM_00025_complete_and_sigmaFinite n).1 (TINT_DEF_00009_boundary E)
      ((TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 _ hbdy_null)
      hbdy_null (E ∩ TINT_DEF_00009_boundary E) Set.inter_subset_right
  have hE_meas : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    hE_eq ▸ (TINT_DEF_00022_lebesgueSigma n).union_mem hEint_meas hEbdy_meas
  -- Paso 3: `s(1_E, P) ≤ λ_n(E) ≤ S(1_E, P)` para toda partición producto `P` de `Q`
  have hE_le_Q : TINT_DEF_00022_lebesgueMeasure n E ≤ finite Q.vol (le_of_lt Q.vol_pos) := by
    calc TINT_DEF_00022_lebesgueMeasure n E
        ≤ TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox Q.lower Q.upper) :=
            (TINT_PRO_00027_lebesgueOuter n).mono hEQ
      _ = ofReal Q.vol := TINT_THM_00025_box_vol.1 Q.lower Q.upper (fun i => le_of_lt (Q.lt i))
      _ = finite Q.vol (le_of_lt Q.vol_pos) := ofReal_of_nonneg (le_of_lt Q.vol_pos)
  obtain ⟨Lval, hLval, hLeq⟩ :=
    (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hE_le_Q (finite_lt_posInf _ _))
  have hbounds : ∀ P : TINT_DEF_00008_ProdPartition Q,
      TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator E) P ≤ Lval ∧
      Lval ≤ TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator E) P := by
    intro P
    let InE : Finset (TINT_DEF_00008_SubIdx P) :=
      Finset.univ.filter fun k => (TINT_DEF_00008_subRect P k).toSet ⊆ E
    let HitE : Finset (TINT_DEF_00008_SubIdx P) :=
      Finset.univ.filter fun k => ((TINT_DEF_00008_subRect P k).toSet ∩ E).Nonempty
    have hlow_eq : TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator E) P =
        ∑ k ∈ InE, (TINT_DEF_00008_subRect P k).vol := by
      unfold TINT_DEF_00008_lowerSum
      rw [← Finset.sum_sdiff (Finset.subset_univ InE)]
      have h0 : ∑ k ∈ Finset.univ \ InE,
          TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k *
            (TINT_DEF_00008_subRect P k).vol = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : ¬ (TINT_DEF_00008_subRect P k).toSet ⊆ E := fun h =>
          (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        rw [Set.not_subset] at hnot
        obtain ⟨x, hxR, hxnot⟩ := hnot
        have hinf0 : TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k = 0 := by
          unfold TINT_DEF_00008_subInf
          have hbb : BddBelow (TINT_DEF_00009_indicator E '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨0, by rintro _ ⟨y, _, rfl⟩; unfold TINT_DEF_00009_indicator; split_ifs <;> norm_num⟩
          have hne := (TINT_DEF_00008_subRect P k).toSet_nonempty.image (TINT_DEF_00009_indicator E)
          exact le_antisymm
            (le_trans (csInf_le hbb ⟨x, hxR, rfl⟩) (by simp [TINT_DEF_00009_indicator, hxnot]))
            (le_csInf hne (by rintro _ ⟨y, _, rfl⟩; unfold TINT_DEF_00009_indicator; split_ifs <;> norm_num))
        rw [hinf0, zero_mul]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsub := (Finset.mem_filter.mp hk).2
      have hinf1 : TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k = 1 := by
        unfold TINT_DEF_00008_subInf
        have hne := (TINT_DEF_00008_subRect P k).toSet_nonempty
        have himg : TINT_DEF_00009_indicator E '' (TINT_DEF_00008_subRect P k).toSet = {1} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨y, hy, rfl⟩; simp [TINT_DEF_00009_indicator, hsub hy],
                 by rintro rfl; obtain ⟨y, hy⟩ := hne; exact ⟨y, hy, by simp [TINT_DEF_00009_indicator, hsub hy]⟩⟩
        rw [himg, csInf_singleton]
      rw [hinf1, one_mul]
    have hup_eq : TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator E) P =
        ∑ k ∈ HitE, (TINT_DEF_00008_subRect P k).vol := by
      unfold TINT_DEF_00008_upperSum
      rw [← Finset.sum_sdiff (Finset.subset_univ HitE)]
      have h0 : ∑ k ∈ Finset.univ \ HitE,
          TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k *
            (TINT_DEF_00008_subRect P k).vol = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : ¬ ((TINT_DEF_00008_subRect P k).toSet ∩ E).Nonempty := fun h =>
          (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        have hsup0 : TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k = 0 := by
          unfold TINT_DEF_00008_subSup
          have hne := (TINT_DEF_00008_subRect P k).toSet_nonempty
          have himg : TINT_DEF_00009_indicator E '' (TINT_DEF_00008_subRect P k).toSet = {0} := by
            ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
            exact ⟨by rintro ⟨y, hy, rfl⟩; have hynot : y ∉ E := fun h => hnot ⟨y, hy, h⟩; simp [TINT_DEF_00009_indicator, hynot],
                   by rintro rfl; obtain ⟨y, hy⟩ := hne; have hynot : y ∉ E := fun h => hnot ⟨y, hy, h⟩; exact ⟨y, hy, by simp [TINT_DEF_00009_indicator, hynot]⟩⟩
          rw [himg, csSup_singleton]
        rw [hsup0, zero_mul]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨x, hxR, hxE⟩ := (Finset.mem_filter.mp hk).2
      have hsup1 : TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k = 1 := by
        unfold TINT_DEF_00008_subSup
        have hba : BddAbove (TINT_DEF_00009_indicator E '' (TINT_DEF_00008_subRect P k).toSet) :=
          ⟨1, by rintro _ ⟨y, _, rfl⟩; unfold TINT_DEF_00009_indicator; split_ifs <;> norm_num⟩
        have hne := (TINT_DEF_00008_subRect P k).toSet_nonempty.image (TINT_DEF_00009_indicator E)
        exact le_antisymm
          (csSup_le hne (by rintro _ ⟨y, _, rfl⟩; unfold TINT_DEF_00009_indicator; split_ifs <;> norm_num))
          (le_trans (by simp [TINT_DEF_00009_indicator, hxE]) (le_csSup hba ⟨x, hxR, rfl⟩))
      rw [hsup1, one_mul]
    -- Cota inferior: los interiores abiertos `(subRect P k).toOpenSet` (`k ∈ InE`) son disjuntos y `⊆ E`
    have hlow_le : ∑ k ∈ InE, (TINT_DEF_00008_subRect P k).vol ≤ Lval := by
      let e := InE.equivFin
      let Fset : Fin InE.card → Set (Fin n → ℝ) := fun r =>
        (TINT_DEF_00008_subRect P (e.symm r).val).toOpenSet
      have hF_meas : ∀ r, Fset r ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun r =>
        TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))
      have hF_disj : Pairwise (Disjoint on Fset) := by
        intro r₁ r₂ hr
        dsimp only [Function.onFun, Fset]
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hne_k : (e.symm r₁).val ≠ (e.symm r₂).val := fun hEq =>
          hr (e.symm.injective (Subtype.ext hEq))
        obtain ⟨i, hi⟩ : ∃ i : Fin n, (e.symm r₁).val i ≠ (e.symm r₂).val i := by
          by_contra h; push Not at h; exact hne_k (funext h)
        have hx1i : (P i).leftPt ((e.symm r₁).val i) < x i ∧ x i < (P i).rightPt ((e.symm r₁).val i) :=
          hx₁ i
        have hx2i : (P i).leftPt ((e.symm r₂).val i) < x i ∧ x i < (P i).rightPt ((e.symm r₂).val i) :=
          hx₂ i
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have hle : (P i).rightPt ((e.symm r₁).val i) ≤ (P i).leftPt ((e.symm r₂).val i) :=
            (P i).pts_strictMono.monotone (show ((e.symm r₁).val i).succ ≤ ((e.symm r₂).val i).castSucc from hlt)
          linarith [hx1i.2, hx2i.1]
        · have hle : (P i).rightPt ((e.symm r₂).val i) ≤ (P i).leftPt ((e.symm r₁).val i) :=
            (P i).pts_strictMono.monotone (show ((e.symm r₂).val i).succ ≤ ((e.symm r₁).val i).castSucc from hgt)
          linarith [hx2i.2, hx1i.1]
      have hU_sub : (⋃ r : Fin InE.card, Fset r) ⊆ E := by
        intro x hx
        obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hx
        have hkIn := (Finset.mem_filter.mp (e.symm r).property).2
        exact hkIn ((TINT_DEF_00008_subRect P (e.symm r).val).toOpenSet_subset_toSet hxr)
      have hle_m : TINT_DEF_00022_lebesgueMeasure n (⋃ r : Fin InE.card, Fset r) ≤
          TINT_DEF_00022_lebesgueMeasure n E :=
        (TINT_PRO_00027_lebesgueOuter n).mono hU_sub
      rw [TINT_PRO_00026_fin_additivity (TINT_DEF_00022_lebesgueMeasure n) Fset hF_meas hF_disj,
          hLeq] at hle_m
      have hsum_eq : (∑ r : Fin InE.card, TINT_DEF_00022_lebesgueMeasure n (Fset r)) =
          ofReal (∑ k ∈ InE, (TINT_DEF_00008_subRect P k).vol) := by
        have h1 : ∀ r : Fin InE.card,
            TINT_DEF_00022_lebesgueMeasure n (Fset r) =
              ofReal (TINT_DEF_00008_subRect P (e.symm r).val).vol := fun r =>
          TINT_THM_00025_box_vol.2.1 _ _ (TINT_DEF_00008_subRect P (e.symm r).val).lt
        simp_rw [h1]
        rw [sum_finite Finset.univ _ (fun r _ => le_of_lt (TINT_DEF_00008_subRect P (e.symm r).val).vol_pos)]
        congr 1
        rw [← Finset.sum_attach InE]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum_eq, ofReal_of_nonneg (Finset.sum_nonneg fun k _ => le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)] at hle_m
      exact hle_m
    -- Cota superior: `E ⊆ ⋃_{k ∈ HitE} (subRect P k).toSet`
    have hle_up : Lval ≤ ∑ k ∈ HitE, (TINT_DEF_00008_subRect P k).vol := by
      have hE_cov_Hit : E ⊆ ⋃ k ∈ HitE, (TINT_DEF_00008_subRect P k).toSet := by
        intro x hxE
        have hxQ := hEQ hxE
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
              rw [TINT_DEF_00003_Partition.rightPt, h1, (P i).pts_last]
              exact (hxQ i).2
          · have ht_lt : t₀.val < (P i).n := by
              have := t₀.isLt
              have hne : t₀.val ≠ (P i).n := fun h => hlast (Fin.ext h)
              omega
            refine ⟨⟨t₀.val, ht_lt⟩, ht₀, ?_⟩
            by_contra hgt; push Not at hgt
            have hmem : (⟨t₀.val, ht_lt⟩ : Fin (P i).n).succ ∈ Si :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
            have hle := Finset.le_max' Si _ hmem
            change t₀.val + 1 ≤ t₀.val at hle
            omega
        let k : TINT_DEF_00008_SubIdx P := fun i => (hex_i i).choose
        have hxk : x ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => (hex_i i).choose_spec
        have hkHit : k ∈ HitE := Finset.mem_filter.mpr ⟨Finset.mem_univ k, x, hxk, hxE⟩
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkHit, hxk⟩⟩
      let e := HitE.equivFin
      let Fset : ℕ → Set (Fin n → ℝ) := fun r =>
        if h : r < HitE.card then (TINT_DEF_00008_subRect P (e.symm ⟨r, h⟩).val).toSet else ∅
      have hcov' : E ⊆ ⋃ r : ℕ, Fset r := by
        intro x hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hE_cov_Hit hx)
        obtain ⟨hkHit, hxk⟩ := Set.mem_iUnion.mp hk
        refine Set.mem_iUnion.mpr ⟨(e ⟨k, hkHit⟩).val, ?_⟩
        dsimp only [Fset]
        rw [dif_pos (e ⟨k, hkHit⟩).isLt]
        simpa using hxk
      have hle_m := le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hcov')
        ((TINT_PRO_00027_lebesgueOuter n).iUnion_le Fset)
      change TINT_DEF_00022_lebesgueMeasure n E ≤ _ at hle_m
      rw [hLeq, extSeries_eq_finset_sum_of_vanish (m := HitE.card) (fun r hr => by
        dsimp only [Fset]; rw [dif_neg (by omega)]; exact (TINT_PRO_00027_lebesgueOuter n).empty)] at hle_m
      rw [← Fin.sum_univ_eq_sum_range (fun r => TINT_PRO_00027_lebesgueOuter n (Fset r)) HitE.card] at hle_m
      have hsum_eq : (∑ r : Fin HitE.card, TINT_PRO_00027_lebesgueOuter n (Fset r.val)) =
          ofReal (∑ k ∈ HitE, (TINT_DEF_00008_subRect P k).vol) := by
        have h1 : ∀ r : Fin HitE.card,
            TINT_PRO_00027_lebesgueOuter n (Fset r.val) =
              ofReal (TINT_DEF_00008_subRect P (e.symm r).val).vol := fun r => by
          dsimp only [Fset]; rw [dif_pos r.isLt]
          exact TINT_THM_00025_box_vol.1 _ _ (fun i => le_of_lt ((TINT_DEF_00008_subRect P (e.symm r).val).lt i))
        simp_rw [h1]
        rw [sum_finite Finset.univ _ (fun r _ => le_of_lt (TINT_DEF_00008_subRect P (e.symm r).val).vol_pos)]
        congr 1
        rw [← Finset.sum_attach HitE]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hsum_eq, ofReal_of_nonneg (Finset.sum_nonneg fun k _ => le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)] at hle_m
      exact hle_m
    exact ⟨hlow_eq ▸ hlow_le, hup_eq ▸ hle_up⟩
  -- Combinando con `s(1_E, P) ≤ c_J(E) ≤ S(1_E, P)` y criterio de Darboux `S - s < ε`
  have hbdQ : ∀ x ∈ Q.toSet, (0 : ℝ) ≤ TINT_DEF_00009_indicator E x ∧
      TINT_DEF_00009_indicator E x ≤ 1 :=
    fun x _ => by unfold TINT_DEF_00009_indicator; split_ifs <;> norm_num
  have hLval_eq : Lval = TINT_DEF_00009_jordanContent Q E := by
    by_contra hne
    have hpos : 0 < |Lval - TINT_DEF_00009_jordanContent Q E| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbdQ).mp hJ
      |Lval - TINT_DEF_00009_jordanContent Q E| hpos
    have ⟨hL1, hL2⟩ := hbounds P
    have hJ1 : TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator E) P ≤
        TINT_DEF_00009_jordanContent Q E :=
      ((TINT_PRO_00016_lower_le_upper hbdQ).2.1 P).1
    have hJ2 : TINT_DEF_00009_jordanContent Q E ≤
        TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator E) P := by
      unfold TINT_DEF_00009_jordanContent TINT_DEF_00008_integral
      rw [hJ.2]
      exact ((TINT_PRO_00016_lower_le_upper hbdQ).2.1 P).2
    have habs_le : |Lval - TINT_DEF_00009_jordanContent Q E| ≤
        TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator E) P -
        TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator E) P :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  refine ⟨hE_meas, ?_⟩
  rw [hLeq, ← hLval_eq, ofReal_of_nonneg hLval]

/-! ### `TINT-COR-00006` (§5.5.5, `choice-use: AC_omega`): Racionales, Cantor y SVC -/

/-- Auxiliar: la medida de Lebesgue 1D de todo intervalo cerrado `[a, b]` (`a ≤ b`) es `b - a`. -/
lemma lebesgueMeasure1D_Icc {a b : ℝ} (hab : a ≤ b) :
    Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) = ofReal (b - a) := by
  have himg : TINT_DEF_00022_embed1D '' Set.Icc a b =
      TINT_DEF_00018_closedBox (fun _ => a) (fun _ => b) := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ _; exact hx
    · intro hv
      refine ⟨v 0, hv 0, ?_⟩
      ext i; rw [Fin.eq_zero i]; rfl
  have hmeas_n : TINT_DEF_00022_embed1D '' Set.Icc a b ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
    rw [himg]
    exact TINT_THM_00025_borel_subset_lebesgue 1
      (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
  have hmeas1 : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    intro A
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ Set.Icc a b)) +
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ Set.Icc a b))
    rw [Set.image_inter TINT_DEF_00022_embed1D.injective,
        Set.image_sdiff TINT_DEF_00022_embed1D.injective]
    exact hmeas_n (TINT_DEF_00022_embed1D '' A)
  refine ⟨hmeas1, ?_⟩
  change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc a b) = ofReal (b - a)
  rw [himg, TINT_THM_00025_box_vol.1 (fun _ => a) (fun _ => b) (fun _ => hab)]
  simp

/-- Auxiliar: todo conjunto boreliano en `ℝ` es Lebesgue-medible en `ℒ(ℝ)`. -/
lemma borelR_subset_lebesgue1D :
    TINT_DEF_00019_borelSigmaR.sets ⊆ TINT_DEF_00022_lebesgueSigma1D.sets := by
  refine (TINT_PRO_00024_generate_minimal _ (∅ : Set _) (∅ : Set _) TINT_DEF_00022_lebesgueSigma1D).2.1 ?_
  intro U hU
  have hUopen : IsOpen U := Set.mem_setOf_eq.mp hU
  have hUn : TINT_DEF_00018_IsOpenN (TINT_DEF_00022_embed1D '' U) := by
    rw [isOpenN_one_iff_isOpen]
    have heq : { t : ℝ | (fun _ : Fin 1 => t) ∈ TINT_DEF_00022_embed1D '' U } = U := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨s, hs, hEq⟩
        have : s = t := congrFun hEq 0
        rwa [← this]
      · intro ht; exact ⟨t, ht, rfl⟩
    rwa [heq]
  have hmeas_n := TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_open_mem_borel hUn)
  intro A
  change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
    TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ U)) +
    TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ U))
  rw [Set.image_inter TINT_DEF_00022_embed1D.injective,
      Set.image_sdiff TINT_DEF_00022_embed1D.injective]
  exact hmeas_n (TINT_DEF_00022_embed1D '' A)

/-- `TINT-COR-00006` (Parte 1): Racionales e irracionales en `[0, 1]`. -/
theorem TINT_COR_00006_rationals :
    let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    Q ∈ TINT_DEF_00019_borelSigmaR.sets ∧
    Q ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D Q = 0 ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (0 : ℝ) 1 ∩ Q) = 0 ∧
    TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (0 : ℝ) 1 \ Q) = 1 := by
  intro Q
  have hQ_borel : Q ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have hEq : Q = ⋃ q ∈ (Set.univ : Set ℚ), ({(q : ℝ)} : Set ℝ) := by ext x; simp [Q]
    rw [hEq]
    refine TINT_DEF_00019_borelSigmaR.biUnion_countable_mem (Set.to_countable _) _ fun q _ => ?_
    have hcl : IsClosed ({(q : ℝ)} : Set ℝ) := isClosed_singleton
    have hco : ({(q : ℝ)} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
  have hQ_meas : Q ∈ TINT_DEF_00022_lebesgueSigma1D.sets := borelR_subset_lebesgue1D hQ_borel
  have hQ_null : TINT_DEF_00022_lebesgueMeasure1D Q = 0 :=
    (TINT_PRO_00027_null_iff_elementalMeasureZero Q).mpr TINT_PRO_00014_rat_measureZero
  have hQ01_null : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (0 : ℝ) 1 ∩ Q) = 0 :=
    le_antisymm (hQ_null ▸ TINT_DEF_00022_lebesgueOuter1D.mono Set.inter_subset_right) (zero_le _)
  have hI01 := lebesgueMeasure1D_Icc (show (0 : ℝ) ≤ 1 by norm_num)
  have h1 : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [hI01.2, sub_zero, ofReal_of_nonneg zero_le_one]; rfl
  have hsplit := (TINT_PRO_00026_mono_and_sdiff TINT_DEF_00022_lebesgueMeasure1D
    (TINT_DEF_00022_lebesgueSigma1D.inter_mem hI01.1 hQ_meas) hI01.1 Set.inter_subset_left).1
  have hdiff_eq : Set.Icc (0 : ℝ) 1 \ (Set.Icc (0 : ℝ) 1 ∩ Q) = Set.Icc (0 : ℝ) 1 \ Q := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [hdiff_eq, h1, hQ01_null, zero_add] at hsplit
  exact ⟨hQ_borel, hQ_meas, hQ_null, hQ01_null, hsplit.symm⟩

/-- `TINT-COR-00006` (Parte 2): El conjunto ternario de Cantor `C` es boreliano, no
numerable y cumple `λ₁(C) = 0`. -/
theorem TINT_COR_00006_cantor :
    TINT_EXA_00003_cantorSet ∈ TINT_DEF_00019_borelSigmaR.sets ∧
    TINT_EXA_00003_cantorSet ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    ¬ TINT_EXA_00003_cantorSet.Countable ∧
    TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00003_cantorSet = 0 := by
  have hcl : IsClosed TINT_EXA_00003_cantorSet := TINT_PRO_00015_cantor_structure.2.2.2.2.2.1
  have hborel : TINT_EXA_00003_cantorSet ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have hco : TINT_EXA_00003_cantorSetᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
  have hunc : ¬ TINT_EXA_00003_cantorSet.Countable := by
    intro hcnt
    obtain ⟨f, hf⟩ := hcnt.exists_eq_range ⟨0, TINT_PRO_00015_cantor_structure.2.2.2.1⟩
    obtain ⟨x, hxC, hxnot⟩ := TINT_PRO_00015_cantor_uncountable.1 f
    rw [hf] at hxC
    obtain ⟨n, rfl⟩ := hxC
    exact hxnot n rfl
  have hnull : TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00003_cantorSet = 0 :=
    (TINT_PRO_00027_null_iff_elementalMeasureZero _).mpr TINT_PRO_00015_cantor_contentZero.2.1
  exact ⟨hborel, borelR_subset_lebesgue1D hborel, hunc, hnull⟩

/-- `TINT-COR-00006` (Parte 3): El conjunto de Smith–Volterra–Cantor `K ⊂ [0, 1]` es
boreliano, denso en ninguna parte, no es Jordan-medible (en `ℝ¹`) y tiene medida de
Lebesgue exacta `λ₁(K) = 1/2`. -/
theorem TINT_COR_00006_smith_volterra_cantor :
    TINT_EXA_00004_svcSet ∈ TINT_DEF_00019_borelSigmaR.sets ∧
    TINT_EXA_00004_svcSet ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    (∀ u v : ℝ, u < v → ∃ x ∈ Set.Ioo u v, x ∉ TINT_EXA_00004_svcSet) ∧
    ¬ TINT_DEF_00009_JordanMeasurable (TINT_DEF_00022_embed1D '' TINT_EXA_00004_svcSet) ∧
    TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00004_svcSet = ofReal (1 / 2) := by
  have hcl : IsClosed TINT_EXA_00004_svcSet := TINT_PRO_00019_structure.2.2.2.2.2.2.1
  have hborel : TINT_EXA_00004_svcSet ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have hco : TINT_EXA_00004_svcSetᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco
  have hmeas : TINT_EXA_00004_svcSet ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D hborel
  have hnowhere : ∀ u v : ℝ, u < v → ∃ x ∈ Set.Ioo u v, x ∉ TINT_EXA_00004_svcSet := by
    intro u v huv
    have hnot := TINT_PRO_00019_nowhere_dense.1 ((2 * u + v) / 3) ((u + 2 * v) / 3) (by linarith)
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxIcc, hxnot⟩ := hnot
    exact ⟨x, ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩, hxnot⟩
  -- No Jordan-medibilidad de `K` (vía `TINT-THM-00015` y `TINT-PRO-00019`):
  -- como `K` es cerrado y denso en ninguna parte, `∂K = K`; si `K` fuese Jordan-medible,
  -- `K` tendría contenido nulo en `ℝ¹`, luego medida nula elemental, contradiciendo `TINT-PRO-00019`
  have hnotJ : ¬ TINT_DEF_00009_JordanMeasurable (TINT_DEF_00022_embed1D '' TINT_EXA_00004_svcSet) := by
    intro hJ
    let Q01 : TINT_DEF_00008_Rect 1 := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
    have hKsub : TINT_DEF_00022_embed1D '' TINT_EXA_00004_svcSet ⊆ Q01.toSet := by
      rintro _ ⟨x, hx, rfl⟩ _
      have h0 : x ∈ TINT_EXA_00004_svcStage 0 := Set.mem_iInter.mp hx 0
      rwa [svcStage_zero] at h0
    have hbdy_c0 : TINT_DEF_00009_HasContentZeroN
        (TINT_DEF_00009_boundary (TINT_DEF_00022_embed1D '' TINT_EXA_00004_svcSet)) :=
      (TINT_THM_00015_jordanMeasurable_iff_boundary_contentZero le_rfl ⟨Q01, hKsub⟩).mp hJ
    have hK_sub_bdy : TINT_DEF_00022_embed1D '' TINT_EXA_00004_svcSet ⊆
        TINT_DEF_00009_boundary (TINT_DEF_00022_embed1D '' TINT_EXA_00004_svcSet) := by
      rintro _ ⟨x, hx, rfl⟩ r hr
      refine ⟨⟨TINT_DEF_00022_embed1D x, fun _ => by simp [hr], x, hx, rfl⟩, ?_⟩
      obtain ⟨y, hyoo, hynot⟩ := hnowhere (x - r) (x + r) (by linarith)
      refine ⟨TINT_DEF_00022_embed1D y, fun _ => ?_, ?_⟩
      · change |y - x| < r
        exact abs_lt.mpr ⟨by linarith [hyoo.1], by linarith [hyoo.2]⟩
      · rintro ⟨z, hz, hEq⟩
        have : z = y := congrFun hEq 0
        exact hynot (this ▸ hz)
    have hK_c0 : TINT_DEF_00007_HasContentZero TINT_EXA_00004_svcSet := by
      intro ε hε
      obtain ⟨m, U, hm, hcov, hsum⟩ := hbdy_c0 ε hε
      refine ⟨m, fun j => (U j).lower 0, fun j => (U j).upper 0, hm, fun j => (U j).lt 0, ?_, ?_⟩
      · intro x hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (hK_sub_bdy ⟨x, hx, rfl⟩))
        exact Set.mem_iUnion.mpr ⟨j, hj 0⟩
      · simpa [TINT_DEF_00008_Rect.vol] using hsum
    exact TINT_PRO_00019_not_measureZero.2.2 (TINT_PRO_00014_contentZero_imp_measureZero hK_c0)
  -- Cálculo exacto `λ₁(K) = 1/2` mediante continuidad desde arriba sobre `K_n`
  have hKn_meas : ∀ n : ℕ, TINT_EXA_00004_svcStage n ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun n => by
    unfold TINT_EXA_00004_svcStage
    have hU : (⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcInterval n j) =
        ⋃ j ∈ (Finset.univ : Finset (Fin (2 ^ n))), TINT_EXA_00004_svcInterval n j := by
      ext x; simp
    rw [hU]
    exact TINT_DEF_00022_lebesgueSigma1D.biUnion_finset_mem Finset.univ _ fun j _ =>
      (lebesgueMeasure1D_Icc (by linarith [svcLen_pos n])).1
  have hKn_val : ∀ n : ℕ,
      TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage n) =
        ofReal (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    unfold TINT_EXA_00004_svcStage
    rw [TINT_PRO_00026_fin_additivity TINT_DEF_00022_lebesgueMeasure1D
      (TINT_EXA_00004_svcInterval n)
      (fun j => (lebesgueMeasure1D_Icc (by linarith [svcLen_pos n])).1)
      (fun i j hij => svcInterval_disjoint n hij)]
    have hterm : ∀ j : Fin (2 ^ n),
        TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcInterval n j) =
          ofReal (TINT_EXA_00004_svcLen n) := fun j => by
      have h := (lebesgueMeasure1D_Icc
        (a := TINT_EXA_00004_svcLeft n j)
        (b := TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n)
        (by linarith [svcLen_pos n])).2
      simpa [TINT_EXA_00004_svcInterval] using h
    simp_rw [hterm]
    rw [sum_finite Finset.univ _ (fun _ _ => le_of_lt (svcLen_pos n))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, svcLen_total]
  have hK0_fin : TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage 0) < posInf := by
    rw [hKn_val 0]; exact finite_lt_posInf _ _
  have hK_anti : Antitone TINT_EXA_00004_svcStage := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [svcStage_succ_eq_diff]; exact Set.sdiff_subset
  have hK_val : TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00004_svcSet = ofReal (1 / 2) := by
    unfold TINT_EXA_00004_svcSet
    rw [TINT_PRO_00026_continuity_from_above TINT_DEF_00022_lebesgueMeasure1D
      TINT_EXA_00004_svcStage hKn_meas hK_anti hK0_fin]
    refine le_antisymm ?_ ?_
    · have hfin : TINT_PRO_00023_nnInf
          (Set.range fun n => TINT_DEF_00022_lebesgueMeasure1D (TINT_EXA_00004_svcStage n)) <
          posInf := lt_of_le_of_lt (nnInf_le ⟨0, rfl⟩) hK0_fin
      obtain ⟨r, hr, hrEq⟩ := (lt_posInf_iff_exists_finite _).mp hfin
      rw [hrEq, ofReal_of_nonneg (by norm_num)]
      show r ≤ 1 / 2
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hpow_lt : (1 / 2 : ℝ) ^ (n + 1) < ε := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have : n < 2 ^ (n + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))
          exact_mod_cast this
        have h2 : 1 / ε < (2 : ℝ) ^ (n + 1) := lt_trans hn h1
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        have h3 : 1 < ε * (2 : ℝ) ^ (n + 1) := by
          have := (div_lt_iff₀ hε).mp h2; linarith
        rw [one_div_pow, div_lt_iff₀ h2pos]; linarith
      have hle_n : finite r hr ≤ ofReal (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) := by
        rw [← hrEq, ← hKn_val n]; exact nnInf_le ⟨n, rfl⟩
      rw [ofReal_of_nonneg (by positivity)] at hle_n
      have hrn : r ≤ 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := hle_n
      linarith
    · refine le_nnInf ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hKn_val n, ofReal_of_nonneg (by norm_num), ofReal_of_nonneg (by positivity)]
      show (1 / 2 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) ^ (n + 1)
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
  exact ⟨hborel, hmeas, hnowhere, hnotJ, hK_val⟩

end TratadoIntegracion.Chapter5.LebesgueMeasure
