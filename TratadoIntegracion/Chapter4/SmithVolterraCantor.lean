import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter3.OscillationMeasureZero

/-!
# Capítulo 4, Sección 4.3 — El conjunto de Smith–Volterra–Cantor

Certificación en nivel `lean-structural` de los dos resultados de §4.3 de `TINT-C04 v1.0.0`
(`choice-use: none` en todos los nodos):

- `TINT-EXA-00004`: Construcción recursiva del conjunto de Smith–Volterra–Cantor `K = ⋂_n K_n`
  y de la familia de huecos abiertos retirados `J_{n, j}`.
- `TINT-PRO-00019`: Geometría y compacidad de `K`, densidad en ninguna parte y densidad de huecos
  completos, cota inferior `> 1/2` para toda cubierta abierta finita o numerable (sin medida nula
  elemental ni contenido nulo), y refutación de la conjetura de Hankel (`1_K ∉ ℛ([0, 1])`).

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter4.SmithVolterraCantor

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter3

/-! ### `TINT-EXA-00004` (§4.3.1): Construcción del conjunto de Smith–Volterra–Cantor -/

/-- Longitud común de los `2^n` intervalos cerrados de la etapa `n`:
`ℓ_n = (2^{-n} + 4^{-n}) / 2`. -/
noncomputable def TINT_EXA_00004_svcLen (n : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ n + (1 / 4 : ℝ) ^ n) / 2

lemma svcLen_zero : TINT_EXA_00004_svcLen 0 = 1 := by
  unfold TINT_EXA_00004_svcLen; norm_num

lemma svcLen_pos (n : ℕ) : 0 < TINT_EXA_00004_svcLen n := by
  unfold TINT_EXA_00004_svcLen; positivity

lemma svcLen_recurrence (n : ℕ) :
    TINT_EXA_00004_svcLen n =
      2 * TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1) := by
  unfold TINT_EXA_00004_svcLen
  rw [pow_succ, pow_succ]
  ring

lemma svcLen_total (n : ℕ) :
    (2 : ℝ) ^ n * TINT_EXA_00004_svcLen n = 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by
  unfold TINT_EXA_00004_svcLen
  have h1 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ n * (((1 / 2 : ℝ) ^ n + (1 / 4 : ℝ) ^ n) / 2)
      = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n + (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) / 2 := by ring
    _ = (1 + (1 / 2 : ℝ) ^ n) / 2 := by rw [h1, h2]
    _ = 1 / 2 + (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private def parentIdx {n : ℕ} (j : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨j.val / 2, Nat.div_lt_of_lt_mul (by
    have h := j.isLt
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    omega)⟩

/-- Extremo izquierdo `a_{n, j}` del `j`-ésimo intervalo cerrado (`j : Fin (2^n)`) de la etapa `n`. -/
noncomputable def TINT_EXA_00004_svcLeft : (n : ℕ) → Fin (2 ^ n) → ℝ
  | 0, _ => 0
  | n + 1, j =>
    if j.val % 2 = 0 then TINT_EXA_00004_svcLeft n (parentIdx j)
    else TINT_EXA_00004_svcLeft n (parentIdx j) + TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1)

private lemma svcLeft_succ (n : ℕ) (j : Fin (2 ^ (n + 1))) :
    TINT_EXA_00004_svcLeft (n + 1) j =
      if j.val % 2 = 0 then TINT_EXA_00004_svcLeft n (parentIdx j)
      else TINT_EXA_00004_svcLeft n (parentIdx j) + TINT_EXA_00004_svcLen (n + 1) +
        (1 / 4 : ℝ) ^ (n + 1) := rfl

/-- Intervalo cerrado `I_{n, j} = [a_{n, j}, a_{n, j} + ℓ_n]`. -/
def TINT_EXA_00004_svcInterval (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  Set.Icc (TINT_EXA_00004_svcLeft n j) (TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n)

/-- Extremos del hueco abierto `J_{n+1, j}` (longitud `4^{-(n+1)}`) retirado de `I_{n, j}`. -/
noncomputable def TINT_EXA_00004_svcGapLeft (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
  TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen (n + 1)

noncomputable def TINT_EXA_00004_svcGapRight (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
  TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1)

/-- Hueco abierto central `J_{n+1, j}` retirado del interior de `I_{n, j}` en la etapa `n + 1`. -/
def TINT_EXA_00004_svcGap (n : ℕ) (j : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioo (TINT_EXA_00004_svcGapLeft n j) (TINT_EXA_00004_svcGapRight n j)

/-- Etapa `K_n = ⋃_{j : Fin (2^n)} I_{n, j}` del conjunto de Smith–Volterra–Cantor. -/
def TINT_EXA_00004_svcStage (n : ℕ) : Set ℝ :=
  ⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcInterval n j

/-- Conjunto de Smith–Volterra–Cantor `K = ⋂_{n=0}^∞ K_n`. -/
def TINT_EXA_00004_svcSet : Set ℝ :=
  ⋂ n : ℕ, TINT_EXA_00004_svcStage n

/-! ### Lemas geométricos auxiliares de las etapas y huecos -/

lemma svcGap_width (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcGapRight n j - TINT_EXA_00004_svcGapLeft n j = (1 / 4 : ℝ) ^ (n + 1) := by
  unfold TINT_EXA_00004_svcGapLeft TINT_EXA_00004_svcGapRight; ring

lemma svcGap_lt (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcGapLeft n j < TINT_EXA_00004_svcGapRight n j := by
  have h := svcGap_width n j
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
  linarith

lemma svcGap_center (n : ℕ) (j : Fin (2 ^ n)) :
    let m := TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n / 2
    TINT_EXA_00004_svcGapLeft n j = m - (1 / 4 : ℝ) ^ (n + 1) / 2 ∧
    TINT_EXA_00004_svcGapRight n j = m + (1 / 4 : ℝ) ^ (n + 1) / 2 := by
  dsimp only
  unfold TINT_EXA_00004_svcGapLeft TINT_EXA_00004_svcGapRight
  have hrec := svcLen_recurrence n
  constructor <;> linarith

lemma svcLeft_child_even (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcLeft (n + 1) ⟨2 * j.val, by
      have h := j.isLt; rw [pow_succ]; omega⟩ =
    TINT_EXA_00004_svcLeft n j := by
  rw [svcLeft_succ]
  have hmod : (2 * j.val) % 2 = 0 := by omega
  have hp : parentIdx (⟨2 * j.val, by have h := j.isLt; rw [pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = j :=
    Fin.ext (by simp [parentIdx])
  rw [if_pos hmod, hp]

lemma svcLeft_child_odd (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcLeft (n + 1) ⟨2 * j.val + 1, by
      have h := j.isLt; rw [pow_succ]; omega⟩ =
    TINT_EXA_00004_svcGapRight n j := by
  rw [svcLeft_succ]
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have hp : parentIdx (⟨2 * j.val + 1, by have h := j.isLt; rw [pow_succ]; omega⟩ : Fin (2 ^ (n + 1))) = j :=
    Fin.ext (by simp [parentIdx]; omega)
  rw [if_neg hmod, hp]
  rfl

lemma svcLeft_zero (n : ℕ) :
    TINT_EXA_00004_svcLeft n ⟨0, pow_pos (by norm_num) n⟩ = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z : Fin (2 ^ n) := ⟨0, pow_pos (by norm_num) n⟩
    have h0 : (⟨0, pow_pos (by norm_num) (n + 1)⟩ : Fin (2 ^ (n + 1))) =
        ⟨2 * z.val, by have h := z.isLt; rw [pow_succ]; omega⟩ :=
      Fin.ext (by simp [z])
    rw [h0, svcLeft_child_even]
    exact ih

lemma svcRight_last (n : ℕ) :
    TINT_EXA_00004_svcLeft n ⟨2 ^ n - 1, Nat.sub_lt (pow_pos (by norm_num) n) (by norm_num)⟩ +
      TINT_EXA_00004_svcLen n = 1 := by
  induction n with
  | zero => simp [TINT_EXA_00004_svcLeft, svcLen_zero]
  | succ n ih =>
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    let last_n : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
    have hlast : (⟨2 ^ (n + 1) - 1, Nat.sub_lt (pow_pos (by norm_num) (n + 1)) (by norm_num)⟩ :
        Fin (2 ^ (n + 1))) =
        ⟨2 * last_n.val + 1, by rw [pow_succ]; dsimp [last_n]; omega⟩ :=
      Fin.ext (by dsimp [last_n]; rw [pow_succ]; omega)
    rw [hlast, svcLeft_child_odd]
    unfold TINT_EXA_00004_svcGapRight
    have hrec := svcLen_recurrence n
    linarith

lemma svcInterval_separated (n : ℕ) :
    ∀ {j₁ j₂ : Fin (2 ^ n)}, j₁ < j₂ →
      TINT_EXA_00004_svcLeft n j₁ + TINT_EXA_00004_svcLen n < TINT_EXA_00004_svcLeft n j₂ := by
  induction n with
  | zero =>
    intro j₁ j₂ hlt; exfalso
    have h1 := j₁.isLt; have h2 := j₂.isLt; simp only [pow_zero] at h1 h2
    have : j₁.val < j₂.val := hlt
    omega
  | succ n ih =>
    intro j₁ j₂ hlt
    let q₁ : Fin (2 ^ n) := parentIdx j₁
    let q₂ : Fin (2 ^ n) := parentIdx j₂
    have hlt_val : j₁.val < j₂.val := hlt
    have hq_le : q₁.val ≤ q₂.val := Nat.div_le_div_right (le_of_lt hlt_val)
    have hrec := svcLen_recurrence n
    have hgap_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
    rcases eq_or_lt_of_le hq_le with hqeq | hqlt
    · have hq : q₁ = q₂ := Fin.ext hqeq
      have h1m : j₁.val % 2 = 0 := by dsimp [q₁, q₂, parentIdx] at hqeq; omega
      have h2m : j₂.val % 2 ≠ 0 := by dsimp [q₁, q₂, parentIdx] at hqeq; omega
      have hL1 : TINT_EXA_00004_svcLeft (n + 1) j₁ = TINT_EXA_00004_svcLeft n q₁ := by
        rw [svcLeft_succ, if_pos h1m]
      have hL2 : TINT_EXA_00004_svcLeft (n + 1) j₂ =
          TINT_EXA_00004_svcLeft n q₁ + TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1) := by
        rw [svcLeft_succ, if_neg h2m]
        change TINT_EXA_00004_svcLeft n q₂ + TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1) = _
        rw [← hq]
      linarith
    · have hsep := ih (show q₁ < q₂ from hqlt)
      have h1 : TINT_EXA_00004_svcLeft (n + 1) j₁ + TINT_EXA_00004_svcLen (n + 1) ≤
          TINT_EXA_00004_svcLeft n q₁ + TINT_EXA_00004_svcLen n := by
        rw [svcLeft_succ]
        change (if j₁.val % 2 = 0 then TINT_EXA_00004_svcLeft n q₁
          else TINT_EXA_00004_svcLeft n q₁ + TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1)) +
          TINT_EXA_00004_svcLen (n + 1) ≤ _
        split_ifs
        · linarith [svcLen_pos (n + 1)]
        · linarith
      have h2 : TINT_EXA_00004_svcLeft n q₂ ≤ TINT_EXA_00004_svcLeft (n + 1) j₂ := by
        rw [svcLeft_succ]
        change TINT_EXA_00004_svcLeft n q₂ ≤
          if j₂.val % 2 = 0 then TINT_EXA_00004_svcLeft n q₂
          else TINT_EXA_00004_svcLeft n q₂ + TINT_EXA_00004_svcLen (n + 1) + (1 / 4 : ℝ) ^ (n + 1)
        split_ifs
        · exact le_rfl
        · linarith [svcLen_pos (n + 1)]
      linarith

lemma svcInterval_disjoint (n : ℕ) {j₁ j₂ : Fin (2 ^ n)} (hne : j₁ ≠ j₂) :
    Disjoint (TINT_EXA_00004_svcInterval n j₁) (TINT_EXA_00004_svcInterval n j₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hsep := svcInterval_separated n (show j₁ < j₂ from hlt)
    linarith [hx1.2, hx2.1]
  · have hsep := svcInterval_separated n (show j₂ < j₁ from hgt)
    linarith [hx2.2, hx1.1]

lemma svcInterval_subset_Icc01 (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcInterval n j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  let j0 : Fin (2 ^ n) := ⟨0, hpos⟩
  let jL : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
  have hleft : (0 : ℝ) ≤ TINT_EXA_00004_svcLeft n j := by
    by_cases h0 : j = j0
    · rw [h0, svcLeft_zero]
    · have hlt : j0 < j := by
        show (0 : ℕ) < j.val
        have : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        omega
      have := svcInterval_separated n hlt
      rw [svcLeft_zero] at this
      linarith [svcLen_pos n]
  have hright : TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n ≤ 1 := by
    by_cases hL : j = jL
    · rw [hL, svcRight_last]
    · have hlt : j < jL := by
        show j.val < 2 ^ n - 1
        have := j.isLt
        have : j.val ≠ 2 ^ n - 1 := fun h => hL (Fin.ext h)
        omega
      have := svcInterval_separated n hlt
      linarith [svcRight_last n, svcLen_pos n]
  exact ⟨le_trans hleft hx.1, le_trans hx.2 hright⟩

lemma svcGap_subset_interval (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcGap n j ⊆ TINT_EXA_00004_svcInterval n j := by
  intro x hx
  unfold TINT_EXA_00004_svcGap TINT_EXA_00004_svcGapLeft TINT_EXA_00004_svcGapRight at hx
  have hrec := svcLen_recurrence n
  exact ⟨by linarith [hx.1, svcLen_pos (n + 1)], by linarith [hx.2, svcLen_pos (n + 1)]⟩

lemma svcGap_subset_Ioo01 (n : ℕ) (j : Fin (2 ^ n)) :
    TINT_EXA_00004_svcGap n j ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  have hsub := svcInterval_subset_Icc01 n j
  have hL : (0 : ℝ) ≤ TINT_EXA_00004_svcLeft n j :=
    (hsub ⟨le_rfl, by linarith [svcLen_pos n]⟩).1
  have hR : TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n ≤ 1 :=
    (hsub ⟨by linarith [svcLen_pos n], le_rfl⟩).2
  unfold TINT_EXA_00004_svcGap TINT_EXA_00004_svcGapLeft TINT_EXA_00004_svcGapRight at hx
  have hrec := svcLen_recurrence n
  exact ⟨by linarith [hx.1, svcLen_pos (n + 1)], by linarith [hx.2, svcLen_pos (n + 1)]⟩

lemma svcStage_zero : TINT_EXA_00004_svcStage 0 = Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [TINT_EXA_00004_svcStage, Set.mem_iUnion, TINT_EXA_00004_svcInterval, svcLen_zero]
  constructor
  · rintro ⟨j, hj⟩; simpa [TINT_EXA_00004_svcLeft] using hj
  · intro hx; exact ⟨⟨0, by norm_num⟩, by simpa [TINT_EXA_00004_svcLeft] using hx⟩

lemma svcStage_succ_eq_diff (n : ℕ) :
    TINT_EXA_00004_svcStage (n + 1) =
      TINT_EXA_00004_svcStage n \ (⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcGap n j) := by
  ext x
  simp only [TINT_EXA_00004_svcStage, Set.mem_sdiff, Set.mem_iUnion, not_exists]
  have hrec := svcLen_recurrence n
  constructor
  · rintro ⟨k, hk⟩
    let q : Fin (2 ^ n) := parentIdx k
    have hk_rw : x ∈ Set.Icc (TINT_EXA_00004_svcLeft (n + 1) k)
        (TINT_EXA_00004_svcLeft (n + 1) k + TINT_EXA_00004_svcLen (n + 1)) := hk
    rw [svcLeft_succ] at hk_rw
    have hq_mem : x ∈ TINT_EXA_00004_svcInterval n q := by
      unfold TINT_EXA_00004_svcInterval
      split_ifs at hk_rw
      · exact ⟨hk_rw.1, by linarith [hk_rw.2, svcLen_pos (n + 1), (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1))]⟩
      · exact ⟨by linarith [hk_rw.1, svcLen_pos (n + 1), (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1))],
               by linarith [hk_rw.2]⟩
    refine ⟨⟨q, hq_mem⟩, fun j hj => ?_⟩
    by_cases hqj : q = j
    · subst hqj
      unfold TINT_EXA_00004_svcGap TINT_EXA_00004_svcGapLeft TINT_EXA_00004_svcGapRight at hj
      split_ifs at hk_rw
      · linarith [hk_rw.2, hj.1]
      · linarith [hk_rw.1, hj.2]
    · exact Set.disjoint_left.mp (svcInterval_disjoint n hqj) hq_mem (svcGap_subset_interval n j hj)
  · rintro ⟨⟨q, hq⟩, hnotgap⟩
    have hng := hnotgap q
    unfold TINT_EXA_00004_svcGap TINT_EXA_00004_svcGapLeft TINT_EXA_00004_svcGapRight at hng
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hng
    rcases hng with hle | hge
    · refine ⟨⟨2 * q.val, by have h := q.isLt; rw [pow_succ]; omega⟩, ?_⟩
      unfold TINT_EXA_00004_svcInterval
      rw [svcLeft_child_even]
      exact ⟨hq.1, hle⟩
    · refine ⟨⟨2 * q.val + 1, by have h := q.isLt; rw [pow_succ]; omega⟩, ?_⟩
      unfold TINT_EXA_00004_svcInterval
      rw [svcLeft_child_odd]
      unfold TINT_EXA_00004_svcGapRight
      exact ⟨hge, by linarith [hq.2]⟩

lemma svcStage_antitone {m n : ℕ} (hmn : m ≤ n) :
    TINT_EXA_00004_svcStage n ⊆ TINT_EXA_00004_svcStage m := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro x hx
    rw [svcStage_succ_eq_diff] at hx
    exact ih hx.1

lemma svcGaps_pairwise_disjoint :
    ∀ {n₁ n₂ : ℕ} {j₁ : Fin (2 ^ n₁)} {j₂ : Fin (2 ^ n₂)},
      (⟨n₁, j₁⟩ : Σ n : ℕ, Fin (2 ^ n)) ≠ ⟨n₂, j₂⟩ →
      Disjoint (TINT_EXA_00004_svcGap n₁ j₁) (TINT_EXA_00004_svcGap n₂ j₂) := by
  intro n₁ n₂ j₁ j₂ hne
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have h2 : x ∈ TINT_EXA_00004_svcStage n₂ :=
      Set.mem_iUnion.mpr ⟨j₂, svcGap_subset_interval n₂ j₂ hx2⟩
    have h1 : x ∈ TINT_EXA_00004_svcStage (n₁ + 1) := svcStage_antitone hlt h2
    rw [svcStage_succ_eq_diff] at h1
    exact h1.2 (Set.mem_iUnion.mpr ⟨j₁, hx1⟩)
  · have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    exact (svcInterval_disjoint n₁ hjne).mono
      (svcGap_subset_interval n₁ j₁) (svcGap_subset_interval n₁ j₂)
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : x ∈ TINT_EXA_00004_svcStage n₁ :=
      Set.mem_iUnion.mpr ⟨j₁, svcGap_subset_interval n₁ j₁ hx1⟩
    have h2 : x ∈ TINT_EXA_00004_svcStage (n₂ + 1) := svcStage_antitone hgt h1
    rw [svcStage_succ_eq_diff] at h2
    exact h2.2 (Set.mem_iUnion.mpr ⟨j₂, hx2⟩)

lemma svc_compl_eq_iUnion_gaps :
    Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet =
      ⋃ n : ℕ, ⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcGap n j := by
  ext x
  simp only [Set.mem_sdiff, TINT_EXA_00004_svcSet, Set.mem_iInter, not_forall, Set.mem_iUnion]
  constructor
  · rintro ⟨hx01, ⟨N, hN⟩⟩
    have h0 : x ∈ TINT_EXA_00004_svcStage 0 := by rwa [svcStage_zero]
    have hex : ∀ m : ℕ, x ∉ TINT_EXA_00004_svcStage m →
        ∃ n : ℕ, x ∈ TINT_EXA_00004_svcStage n ∧ x ∉ TINT_EXA_00004_svcStage (n + 1) := by
      intro m
      induction m with
      | zero => intro h; exact absurd h0 h
      | succ m ih =>
        intro hm1
        by_cases hm : x ∈ TINT_EXA_00004_svcStage m
        · exact ⟨m, hm, hm1⟩
        · exact ih hm
    obtain ⟨n, hxn, hxn1⟩ := hex N hN
    rw [svcStage_succ_eq_diff] at hxn1
    have hgap : x ∈ ⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcGap n j := by
      by_contra hnot; exact hxn1 ⟨hxn, hnot⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hgap
    exact ⟨n, j, hj⟩
  · rintro ⟨n, j, hj⟩
    refine ⟨svcInterval_subset_Icc01 n j (svcGap_subset_interval n j hj), n + 1, ?_⟩
    rw [svcStage_succ_eq_diff]
    intro hmem
    exact hmem.2 (Set.mem_iUnion.mpr ⟨j, hj⟩)

lemma svcGaps_partial_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ j : Fin (2 ^ n),
      (TINT_EXA_00004_svcGapRight n j - TINT_EXA_00004_svcGapLeft n j) =
    1 / 2 - (1 / 2 : ℝ) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstage : ∑ j : Fin (2 ^ N),
        (TINT_EXA_00004_svcGapRight N j - TINT_EXA_00004_svcGapLeft N j) =
        (1 / 2 : ℝ) ^ (N + 2) := by
      simp_rw [svcGap_width]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ N * (1 / 4 : ℝ) ^ N = (1 / 2 : ℝ) ^ N := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ N * (1 / 4 : ℝ) ^ (N + 1)
          = ((2 : ℝ) ^ N * (1 / 4 : ℝ) ^ N) * (1 / 4 : ℝ) := by rw [pow_succ]; ring
        _ = (1 / 2 : ℝ) ^ N * (1 / 4 : ℝ) := by rw [h1]
        _ = (1 / 2 : ℝ) ^ (N + 2) := by rw [pow_succ, pow_succ]; ring
    rw [hstage, pow_succ (1 / 2 : ℝ) (N + 1)]
    ring

/-! ### `TINT-PRO-00019` (§4.3.2): Propiedades estructurales, cota `> 1/2` e inintegrabilidad de `1_K` -/

/-- `TINT-PRO-00019` (Parte 1): Geometría de etapas, sumas retiradas, `0, 1 ∈ K` y compacidad. -/
theorem TINT_PRO_00019_structure :
    (∀ n : ℕ, (2 : ℝ) ^ n * TINT_EXA_00004_svcLen n = 1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) ∧
    (∀ N : ℕ, ∑ n ∈ Finset.range N, ∑ j : Fin (2 ^ n),
        (TINT_EXA_00004_svcGapRight n j - TINT_EXA_00004_svcGapLeft n j) =
        1 / 2 - (1 / 2 : ℝ) ^ (N + 1)) ∧
    HasSum (fun n : ℕ => ∑ j : Fin (2 ^ n),
        (TINT_EXA_00004_svcGapRight n j - TINT_EXA_00004_svcGapLeft n j)) (1 / 2) ∧
    (Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet =
        ⋃ n : ℕ, ⋃ j : Fin (2 ^ n), TINT_EXA_00004_svcGap n j) ∧
    (0 : ℝ) ∈ TINT_EXA_00004_svcSet ∧
    (1 : ℝ) ∈ TINT_EXA_00004_svcSet ∧
    IsClosed TINT_EXA_00004_svcSet ∧
    IsCompact TINT_EXA_00004_svcSet := by
  have hhasSum : HasSum (fun n : ℕ => ∑ j : Fin (2 ^ n),
      (TINT_EXA_00004_svcGapRight n j - TINT_EXA_00004_svcGapLeft n j)) (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [svcGaps_partial_sum]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      have hsub := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub h0
      simpa using hsub
    · intro n
      refine Finset.sum_nonneg fun j _ => ?_
      rw [svcGap_width]; positivity
  have h0_mem : (0 : ℝ) ∈ TINT_EXA_00004_svcSet := by
    rw [TINT_EXA_00004_svcSet, Set.mem_iInter]
    intro n
    refine Set.mem_iUnion.mpr ⟨⟨0, pow_pos (by norm_num) n⟩, ?_⟩
    unfold TINT_EXA_00004_svcInterval
    rw [svcLeft_zero]
    exact ⟨le_rfl, by linarith [svcLen_pos n]⟩
  have h1_mem : (1 : ℝ) ∈ TINT_EXA_00004_svcSet := by
    rw [TINT_EXA_00004_svcSet, Set.mem_iInter]
    intro n
    refine Set.mem_iUnion.mpr ⟨⟨2 ^ n - 1, Nat.sub_lt (pow_pos (by norm_num) n) (by norm_num)⟩, ?_⟩
    unfold TINT_EXA_00004_svcInterval
    rw [svcRight_last]
    exact ⟨by linarith [svcRight_last n, svcLen_pos n], le_rfl⟩
  have hclosed : IsClosed TINT_EXA_00004_svcSet := by
    refine isClosed_iInter fun n => ?_
    exact isClosed_iUnion_of_finite fun j => isClosed_Icc
  have hsub01 : TINT_EXA_00004_svcSet ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h0 := Set.mem_iInter.mp hx 0
    rwa [svcStage_zero] at h0
  have hcompact : IsCompact TINT_EXA_00004_svcSet :=
    isCompact_Icc.of_isClosed_subset hclosed hsub01
  exact ⟨svcLen_total, svcGaps_partial_sum, hhasSum, svc_compl_eq_iUnion_gaps,
    h0_mem, h1_mem, hclosed, hcompact⟩

/-- `TINT-PRO-00019` (Parte 2): `K` no contiene ningún intervalo no degenerado y todo entorno
de cada `x₀ ∈ K` encierra un hueco abierto retirado completo `J_{n+1, j}`. -/
theorem TINT_PRO_00019_nowhere_dense :
    (∀ u v : ℝ, u < v → ¬ Set.Icc u v ⊆ TINT_EXA_00004_svcSet) ∧
    (∀ x₀ ∈ TINT_EXA_00004_svcSet, ∀ δ > 0,
      ∃ (n : ℕ) (j : Fin (2 ^ n)),
        TINT_EXA_00004_svcGap n j ⊆ Set.Ioo (x₀ - δ) (x₀ + δ)) := by
  have hlen_t0 : Filter.Tendsto TINT_EXA_00004_svcLen Filter.atTop (nhds 0) := by
    unfold TINT_EXA_00004_svcLen
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    simpa using (h1.add h2).div_const 2
  constructor
  · intro u v huv hsub
    have hv_u : 0 < v - u := sub_pos.mpr huv
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlen_t0 (v - u) hv_u
    have hln : TINT_EXA_00004_svcLen n < v - u := by
      have := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (svcLen_pos n)] at this
      exact this
    have hu_n : u ∈ TINT_EXA_00004_svcStage n :=
      Set.mem_iInter.mp (hsub ⟨le_rfl, le_of_lt huv⟩) n
    have hv_n : v ∈ TINT_EXA_00004_svcStage n :=
      Set.mem_iInter.mp (hsub ⟨le_of_lt huv, le_rfl⟩) n
    obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hu_n
    obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hv_n
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      linarith [hj₁.1, hj₂.2, hln]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjeq) with hlt | hgt
      · let j₁' : Fin (2 ^ n) := ⟨j₁.val + 1, by have := j₂.isLt; omega⟩
        have hsep := svcInterval_separated n (show j₁ < j₁' from by show j₁.val < j₁.val + 1; omega)
        have hj1'_le_j2 : TINT_EXA_00004_svcLeft n j₁' ≤ TINT_EXA_00004_svcLeft n j₂ := by
          by_cases heq' : j₁' = j₂
          · rw [heq']
          · have hlt' : j₁' < j₂ := by
              show j₁.val + 1 < j₂.val
              have hne' : j₁.val + 1 ≠ j₂.val := fun h => heq' (Fin.ext h)
              omega
            linarith [svcInterval_separated n hlt', svcLen_pos n]
        set mid : ℝ := (TINT_EXA_00004_svcLeft n j₁ + TINT_EXA_00004_svcLen n +
            TINT_EXA_00004_svcLeft n j₁') / 2 with hmid_def
        have hmid_cc : mid ∈ Set.Icc u v :=
          ⟨by linarith [hj₁.2, hsep, hmid_def], by linarith [hj₂.1, hsep, hj1'_le_j2, hmid_def]⟩
        have hmid_n : mid ∈ TINT_EXA_00004_svcStage n := Set.mem_iInter.mp (hsub hmid_cc) n
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmid_n
        rcases le_or_gt j.val j₁.val with hle | hgt'
        · have hR : TINT_EXA_00004_svcLeft n j + TINT_EXA_00004_svcLen n ≤
              TINT_EXA_00004_svcLeft n j₁ + TINT_EXA_00004_svcLen n := by
            rcases eq_or_lt_of_le hle with hjeq' | hjlt
            · have : j = j₁ := Fin.ext hjeq'; rw [this]
            · have hsep' := svcInterval_separated n (show j < j₁ from hjlt)
              linarith [svcLen_pos n]
          linarith [hj.2, hsep, hmid_def]
        · have hL : TINT_EXA_00004_svcLeft n j₁' ≤ TINT_EXA_00004_svcLeft n j := by
            rcases eq_or_lt_of_le (show j₁'.val ≤ j.val by dsimp [j₁']; omega) with heq' | hlt'
            · have : j₁' = j := Fin.ext heq'; rw [this]
            · linarith [svcInterval_separated n (show j₁' < j from hlt'), svcLen_pos n]
          linarith [hj.1, hsep, hmid_def]
      · have hsep := svcInterval_separated n (show j₂ < j₁ from hgt)
        linarith [hj₁.1, hj₂.2, huv]
  · intro x₀ hx₀ δ hδ
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlen_t0 δ hδ
    have hln : TINT_EXA_00004_svcLen n < δ := by
      have := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (svcLen_pos n)] at this
      exact this
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx₀ n)
    refine ⟨n, j, fun y hy => ?_⟩
    have hyI := svcGap_subset_interval n j hy
    exact ⟨by linarith [hj.2, hyI.1, hln], by linarith [hj.1, hyI.2, hln]⟩

/-- `TINT-PRO-00019` (Parte 3a): Toda cubierta abierta finita de `K` tiene longitud total `> 1/2`. -/
theorem TINT_PRO_00019_finite_cover_gt_half {m : ℕ} (a b : Fin m → ℝ)
    (hab : ∀ r : Fin m, a r < b r)
    (hcov : TINT_EXA_00004_svcSet ⊆ ⋃ r : Fin m, Set.Ioo (a r) (b r)) :
    (1 / 2 : ℝ) < ∑ r : Fin m, (b r - a r) := by
  classical
  let ι := Sum (Fin m) (Σ n : ℕ, Fin (2 ^ n))
  let U : ι → Set ℝ := fun idx =>
    match idx with
    | Sum.inl r => Set.Ioo (a r) (b r)
    | Sum.inr ⟨n, j⟩ => TINT_EXA_00004_svcGap n j
  have hUopen : ∀ idx : ι, IsOpen (U idx) := by
    intro idx; rcases idx with r | ⟨n, j⟩ <;> exact isOpen_Ioo
  have hUcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ idx : ι, U idx := by
    intro x hx
    by_cases hxK : x ∈ TINT_EXA_00004_svcSet
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov hxK)
      exact Set.mem_iUnion.mpr ⟨Sum.inl r, hr⟩
    · have hxc : x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := ⟨hx, hxK⟩
      rw [svc_compl_eq_iUnion_gaps] at hxc
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxc
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
      exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨n, j⟩, hj⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUopen hUcov
  let tL : Finset (Fin m) := Finset.univ.filter (fun r => Sum.inl r ∈ t)
  let tR : Finset (Σ n : ℕ, Fin (2 ^ n)) :=
    t.biUnion (fun idx => match idx with | Sum.inl _ => ∅ | Sum.inr p => {p})
  let N : ℕ := tR.sup (fun p => p.1 + 1)
  have hR_sum_le : ∑ p ∈ tR, (TINT_EXA_00004_svcGapRight p.1 p.2 - TINT_EXA_00004_svcGapLeft p.1 p.2) ≤
      1 / 2 - (1 / 2 : ℝ) ^ (N + 1) := by
    rw [← svcGaps_partial_sum N]
    have hmaps : ∀ p ∈ tR, p.1 ∈ Finset.range N := fun p hp =>
      Finset.mem_range.mpr (Finset.le_sup (f := fun q : Σ n : ℕ, Fin (2 ^ n) => q.1 + 1) hp)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun n _ => ?_
    have hcard : (tR.filter (fun p => p.1 = n)).card ≤ 2 ^ n := by
      have hle : (tR.filter (fun p => p.1 = n)).card ≤ (Finset.range (2 ^ n)).card := by
        refine Finset.card_le_card_of_injOn (fun p => p.2.val) ?_ ?_
        · intro p hp
          have hpn : p.1 = n := (Finset.mem_filter.mp hp).2
          exact Finset.mem_range.mpr (hpn ▸ p.2.isLt)
        · intro p₁ hp₁ p₂ hp₂ hval
          have h1 : p₁.1 = n := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = n := (Finset.mem_filter.mp hp₂).2
          cases p₁ with
          | mk n₁ j₁ =>
            cases p₂ with
            | mk n₂ j₂ =>
              dsimp at h1 h2 hval
              subst h1; subst h2
              congr 1
              exact Fin.ext hval
      simpa using hle
    calc ∑ p ∈ tR.filter (fun p => p.1 = n),
          (TINT_EXA_00004_svcGapRight p.1 p.2 - TINT_EXA_00004_svcGapLeft p.1 p.2)
        = ∑ _p ∈ tR.filter (fun p => p.1 = n), (1 / 4 : ℝ) ^ (n + 1) :=
          Finset.sum_congr rfl fun p hp => by
            rw [svcGap_width, (Finset.mem_filter.mp hp).2]
      _ = ((tR.filter (fun p => p.1 = n)).card : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ∑ j : Fin (2 ^ n), (TINT_EXA_00004_svcGapRight n j - TINT_EXA_00004_svcGapLeft n j) := by
          simp_rw [svcGap_width]
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  -- Reconstruimos `t = tL.image Sum.inl ∪ tR.image Sum.inr` (unión disjunta)
  have ht_eq : t = tL.image Sum.inl ∪ tR.image Sum.inr := by
    ext idx
    simp only [Finset.mem_union, Finset.mem_image, tL, tR, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion]
    cases idx with
    | inl r =>
      constructor
      · intro h; exact Or.inl ⟨r, h, rfl⟩
      · rintro (⟨r', hr', heq⟩ | ⟨p, _, heq⟩)
        · cases heq; exact hr'
        · cases heq
    | inr p =>
      constructor
      · intro h; exact Or.inr ⟨p, ⟨Sum.inr p, h, Finset.mem_singleton_self p⟩, rfl⟩
      · rintro (⟨r', _, heq⟩ | ⟨p', ⟨idx', hidx', hp'⟩, heq⟩)
        · cases heq
        · cases heq
          cases idx' with
          | inl _ => simp at hp'
          | inr q => simp only [Finset.mem_singleton] at hp'; subst hp'; exact hidx'
  have hdisj_LR : Disjoint (tL.image Sum.inl) (tR.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h2
    cases hp
  have ht_nonempty : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := ht (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    simp [hemp] at h0
  let e := t.equivFin
  let α : Fin t.card → ℝ := fun k =>
    match (e.symm k).val with
    | Sum.inl r => a r
    | Sum.inr p => TINT_EXA_00004_svcGapLeft p.1 p.2
  let β : Fin t.card → ℝ := fun k =>
    match (e.symm k).val with
    | Sum.inl r => b r
    | Sum.inr p => TINT_EXA_00004_svcGapRight p.1 p.2
  have hαβ : ∀ k : Fin t.card, α k < β k := by
    intro k; dsimp only [α, β]
    cases (e.symm k).val with
    | inl r => exact hab r
    | inr p => exact svcGap_lt p.1 p.2
  have hcov_fin : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k : Fin t.card, Set.Ioo (α k) (β k) := by
    intro x hx
    obtain ⟨idx, hidx_t, hxU⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨idx, hidx_t⟩, ?_⟩
    dsimp only [α, β]
    rw [Equiv.symm_apply_apply]
    cases idx with
    | inl r => exact hxU
    | inr p => exact hxU
  have hgt1 : (1 : ℝ) < ∑ k : Fin t.card, (β k - α k) := by
    have := TINT_PRO_00014_interval_cover_length_gt t.card zero_lt_one α β
      (Finset.card_pos.mpr ht_nonempty) hαβ hcov_fin
    linarith
  let w : ι → ℝ := fun idx =>
    match idx with
    | Sum.inl r => b r - a r
    | Sum.inr p => TINT_EXA_00004_svcGapRight p.1 p.2 - TINT_EXA_00004_svcGapLeft p.1 p.2
  have hsum_split : ∑ k : Fin t.card, (β k - α k) =
      ∑ r ∈ tL, (b r - a r) +
      ∑ p ∈ tR, (TINT_EXA_00004_svcGapRight p.1 p.2 - TINT_EXA_00004_svcGapLeft p.1 p.2) := by
    have h1 : ∑ k : Fin t.card, (β k - α k) = ∑ idx ∈ t, w idx := by
      rw [← Finset.sum_attach t]
      refine Fintype.sum_equiv e.symm _ _ fun k => ?_
      dsimp only [α, β, w]
      cases (e.symm k).val <;> rfl
    rw [h1, ht_eq, Finset.sum_union hdisj_LR,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hL_le : ∑ r ∈ tL, (b r - a r) ≤ ∑ r : Fin m, (b r - a r) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ => sub_nonneg.mpr (le_of_lt (hab r)))
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
  linarith

/-- `TINT-PRO-00019` (Parte 3b): Toda cubierta abierta numerable de `K` tiene serie `> 1/2`, y
`K` no tiene contenido nulo ni medida nula elemental. -/
theorem TINT_PRO_00019_not_measureZero :
    (∀ (a b : ℕ → ℝ), (∀ r, a r < b r) → Summable (fun r => b r - a r) →
      TINT_EXA_00004_svcSet ⊆ ⋃ r : ℕ, Set.Ioo (a r) (b r) →
      (1 / 2 : ℝ) < ∑' r : ℕ, (b r - a r)) ∧
    ¬ TINT_DEF_00007_HasContentZero TINT_EXA_00004_svcSet ∧
    ¬ TINT_DEF_00007_HasElementalMeasureZero TINT_EXA_00004_svcSet := by
  have hcount : ∀ (a b : ℕ → ℝ), (∀ r, a r < b r) → Summable (fun r => b r - a r) →
      TINT_EXA_00004_svcSet ⊆ ⋃ r : ℕ, Set.Ioo (a r) (b r) →
      (1 / 2 : ℝ) < ∑' r : ℕ, (b r - a r) := by
    intro a b hab hsum hcov
    have hcomp := TINT_PRO_00019_structure.2.2.2.2.2.2.2
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun r => Set.Ioo (a r) (b r))
      (fun _ => isOpen_Ioo) hcov
    let e := F.equivFin
    let a' : Fin F.card → ℝ := fun k => a (e.symm k).val
    let b' : Fin F.card → ℝ := fun k => b (e.symm k).val
    have hgt := TINT_PRO_00019_finite_cover_gt_half a' b'
      (fun k => hab (e.symm k).val) (fun x hx => by
        obtain ⟨r, hrF, hxr⟩ := Set.mem_iUnion₂.mp (hF hx)
        refine Set.mem_iUnion.mpr ⟨e ⟨r, hrF⟩, ?_⟩
        dsimp only [a', b']
        rw [Equiv.symm_apply_apply]; exact hxr)
    have hFeq : ∑ k : Fin F.card, (b' k - a' k) = ∑ r ∈ F, (b r - a r) := by
      rw [← Finset.sum_attach F]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    have hle : ∑ r ∈ F, (b r - a r) ≤ ∑' r : ℕ, (b r - a r) :=
      hsum.sum_le_tsum F (fun r _ => sub_nonneg.mpr (le_of_lt (hab r)))
    linarith
  have hnc : ¬ TINT_DEF_00007_HasContentZero TINT_EXA_00004_svcSet := by
    intro hc
    obtain ⟨m, a, b, _, hab, hcov, hlt⟩ := hc (1 / 2) (by norm_num)
    linarith [TINT_PRO_00019_finite_cover_gt_half a b hab hcov]
  have hnm : ¬ TINT_DEF_00007_HasElementalMeasureZero TINT_EXA_00004_svcSet := by
    intro hm
    obtain ⟨a, b, hab, hcov, hsum, hlt⟩ := hm (1 / 2) (by norm_num)
    linarith [hcount a b hab hsum hcov]
  exact ⟨hcount, hnc, hnm⟩

/-- Todo punto `x ∈ [a, b]` pertenece a algún subintervalo `[x_{k-1}, x_k]` de cualquier partición `P`. -/
lemma partition_exists_subinterval_mem {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ k : Fin P.n, x ∈ Set.Icc (P.leftPt k) (P.rightPt k) := by
  classical
  by_cases hxb : x = b
  · refine ⟨⟨P.n - 1, Nat.sub_lt P.n_pos Nat.one_pos⟩, ?_⟩
    have hR : P.rightPt ⟨P.n - 1, Nat.sub_lt P.n_pos Nat.one_pos⟩ = b := by
      have hsucc : (⟨P.n - 1, Nat.sub_lt P.n_pos Nat.one_pos⟩ : Fin P.n).succ = Fin.last P.n :=
        Fin.ext (by simp; have := P.n_pos; omega)
      rw [TINT_DEF_00003_Partition.rightPt, hsucc, P.pts_last]
    rw [hxb]
    exact ⟨by linarith [P.leftPt_lt_rightPt ⟨P.n - 1, Nat.sub_lt P.n_pos Nat.one_pos⟩, hR],
      by linarith [hR]⟩
  · have hx_lt_b : x < b := lt_of_le_of_ne hx.2 hxb
    let S : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun i => P.pts i ≤ x)
    have h0S : (0 : Fin (P.n + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [P.pts_zero]; exact hx.1⟩
    let i := S.max' ⟨0, h0S⟩
    have hi_le : P.pts i ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
    have hi_lt : i.val < P.n := by
      by_contra hge
      have hi_last : i = Fin.last P.n := Fin.ext (by have := i.isLt; simp; omega)
      rw [hi_last, P.pts_last] at hi_le
      linarith
    let k : Fin P.n := ⟨i.val, hi_lt⟩
    refine ⟨k, hi_le, ?_⟩
    by_contra hgt
    push Not at hgt
    have hk_in : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
    have hle_max := Finset.le_max' S k.succ hk_in
    have : i.val + 1 ≤ i.val := hle_max
    omega

open Classical in
/-- Función indicatriz `1_K` del conjunto de Smith–Volterra–Cantor. -/
noncomputable def TINT_PRO_00019_svcIndicator (x : ℝ) : ℝ :=
  if x ∈ TINT_EXA_00004_svcSet then 1 else 0

/-- `TINT-PRO-00019` (Parte 4 — Refutación de la conjetura de Hankel):
`D_{1_K} = K`, `∫_* 1_K = 0 < 1/2 ≤ ∫^* 1_K`, y `1_K ∉ ℛ([0, 1])`. -/
theorem TINT_PRO_00019_indicator_not_integrable :
    TINT_DEF_00006_discontSet (0 : ℝ) 1 TINT_PRO_00019_svcIndicator = TINT_EXA_00004_svcSet ∧
    TINT_DEF_00005_lowerIntegral zero_lt_one TINT_PRO_00019_svcIndicator = 0 ∧
    (1 / 2 : ℝ) ≤ TINT_DEF_00005_upperIntegral zero_lt_one TINT_PRO_00019_svcIndicator ∧
    TINT_PRO_00019_svcIndicator ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
  classical
  have hKsub : TINT_EXA_00004_svcSet ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx; have h0 := Set.mem_iInter.mp hx 0; rwa [svcStage_zero] at h0
  have hdiscont : TINT_DEF_00006_discontSet (0 : ℝ) 1 TINT_PRO_00019_svcIndicator =
      TINT_EXA_00004_svcSet := by
    ext x
    unfold TINT_DEF_00006_discontSet
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx01, hnc⟩
      by_contra hxK
      have hopen : IsOpen TINT_EXA_00004_svcSetᶜ := TINT_PRO_00019_structure.2.2.2.2.2.2.1.isOpen_compl
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen x hxK
      apply hnc
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨δ, hδ, fun y _ hyd => ?_⟩
      have hyK : y ∉ TINT_EXA_00004_svcSet := hball hyd
      simp only [TINT_PRO_00019_svcIndicator, if_neg hxK, if_neg hyK, dist_self]
      exact hε
    · intro hxK
      refine ⟨hKsub hxK, fun hcont => ?_⟩
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ, hδspec⟩ := hcont (1 / 2) (by norm_num)
      obtain ⟨n, j, hgap_sub⟩ := TINT_PRO_00019_nowhere_dense.2 x hxK δ hδ
      set y : ℝ := (TINT_EXA_00004_svcGapLeft n j + TINT_EXA_00004_svcGapRight n j) / 2 with hy_def
      have hy_gap : y ∈ TINT_EXA_00004_svcGap n j := by
        unfold TINT_EXA_00004_svcGap
        exact ⟨by linarith [svcGap_lt n j, hy_def], by linarith [svcGap_lt n j, hy_def]⟩
      have hy_01 : y ∈ Set.Icc (0 : ℝ) 1 :=
        svcInterval_subset_Icc01 n j (svcGap_subset_interval n j hy_gap)
      have hy_notK : y ∉ TINT_EXA_00004_svcSet := by
        have hc : y ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00004_svcSet := by
          rw [svc_compl_eq_iUnion_gaps]
          exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨j, hy_gap⟩⟩
        exact hc.2
      have hyd : dist y x < δ := by
        have hmem := hgap_sub hy_gap
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hdist := hδspec hy_01 hyd
      simp only [TINT_PRO_00019_svcIndicator, if_pos hxK, if_neg hy_notK, Real.dist_eq] at hdist
      norm_num at hdist
  have hlow_sum : ∀ P : TINT_DEF_00003_Partition 0 1 zero_lt_one,
      TINT_DEF_00004_lowerSum TINT_PRO_00019_svcIndicator P = 0 := by
    intro P
    unfold TINT_DEF_00004_lowerSum
    refine Finset.sum_eq_zero fun k _ => ?_
    have hinf0 : TINT_DEF_00004_subInf TINT_PRO_00019_svcIndicator P k = 0 := by
      unfold TINT_DEF_00004_subInf
      have hnot_sub := TINT_PRO_00019_nowhere_dense.1 (P.leftPt k) (P.rightPt k) (P.leftPt_lt_rightPt k)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨y, hy_cc, hy_notK⟩ := hnot_sub
      have h0mem : (0 : ℝ) ∈ TINT_PRO_00019_svcIndicator '' Set.Icc (P.leftPt k) (P.rightPt k) :=
        ⟨y, hy_cc, by simp [TINT_PRO_00019_svcIndicator, if_neg hy_notK]⟩
      have hbdd : BddBelow (TINT_PRO_00019_svcIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨0, by rintro _ ⟨t, _, rfl⟩; unfold TINT_PRO_00019_svcIndicator; split_ifs <;> norm_num⟩
      exact le_antisymm (csInf_le hbdd h0mem) (le_csInf ⟨0, h0mem⟩ fun _ ⟨t, _, ht⟩ => by
        rw [← ht]; unfold TINT_PRO_00019_svcIndicator; split_ifs <;> norm_num)
    rw [hinf0, zero_mul]
  have hlow_int : TINT_DEF_00005_lowerIntegral zero_lt_one TINT_PRO_00019_svcIndicator = 0 := by
    unfold TINT_DEF_00005_lowerIntegral
    have hrange : Set.range (TINT_DEF_00004_lowerSum (hab := zero_lt_one) TINT_PRO_00019_svcIndicator) = {0} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact hlow_sum P
      · rintro rfl; exact ⟨TINT_LEM_00003_equidistant zero_lt_one 1 le_rfl, hlow_sum _⟩
    rw [hrange, csSup_singleton]
  have hup_ge : ∀ P : TINT_DEF_00003_Partition 0 1 zero_lt_one,
      (1 / 2 : ℝ) ≤ TINT_DEF_00004_upperSum TINT_PRO_00019_svcIndicator P := by
    intro P
    by_contra hlt
    push Not at hlt
    set η : ℝ := 1 / 2 - TINT_DEF_00004_upperSum TINT_PRO_00019_svcIndicator P with hη_def
    have hη : 0 < η := sub_pos.mpr hlt
    let B : Finset (Fin P.n) := Finset.univ.filter
      (fun k => (Set.Icc (P.leftPt k) (P.rightPt k) ∩ TINT_EXA_00004_svcSet).Nonempty)
    have hS_ge_B : ∑ k ∈ B, P.width k ≤ TINT_DEF_00004_upperSum TINT_PRO_00019_svcIndicator P := by
      unfold TINT_DEF_00004_upperSum
      calc ∑ k ∈ B, P.width k
          = ∑ k ∈ B, TINT_DEF_00004_subSup TINT_PRO_00019_svcIndicator P k * P.width k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨z, hz_cc, hz_K⟩ := (Finset.mem_filter.mp hk).2
            have h1 : TINT_DEF_00004_subSup TINT_PRO_00019_svcIndicator P k = 1 := by
              unfold TINT_DEF_00004_subSup
              have hbdd : BddAbove (TINT_PRO_00019_svcIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
                ⟨1, by rintro _ ⟨t, _, rfl⟩; unfold TINT_PRO_00019_svcIndicator; split_ifs <;> norm_num⟩
              have h1mem : (1 : ℝ) ∈ TINT_PRO_00019_svcIndicator '' Set.Icc (P.leftPt k) (P.rightPt k) :=
                ⟨z, hz_cc, by simp [TINT_PRO_00019_svcIndicator, if_pos hz_K]⟩
              exact le_antisymm (csSup_le ⟨1, h1mem⟩ fun _ ⟨t, _, ht⟩ => by
                rw [← ht]; unfold TINT_PRO_00019_svcIndicator; split_ifs <;> norm_num)
                (le_csSup hbdd h1mem)
            rw [h1, one_mul]
        _ ≤ ∑ k : Fin P.n, TINT_DEF_00004_subSup TINT_PRO_00019_svcIndicator P k * P.width k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_
            have hnn : 0 ≤ TINT_DEF_00004_subSup TINT_PRO_00019_svcIndicator P k := by
              unfold TINT_DEF_00004_subSup
              have hbdd : BddAbove (TINT_PRO_00019_svcIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
                ⟨1, by rintro _ ⟨t, _, rfl⟩; unfold TINT_PRO_00019_svcIndicator; split_ifs <;> norm_num⟩
              have hle := le_csSup hbdd ⟨P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
              have h0 : 0 ≤ TINT_PRO_00019_svcIndicator (P.leftPt k) := by
                unfold TINT_PRO_00019_svcIndicator; split_ifs <;> norm_num
              linarith
            exact mul_nonneg hnn (le_of_lt (P.width_pos k))
    have hPn_pos : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast P.n_pos
    let e := B.equivFin
    let a' : Fin B.card → ℝ := fun i => P.leftPt (e.symm i).val - η / (2 * (P.n : ℝ))
    let b' : Fin B.card → ℝ := fun i => P.rightPt (e.symm i).val + η / (2 * (P.n : ℝ))
    have hab' : ∀ i : Fin B.card, a' i < b' i := fun i => by
      dsimp only [a', b']
      have := P.leftPt_lt_rightPt (e.symm i).val
      have : (0 : ℝ) < η / (2 * (P.n : ℝ)) := by positivity
      linarith
    have hcov' : TINT_EXA_00004_svcSet ⊆ ⋃ i : Fin B.card, Set.Ioo (a' i) (b' i) := by
      intro x hxK
      have hx01 := hKsub hxK
      obtain ⟨k, hk⟩ := partition_exists_subinterval_mem P hx01
      have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hk, hxK⟩⟩
      refine Set.mem_iUnion.mpr ⟨e ⟨k, hkB⟩, ?_⟩
      dsimp only [a', b']
      rw [Equiv.symm_apply_apply]
      have hpos : (0 : ℝ) < η / (2 * (P.n : ℝ)) := by positivity
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hgt := TINT_PRO_00019_finite_cover_gt_half a' b' hab' hcov'
    have hsum_eq : ∑ i : Fin B.card, (b' i - a' i) =
        ∑ k ∈ B, P.width k + (B.card : ℝ) * (η / (P.n : ℝ)) := by
      have h1 : ∑ i : Fin B.card, (b' i - a' i) =
          ∑ k ∈ B, (P.width k + η / (P.n : ℝ)) := by
        rw [← Finset.sum_attach B]
        refine Fintype.sum_equiv e.symm _ _ fun i => ?_
        dsimp only [a', b', TINT_DEF_00003_Partition.width]; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (B.card : ℝ) ≤ (P.n : ℝ) := by
      have hle : B.card ≤ P.n := by
        calc B.card ≤ (Finset.univ : Finset (Fin P.n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = P.n := Fintype.card_fin P.n
      exact_mod_cast hle
    have hterm_le : (B.card : ℝ) * (η / (P.n : ℝ)) ≤ η := by
      calc (B.card : ℝ) * (η / (P.n : ℝ))
          ≤ (P.n : ℝ) * (η / (P.n : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = η := mul_div_cancel₀ η (ne_of_gt hPn_pos)
    linarith [hη_def]
  have hup_int : (1 / 2 : ℝ) ≤ TINT_DEF_00005_upperIntegral zero_lt_one TINT_PRO_00019_svcIndicator := by
    unfold TINT_DEF_00005_upperIntegral
    refine le_csInf ⟨_, TINT_LEM_00003_equidistant zero_lt_one 1 le_rfl, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    exact hup_ge P
  have hnot_int : TINT_PRO_00019_svcIndicator ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
    intro hint
    have heq : TINT_DEF_00005_lowerIntegral zero_lt_one TINT_PRO_00019_svcIndicator =
        TINT_DEF_00005_upperIntegral zero_lt_one TINT_PRO_00019_svcIndicator := hint.2
    linarith
  exact ⟨hdiscont, hlow_int, hup_int, hnot_int⟩

end TratadoIntegracion.Chapter4.SmithVolterraCantor
