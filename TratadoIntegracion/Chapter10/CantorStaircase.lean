import TratadoIntegracion.Chapter3.LebesgueVitaliCantor
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN

/-!
# Capítulo 10, Sección 10.3 — La función de Cantor–Lebesgue (escalera del diablo)

Certificación en nivel `lean-structural` sobre `ℝ` de los tres nodos de §10.3 de
`TINT-C10 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-EXA-00005` (`choice-use: none`): Sucesión uniforme `c_m` construida sobre las etapas
  `C_m` del conjunto ternario de Cantor (`TINT-EXA-00003`), cota `|c_{m+1} - c_m| ≤ 1/(6·2^m)`
  y límite uniforme `c` (función de Cantor–Lebesgue).
- `TINT-PRO-00050` (`choice-use: none`): Continuidad, monotonía, pertenencia a `BV([0, 1])`
  con `V_0^1(c) = 1`, `c(0) = 0`, `c(1) = 1`, constancia local y derivada nula en `[0, 1] \ C`,
  sobreyectividad `[0, 1] → [0, 1]` y `c '' C = [0, 1]`.
- `TINT-CEX-00028` (`choice-use: AC_omega`): `c' = 0` casi en todas partes,
  `∫_{[0, 1]} c' dλ₁ = 0 < 1 = c(1) - c(0)`, y violación de la propiedad `(N)` de Lusin
  con `λ₁(C) = 0` pero `λ₁(c '' C) = 1`.
-/

namespace TratadoIntegracion.Chapter10.CantorStaircase

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN

/-! ## `TINT-EXA-00005` — Construcción uniforme de la función de Cantor–Lebesgue `c` -/

/-- `TINT-EXA-00005` (Parte 1): Aproximación continua y lineal a trozos `c_m : ℝ → ℝ`
de la escalera de Cantor–Lebesgue. Sobre `[0, 1]` coincide exactamente con la fórmula
lineal de pendiente `(3/2)^m` en cada intervalo `I_{m, j}` de `C_m` y constante en cada
hueco abierto `G_{m, j}`. -/
noncomputable def TINT_EXA_00005_cantorStageFun : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 0 else if 1 < x then 1 else x
  | m + 1, x =>
      if x < 1 / 3 then TINT_EXA_00005_cantorStageFun m (3 * x) / 2
      else if x ≤ 2 / 3 then 1 / 2
      else (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2

private lemma cantorStageFun_eq_zero_of_le_zero :
    ∀ m : ℕ, ∀ x : ℝ, x ≤ 0 → TINT_EXA_00005_cantorStageFun m x = 0
  | 0, x, hx => by
    unfold TINT_EXA_00005_cantorStageFun
    split_ifs with h1 h2
    · rfl
    · linarith
    · linarith
  | m + 1, x, hx => by
    unfold TINT_EXA_00005_cantorStageFun
    rw [if_pos (by linarith), cantorStageFun_eq_zero_of_le_zero m (3 * x) (by linarith)]
    ring

private lemma cantorStageFun_eq_one_of_ge_one :
    ∀ m : ℕ, ∀ x : ℝ, 1 ≤ x → TINT_EXA_00005_cantorStageFun m x = 1
  | 0, x, hx => by
    unfold TINT_EXA_00005_cantorStageFun
    split_ifs with h1 h2
    · linarith
    · rfl
    · linarith
  | m + 1, x, hx => by
    unfold TINT_EXA_00005_cantorStageFun
    rw [if_neg (by linarith), if_neg (by linarith),
        cantorStageFun_eq_one_of_ge_one m (3 * x - 2) (by linarith)]
    ring

private lemma cantorStageFun_bounds :
    ∀ m : ℕ, ∀ x : ℝ, 0 ≤ TINT_EXA_00005_cantorStageFun m x ∧
      TINT_EXA_00005_cantorStageFun m x ≤ 1
  | 0, x => by
    unfold TINT_EXA_00005_cantorStageFun
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · constructor <;> linarith
  | m + 1, x => by
    unfold TINT_EXA_00005_cantorStageFun
    split_ifs with h1 h2
    · obtain ⟨a, b⟩ := cantorStageFun_bounds m (3 * x)
      constructor <;> linarith
    · norm_num
    · obtain ⟨a, b⟩ := cantorStageFun_bounds m (3 * x - 2)
      constructor <;> linarith

private lemma cantorStageFun_mono : ∀ m : ℕ, Monotone (TINT_EXA_00005_cantorStageFun m)
  | 0 => fun x y hxy => by
    unfold TINT_EXA_00005_cantorStageFun
    split_ifs <;> linarith
  | m + 1 => fun x y hxy => by
    have ih := cantorStageFun_mono m
    unfold TINT_EXA_00005_cantorStageFun
    by_cases hx1 : x < 1 / 3 <;> by_cases hy1 : y < 1 / 3
    · rw [if_pos hx1, if_pos hy1]; linarith [ih (show 3 * x ≤ 3 * y by linarith)]
    · rw [if_pos hx1, if_neg hy1]
      have hb := (cantorStageFun_bounds m (3 * x)).2
      split_ifs with hy2
      · linarith
      · have hlb := (cantorStageFun_bounds m (3 * y - 2)).1; linarith
    · linarith
    · rw [if_neg hx1, if_neg hy1]
      by_cases hx2 : x ≤ 2 / 3 <;> by_cases hy2 : y ≤ 2 / 3
      · rw [if_pos hx2, if_pos hy2]
      · rw [if_pos hx2, if_neg hy2]
        have hlb := (cantorStageFun_bounds m (3 * y - 2)).1; linarith
      · linarith
      · rw [if_neg hx2, if_neg hy2]; linarith [ih (show 3 * x - 2 ≤ 3 * y - 2 by linarith)]

private lemma cantorStageFun_continuous : ∀ m : ℕ, Continuous (TINT_EXA_00005_cantorStageFun m)
  | 0 => by
    have heq : TINT_EXA_00005_cantorStageFun 0 = fun x => max 0 (min 1 x) := by
      funext x
      unfold TINT_EXA_00005_cantorStageFun
      split_ifs with h1 h2
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [heq]
    exact continuous_const.max (continuous_const.min continuous_id)
  | m + 1 => by
    have ih := cantorStageFun_continuous m
    let f1 : ℝ → ℝ := fun x => TINT_EXA_00005_cantorStageFun m (3 * x) / 2
    let f2 : ℝ → ℝ := fun _ => (1 / 2 : ℝ)
    let f3 : ℝ → ℝ := fun x => (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2
    have h12 : Continuous (fun x => if x ≤ 1 / 3 then f1 x else f2 x) :=
      Continuous.if_le
        ((ih.comp (continuous_const.mul continuous_id)).div_const 2)
        continuous_const continuous_id continuous_const (fun x hx => by
          rw [hx]; dsimp [f1, f2]
          rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num,
              cantorStageFun_eq_one_of_ge_one m 1 le_rfl])
    have heq : TINT_EXA_00005_cantorStageFun (m + 1) =
        fun x => if x ≤ 2 / 3 then (if x ≤ 1 / 3 then f1 x else f2 x) else f3 x := by
      funext x
      unfold TINT_EXA_00005_cantorStageFun
      by_cases hlt : x < 1 / 3
      · rw [if_pos hlt, if_pos (by linarith : x ≤ 2 / 3), if_pos (le_of_lt hlt)]
      · rw [if_neg hlt]
        by_cases heq1 : x = 1 / 3
        · rw [heq1, if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3), if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
              if_pos (le_refl (1 / 3 : ℝ))]
          dsimp [f1]
          rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num,
              cantorStageFun_eq_one_of_ge_one m 1 le_rfl]
        · have hgt : ¬ x ≤ 1 / 3 := by intro hle; exact heq1 (le_antisymm hle (le_of_not_gt hlt))
          rw [if_neg hgt]
    rw [heq]
    refine Continuous.if_le h12
      ((continuous_const.add (ih.comp ((continuous_const.mul continuous_id).sub continuous_const))).div_const 2)
      continuous_id continuous_const fun x hx => ?_
    rw [hx, if_neg (by norm_num : ¬ (2 / 3 : ℝ) ≤ 1 / 3)]
    dsimp [f2, f3]
    rw [show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num,
        cantorStageFun_eq_zero_of_le_zero m 0 le_rfl]
    ring

/-- Cota exacta en tres tercios: `|c_{m+1}(x) - c_m(x)| ≤ 1 / (6 · 2^m)` para todo `x ∈ ℝ`. -/
theorem TINT_EXA_00005_cantorStageFun_step_bound :
    ∀ m : ℕ, ∀ x : ℝ,
      |TINT_EXA_00005_cantorStageFun (m + 1) x - TINT_EXA_00005_cantorStageFun m x| ≤
        1 / (6 * (2 : ℝ) ^ m)
  | 0, x => by
    simp only [pow_zero, mul_one]
    have h0 : TINT_EXA_00005_cantorStageFun 0 x = if x < 0 then 0 else if 1 < x then 1 else x := rfl
    have h1 : TINT_EXA_00005_cantorStageFun 1 x =
        if x < 1 / 3 then TINT_EXA_00005_cantorStageFun 0 (3 * x) / 2
        else if x ≤ 2 / 3 then 1 / 2
        else (1 + TINT_EXA_00005_cantorStageFun 0 (3 * x - 2)) / 2 := rfl
    have h0L : TINT_EXA_00005_cantorStageFun 0 (3 * x) =
        if 3 * x < 0 then 0 else if 1 < 3 * x then 1 else 3 * x := rfl
    have h0R : TINT_EXA_00005_cantorStageFun 0 (3 * x - 2) =
        if 3 * x - 2 < 0 then 0 else if 1 < 3 * x - 2 then 1 else 3 * x - 2 := rfl
    rw [h1, h0, h0L, h0R]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  | m + 1, x => by
    have ih := TINT_EXA_00005_cantorStageFun_step_bound m
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [hpow]
    unfold TINT_EXA_00005_cantorStageFun
    by_cases h1 : x < 1 / 3
    · rw [if_pos h1, if_pos h1]
      have heq : TINT_EXA_00005_cantorStageFun (m + 1) (3 * x) / 2 -
          TINT_EXA_00005_cantorStageFun m (3 * x) / 2 =
          (TINT_EXA_00005_cantorStageFun (m + 1) (3 * x) -
            TINT_EXA_00005_cantorStageFun m (3 * x)) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |TINT_EXA_00005_cantorStageFun (m + 1) (3 * x) -
              TINT_EXA_00005_cantorStageFun m (3 * x)| / 2
          ≤ (1 / (6 * (2 : ℝ) ^ m)) / 2 := div_le_div_of_nonneg_right (ih (3 * x)) (by norm_num)
        _ = 1 / (6 * (2 * (2 : ℝ) ^ m)) := by ring
    · by_cases h2 : x ≤ 2 / 3
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, sub_self, abs_zero]
        positivity
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        have heq : (1 + TINT_EXA_00005_cantorStageFun (m + 1) (3 * x - 2)) / 2 -
            (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2 =
            (TINT_EXA_00005_cantorStageFun (m + 1) (3 * x - 2) -
              TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc |TINT_EXA_00005_cantorStageFun (m + 1) (3 * x - 2) -
                TINT_EXA_00005_cantorStageFun m (3 * x - 2)| / 2
            ≤ (1 / (6 * (2 : ℝ) ^ m)) / 2 := div_le_div_of_nonneg_right (ih (3 * x - 2)) (by norm_num)
          _ = 1 / (6 * (2 * (2 : ℝ) ^ m)) := by ring

/-- Equivalencia exacta con la definición explícita lineal a trozos sobre `I_{m, j}`
de la etapa `C_m` del conjunto ternario de Cantor. -/
theorem TINT_EXA_00005_cantorStageFun_eq_piecewise :
    ∀ m j : ℕ, j < 2 ^ m →
      (∀ x ∈ Set.Icc (TINT_PRO_00015_cantorLeft m j)
          (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m),
        TINT_EXA_00005_cantorStageFun m x =
          (j : ℝ) / (2 : ℝ) ^ m + ((3 : ℝ) / 2) ^ m * (x - TINT_PRO_00015_cantorLeft m j)) ∧
      (j + 1 < 2 ^ m →
        ∀ x ∈ Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
          (TINT_PRO_00015_cantorLeft m (j + 1)),
          TINT_EXA_00005_cantorStageFun m x = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
  have hzero : ∀ n : ℕ, TINT_PRO_00015_cantorLeft n 0 = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [TINT_PRO_00015_cantorLeft, Nat.two_pow_pos n, ih]
  have hbounds : ∀ n j : ℕ, j < 2 ^ n →
      0 ≤ TINT_PRO_00015_cantorLeft n j ∧
      TINT_PRO_00015_cantorLeft n j + (1 / 3 : ℝ) ^ n ≤ 1 := fun n => by
    induction n with
    | zero => intro j _; simp [TINT_PRO_00015_cantorLeft]
    | succ n ih =>
      intro j hj
      have hpow : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
      by_cases hlt : j < 2 ^ n
      · obtain ⟨h1, h2⟩ := ih j hlt
        simp only [TINT_PRO_00015_cantorLeft, if_pos hlt]; rw [hpow]; constructor <;> linarith
      · have hj' : j - 2 ^ n < 2 ^ n := by rw [pow_succ] at hj; omega
        obtain ⟨h1, h2⟩ := ih (j - 2 ^ n) hj'
        simp only [TINT_PRO_00015_cantorLeft, if_neg hlt]; rw [hpow]; constructor <;> linarith
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    constructor
    · intro x hx
      simp only [TINT_PRO_00015_cantorLeft, pow_zero, zero_add] at hx ⊢
      unfold TINT_EXA_00005_cantorStageFun
      rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.2])]; ring
    · intro h; omega
  | succ m ih =>
    intro j hj
    have hpow3 : (1 / 3 : ℝ) ^ (m + 1) = (1 / 3 : ℝ) ^ m / 3 := by rw [pow_succ]; ring
    have hpow2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    have hpow32 : ((3 : ℝ) / 2) ^ (m + 1) = ((3 : ℝ) / 2) ^ m * (3 / 2) := by rw [pow_succ]
    constructor
    · intro x hx
      by_cases hlt : j < 2 ^ m
      · simp only [TINT_PRO_00015_cantorLeft, if_pos hlt] at hx ⊢
        have hb := hbounds m j hlt
        have hx_le : x ≤ 1 / 3 := by rw [hpow3] at hx; linarith [hx.2, hb.2]
        have h3x : 3 * x ∈ Set.Icc (TINT_PRO_00015_cantorLeft m j)
            (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m) := by
          rw [hpow3] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hval := (ih j hlt).1 (3 * x) h3x
        have hstep : TINT_EXA_00005_cantorStageFun (m + 1) x =
            TINT_EXA_00005_cantorStageFun m (3 * x) / 2 := by
          have hs : TINT_EXA_00005_cantorStageFun (m + 1) x =
              if x < 1 / 3 then TINT_EXA_00005_cantorStageFun m (3 * x) / 2
              else if x ≤ 2 / 3 then 1 / 2
              else (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2 := rfl
          rw [hs]
          by_cases hx_lt : x < 1 / 3
          · rw [if_pos hx_lt]
          · have hxeq : x = 1 / 3 := le_antisymm hx_le (le_of_not_gt hx_lt)
            subst hxeq
            rw [if_neg (by norm_num), if_pos (by norm_num),
                show (3 : ℝ) * (1 / 3) = 1 by norm_num,
                cantorStageFun_eq_one_of_ge_one m 1 le_rfl]
        rw [hstep, hval, hpow2, hpow32]; ring
      · have hj' : j - 2 ^ m < 2 ^ m := by rw [pow_succ] at hj; omega
        simp only [TINT_PRO_00015_cantorLeft, if_neg hlt] at hx ⊢
        have hb := hbounds m (j - 2 ^ m) hj'
        have hx_ge : 2 / 3 ≤ x := by linarith [hx.1, hb.1]
        have h3x : 3 * x - 2 ∈ Set.Icc (TINT_PRO_00015_cantorLeft m (j - 2 ^ m))
            (TINT_PRO_00015_cantorLeft m (j - 2 ^ m) + (1 / 3 : ℝ) ^ m) := by
          rw [hpow3] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hval := (ih (j - 2 ^ m) hj').1 (3 * x - 2) h3x
        have hstep : TINT_EXA_00005_cantorStageFun (m + 1) x =
            (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2 := by
          have hs : TINT_EXA_00005_cantorStageFun (m + 1) x =
              if x < 1 / 3 then TINT_EXA_00005_cantorStageFun m (3 * x) / 2
              else if x ≤ 2 / 3 then 1 / 2
              else (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2 := rfl
          rw [hs]
          by_cases hx_gt : 2 / 3 < x
          · rw [if_neg (by linarith), if_neg (by linarith)]
          · have hxeq : x = 2 / 3 := le_antisymm (le_of_not_gt hx_gt) hx_ge
            subst hxeq
            rw [if_neg (by norm_num), if_pos (by norm_num),
                show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num,
                cantorStageFun_eq_zero_of_le_zero m 0 le_rfl]
            norm_num
        rw [hstep, hval, hpow2, hpow32]
        have hcast : ((j - 2 ^ m : ℕ) : ℝ) = (j : ℝ) - (2 : ℝ) ^ m := by
          rw [Nat.cast_sub (le_of_not_gt hlt)]; simp
        rw [hcast]
        have hpne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpne]; ring
    · intro hj1 x hx
      by_cases h1 : j + 1 < 2 ^ m
      · have hlt : j < 2 ^ m := by omega
        simp only [TINT_PRO_00015_cantorLeft, if_pos hlt, if_pos h1] at hx
        have hb := hbounds m (j + 1) h1
        have h3p : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
        have hx_lt : x < 1 / 3 := by linarith [hx.2, hb.2, h3p]
        unfold TINT_EXA_00005_cantorStageFun; rw [if_pos hx_lt]
        have h3x : 3 * x ∈ Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
            (TINT_PRO_00015_cantorLeft m (j + 1)) := by
          rw [hpow3] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(ih j hlt).2 h1 (3 * x) h3x, hpow2]; ring
      · by_cases h2 : j < 2 ^ m
        · have hj_eq : j + 1 = 2 ^ m := by omega
          have hnot : ¬ j + 1 < 2 ^ m := h1
          simp only [TINT_PRO_00015_cantorLeft, if_pos h2, hj_eq, lt_irrefl, ↓reduceIte, Nat.sub_self, hzero] at hx
          have hb := hbounds m j h2
          by_cases hx1 : x < 1 / 3
          · exfalso
            have hend : ∀ n : ℕ, TINT_PRO_00015_cantorLeft n (2 ^ n - 1) + (1 / 3 : ℝ) ^ n = 1 := by
              intro n; induction n with
              | zero => simp [TINT_PRO_00015_cantorLeft]
              | succ n ihn =>
                have hlt' : ¬ (2 ^ (n + 1) - 1 < 2 ^ n) := by rw [pow_succ]; omega
                have hsub : 2 ^ (n + 1) - 1 - 2 ^ n = 2 ^ n - 1 := by rw [pow_succ]; omega
                simp only [TINT_PRO_00015_cantorLeft, if_neg hlt', hsub]
                rw [show (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 by rw [pow_succ]; ring]
                linarith
            have he := hend m
            rw [show j = 2 ^ m - 1 by omega] at hx
            rw [hpow3] at hx; linarith [hx.1, he]
          · have hx2 : x ≤ 2 / 3 := by linarith [hx.2]
            have hs : TINT_EXA_00005_cantorStageFun (m + 1) x =
                if x < 1 / 3 then TINT_EXA_00005_cantorStageFun m (3 * x) / 2
                else if x ≤ 2 / 3 then 1 / 2
                else (1 + TINT_EXA_00005_cantorStageFun m (3 * x - 2)) / 2 := rfl
            rw [hs, if_neg hx1, if_pos hx2, hj_eq, hpow2]
            have hpne : (2 : ℝ) ^ m ≠ 0 := by positivity
            push_cast; field_simp [hpne]
        · have hnot1 : ¬ j + 1 < 2 ^ m := h1
          have hsub : j + 1 - 2 ^ m = (j - 2 ^ m) + 1 := by omega
          have hj' : j - 2 ^ m < 2 ^ m := by rw [pow_succ] at hj; omega
          have hlt' : (j - 2 ^ m) + 1 < 2 ^ m := by rw [pow_succ] at hj1; omega
          simp only [TINT_PRO_00015_cantorLeft, if_neg h2, if_neg hnot1, hsub] at hx
          have hb := hbounds m (j - 2 ^ m) hj'
          have h3p : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
          have hx_gt : 2 / 3 < x := by rw [hpow3] at hx; linarith [hx.1, hb.1, h3p]
          unfold TINT_EXA_00005_cantorStageFun
          rw [if_neg (by linarith), if_neg (by linarith)]
          have h3x : 3 * x - 2 ∈ Set.Ioo
              (TINT_PRO_00015_cantorLeft m (j - 2 ^ m) + (1 / 3 : ℝ) ^ m)
              (TINT_PRO_00015_cantorLeft m ((j - 2 ^ m) + 1)) := by
            rw [hpow3] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [(ih (j - 2 ^ m) hj').2 hlt' (3 * x - 2) h3x, hpow2]
          have hcast : (((j - 2 ^ m) + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) - (2 : ℝ) ^ m := by
            have he : (j - 2 ^ m) + 1 = (j + 1) - 2 ^ m := by omega
            rw [he, Nat.cast_sub (by omega)]; simp
          rw [hcast]
          have hpne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hpne]; ring

/-- `TINT-EXA-00005` (Parte 2): Cota uniforme de Cauchy
`|c_k(x) - c_m(x)| ≤ 1 / (3 · 2^m)` para todo `k ≥ m` y `x ∈ ℝ`. -/
theorem TINT_EXA_00005_cantorStageFun_unif_cauchy :
    (∀ m : ℕ, ∀ x : ℝ,
      |TINT_EXA_00005_cantorStageFun (m + 1) x - TINT_EXA_00005_cantorStageFun m x| ≤
        1 / (2 : ℝ) ^ (m + 1)) ∧
    (∀ m k : ℕ, m ≤ k → ∀ x : ℝ,
      |TINT_EXA_00005_cantorStageFun k x - TINT_EXA_00005_cantorStageFun m x| ≤
        1 / (3 * (2 : ℝ) ^ m)) := by
  have h1 : ∀ m : ℕ, ∀ x : ℝ,
      |TINT_EXA_00005_cantorStageFun (m + 1) x - TINT_EXA_00005_cantorStageFun m x| ≤
        1 / (2 : ℝ) ^ (m + 1) := fun m x => by
    refine le_trans (TINT_EXA_00005_cantorStageFun_step_bound m x) ?_
    have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [pow_succ]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨h1, fun m k hmk x => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simp
  | succ d ih =>
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / (6 * (2 : ℝ) ^ (m + i))) =
        (1 - (1 / 2 : ℝ) ^ n) / (3 * (2 : ℝ) ^ m) := fun n => by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, pow_add, pow_succ (1 / 2 : ℝ) n, one_div_pow]
        have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hq : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hp, hq]; ring
    have htel : ∀ n : ℕ,
        |TINT_EXA_00005_cantorStageFun (m + n) x - TINT_EXA_00005_cantorStageFun m x| ≤
          ∑ i ∈ Finset.range n, (1 / (6 * (2 : ℝ) ^ (m + i))) := fun n => by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        calc |TINT_EXA_00005_cantorStageFun (m + (n + 1)) x - TINT_EXA_00005_cantorStageFun m x|
            ≤ |TINT_EXA_00005_cantorStageFun (m + n + 1) x - TINT_EXA_00005_cantorStageFun (m + n) x| +
              |TINT_EXA_00005_cantorStageFun (m + n) x - TINT_EXA_00005_cantorStageFun m x| := by
                rw [show m + (n + 1) = m + n + 1 by omega]
                exact abs_sub_le _ _ _
          _ ≤ 1 / (6 * (2 : ℝ) ^ (m + n)) + ∑ i ∈ Finset.range n, (1 / (6 * (2 : ℝ) ^ (m + i))) :=
                add_le_add (TINT_EXA_00005_cantorStageFun_step_bound (m + n) x) ihn
          _ = _ := add_comm _ _
    have hle := htel (d + 1)
    rw [hsum (d + 1)] at hle
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1) := by positivity
    calc |TINT_EXA_00005_cantorStageFun (m + (d + 1)) x - TINT_EXA_00005_cantorStageFun m x|
        ≤ (1 - (1 / 2 : ℝ) ^ (d + 1)) / (3 * (2 : ℝ) ^ m) := hle
      _ ≤ 1 / (3 * (2 : ℝ) ^ m) := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `TINT-EXA-00005` (Parte 3): La función de Cantor–Lebesgue `c(x) := lim_{m → ∞} c_m(x)`. -/
noncomputable def TINT_EXA_00005_cantorFun (x : ℝ) : ℝ :=
  limUnder atTop (fun m => TINT_EXA_00005_cantorStageFun m x)

private lemma cantorStageFun_tendsto (x : ℝ) :
    Tendsto (fun m => TINT_EXA_00005_cantorStageFun m x) atTop
      (nhds (TINT_EXA_00005_cantorFun x)) := by
  have hcau : CauchySeq (fun m => TINT_EXA_00005_cantorStageFun m x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (3 * ε))
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [Real.dist_eq]
    have hbd : ∀ a b : ℕ, a ≤ b → N ≤ a →
        |TINT_EXA_00005_cantorStageFun b x - TINT_EXA_00005_cantorStageFun a x| < ε :=
      fun a b hab haN => by
        refine lt_of_le_of_lt (TINT_EXA_00005_cantorStageFun_unif_cauchy.2 a b hab x) ?_
        have hpow : (a : ℝ) < (2 : ℝ) ^ a := by exact_mod_cast Nat.lt_two_pow_self (n := a)
        have ha_gt : 1 / (3 * ε) < (2 : ℝ) ^ a := lt_trans hN (lt_of_le_of_lt (by exact_mod_cast haN) hpow)
        have hmul : 1 < 3 * (2 : ℝ) ^ a * ε := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp ha_gt
          linarith
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ a)).mpr (by linarith)
    rcases le_total m k with hmk | hkm
    · exact hbd m k hmk hm
    · rw [abs_sub_comm]; exact hbd k m hkm hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have heq : TINT_EXA_00005_cantorFun x = L := hL.limUnder_eq
  rwa [heq]

private lemma cantorFun_unif_bound (m : ℕ) (x : ℝ) :
    |TINT_EXA_00005_cantorFun x - TINT_EXA_00005_cantorStageFun m x| ≤ 1 / (3 * (2 : ℝ) ^ m) := by
  have ht : Tendsto (fun k => |TINT_EXA_00005_cantorStageFun k x - TINT_EXA_00005_cantorStageFun m x|)
      atTop (nhds |TINT_EXA_00005_cantorFun x - TINT_EXA_00005_cantorStageFun m x|) :=
    ((cantorStageFun_tendsto x).sub tendsto_const_nhds).abs
  exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨m, fun k hk =>
    TINT_EXA_00005_cantorStageFun_unif_cauchy.2 m k hk x⟩)

/-! ## `TINT-PRO-00050` — Propiedades analíticas y topológicas de la escalera de Cantor -/

/-- `TINT-PRO-00050`: Continuidad, monotonía, pertenencia a `BV([0, 1])` con `V_0^1(c) = 1`,
`c(0) = 0`, `c(1) = 1`, constancia local y derivada nula en todo `[0, 1] \ C`,
sobreyectividad `c '' [0, 1] = [0, 1]` y `c '' C = [0, 1]`. -/
theorem TINT_PRO_00050_cantorFun_properties :
    Continuous TINT_EXA_00005_cantorFun ∧
    Monotone TINT_EXA_00005_cantorFun ∧
    TINT_EXA_00005_cantorFun 0 = 0 ∧
    TINT_EXA_00005_cantorFun 1 = 1 ∧
    TINT_DEF_00011_IsBV zero_lt_one TINT_EXA_00005_cantorFun ∧
    TINT_DEF_00011_totalVar 0 1 TINT_EXA_00005_cantorFun = 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet,
      ∃ u v : ℝ, x ∈ Set.Ioo u v ∧ Set.Ioo u v ⊆ Set.Ioo 0 1 \ TINT_EXA_00003_cantorSet ∧
        (∀ t ∈ Set.Ioo u v, TINT_EXA_00005_cantorFun t = TINT_EXA_00005_cantorFun x) ∧
        HasDerivAt TINT_EXA_00005_cantorFun 0 x) ∧
    TINT_EXA_00005_cantorFun '' Set.Icc 0 1 = Set.Icc 0 1 ∧
    TINT_EXA_00005_cantorFun '' TINT_EXA_00003_cantorSet = Set.Icc 0 1 := by
  have hcont : Continuous TINT_EXA_00005_cantorFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hbd : 1 / (3 * (2 : ℝ) ^ m) < ε / 3 := by
      have hp : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      have h1 : 1 / ε < (2 : ℝ) ^ m := lt_trans hm hp
      have h2 : 1 < (2 : ℝ) ^ m * ε := (div_lt_iff₀ hε).mp h1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.mp (cantorStageFun_continuous m) x (ε / 3) (by linarith)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hdy : |TINT_EXA_00005_cantorStageFun m y - TINT_EXA_00005_cantorStageFun m x| < ε / 3 := by
      simpa [Real.dist_eq] using hδc y hy
    have h1 := cantorFun_unif_bound m y
    have h2 := cantorFun_unif_bound m x
    have htri := abs_sub_le (TINT_EXA_00005_cantorFun y) (TINT_EXA_00005_cantorStageFun m y)
      (TINT_EXA_00005_cantorFun x)
    have htri2 := abs_sub_le (TINT_EXA_00005_cantorStageFun m y) (TINT_EXA_00005_cantorStageFun m x)
      (TINT_EXA_00005_cantorFun x)
    rw [abs_sub_comm (TINT_EXA_00005_cantorStageFun m x)] at htri2
    linarith
  have hmono : Monotone TINT_EXA_00005_cantorFun := fun x y hxy =>
    le_of_tendsto_of_tendsto (cantorStageFun_tendsto x) (cantorStageFun_tendsto y)
      (Filter.Eventually.of_forall fun m => cantorStageFun_mono m hxy)
  have h0 : TINT_EXA_00005_cantorFun 0 = 0 := by
    have ht := cantorStageFun_tendsto 0
    have heq : (fun m => TINT_EXA_00005_cantorStageFun m 0) = fun _ => 0 :=
      funext fun m => cantorStageFun_eq_zero_of_le_zero m 0 le_rfl
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have h1 : TINT_EXA_00005_cantorFun 1 = 1 := by
    have ht := cantorStageFun_tendsto 1
    have heq : (fun m => TINT_EXA_00005_cantorStageFun m 1) = fun _ => 1 :=
      funext fun m => cantorStageFun_eq_one_of_ge_one m 1 le_rfl
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hbv_pair := TINT_PRO_00018_monotone_bv zero_lt_one (hmono.monotoneOn _)
  have hbv : TINT_DEF_00011_IsBV zero_lt_one TINT_EXA_00005_cantorFun := hbv_pair.1
  have htv : TINT_DEF_00011_totalVar 0 1 TINT_EXA_00005_cantorFun = 1 := by
    rw [hbv_pair.2, h1, h0, sub_zero, abs_one]
  have hzeroL : ∀ n : ℕ, TINT_PRO_00015_cantorLeft n 0 = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [TINT_PRO_00015_cantorLeft, ih]
  have hboundsL : ∀ n i : ℕ, i < 2 ^ n →
      0 ≤ TINT_PRO_00015_cantorLeft n i ∧
      TINT_PRO_00015_cantorLeft n i + (1 / 3 : ℝ) ^ n ≤ 1 := fun n => by
    induction n with
    | zero => intro i _; simp [TINT_PRO_00015_cantorLeft]
    | succ n ihn =>
      intro i hi
      have hp : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
      by_cases hlt : i < 2 ^ n
      · obtain ⟨a, b⟩ := ihn i hlt; simp only [TINT_PRO_00015_cantorLeft, if_pos hlt]
        rw [hp]; constructor <;> linarith
      · obtain ⟨a, b⟩ := ihn (i - 2 ^ n) (by rw [pow_succ] at hi; omega)
        simp only [TINT_PRO_00015_cantorLeft, if_neg hlt]; rw [hp]; constructor <;> linarith
  have hgapL : ∀ n r : ℕ, r + 1 < 2 ^ n →
      TINT_PRO_00015_cantorLeft n r + (1 / 3 : ℝ) ^ n <
        TINT_PRO_00015_cantorLeft n (r + 1) := fun n => by
    induction n with
    | zero => intro r hr; omega
    | succ n ihn =>
      intro r hr
      have hp : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
      by_cases h1' : r + 1 < 2 ^ n
      · simp only [TINT_PRO_00015_cantorLeft, if_pos (by omega : r < 2 ^ n), if_pos h1']
        rw [hp]; linarith [ihn r h1']
      · by_cases h2' : r < 2 ^ n
        · simp only [TINT_PRO_00015_cantorLeft, if_pos h2',
            show r + 1 = 2 ^ n by omega, lt_irrefl, ↓reduceIte, Nat.sub_self, hzeroL]
          have h3p : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
          rw [hp]; linarith [(hboundsL n r h2').2, h3p]
        · simp only [TINT_PRO_00015_cantorLeft, if_neg h2', if_neg h1',
            show r + 1 - 2 ^ n = (r - 2 ^ n) + 1 by omega]
          rw [hp]; linarith [ihn (r - 2 ^ n) (by rw [pow_succ] at hr; omega)]
  have hordL : ∀ m i₁ i₂ : ℕ, i₁ < i₂ → i₂ < 2 ^ m →
      TINT_PRO_00015_cantorLeft m i₁ + (1 / 3 : ℝ) ^ m < TINT_PRO_00015_cantorLeft m i₂ := by
    intro m i₁ i₂ h12 h2m
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h12)
    have haux : ∀ s : ℕ, i₁ + s + 1 < 2 ^ m →
        TINT_PRO_00015_cantorLeft m i₁ + (1 / 3 : ℝ) ^ m <
          TINT_PRO_00015_cantorLeft m (i₁ + s + 1) := fun s => by
      induction s with
      | zero => intro hs; exact hgapL m i₁ hs
      | succ s ihs =>
        intro hs
        have h3p : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
        have hg := hgapL m (i₁ + s + 1) hs
        rw [show i₁ + (s + 1) + 1 = (i₁ + s + 1) + 1 by omega]
        linarith [ihs (by omega)]
    simpa [show i₁ + d + 1 = i₂ by omega] using haux d (by omega)
  have hgap_const : ∀ m j : ℕ, j + 1 < 2 ^ m →
      ∀ t ∈ Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
        (TINT_PRO_00015_cantorLeft m (j + 1)),
        ∀ k : ℕ, m ≤ k →
          TINT_EXA_00005_cantorStageFun k t = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    intro m j hj t ht k hmk
    have hnotC : ∀ t' : ℝ, t' ∉ TINT_EXA_00003_cantorStage m →
        ∀ r : ℕ, m ≤ r →
          TINT_EXA_00005_cantorStageFun (r + 1) t' = TINT_EXA_00005_cantorStageFun r t' := by
      have hfix : ∀ n : ℕ, ∀ y : ℝ, y ∉ TINT_EXA_00003_cantorStage n →
          TINT_EXA_00005_cantorStageFun (n + 1) y = TINT_EXA_00005_cantorStageFun n y := by
        intro n; induction n with
        | zero =>
          intro y hy
          simp only [TINT_EXA_00003_cantorStage, Set.mem_Icc, not_and_or, not_le] at hy
          have hs0 : TINT_EXA_00005_cantorStageFun 0 y = if y < 0 then 0 else if 1 < y then 1 else y := rfl
          have hs1 : TINT_EXA_00005_cantorStageFun 1 y =
              if y < 1 / 3 then TINT_EXA_00005_cantorStageFun 0 (3 * y) / 2
              else if y ≤ 2 / 3 then 1 / 2
              else (1 + TINT_EXA_00005_cantorStageFun 0 (3 * y - 2)) / 2 := rfl
          rcases hy with hlt | hgt
          · rw [hs1, if_pos (by linarith), hs0, if_pos hlt,
                cantorStageFun_eq_zero_of_le_zero 0 (3 * y) (by linarith)]; norm_num
          · rw [hs1, if_neg (by linarith), if_neg (by linarith), hs0, if_neg (by linarith), if_pos hgt,
                cantorStageFun_eq_one_of_ge_one 0 (3 * y - 2) (by linarith)]; norm_num
        | succ n ihn =>
          intro y hy
          unfold TINT_EXA_00005_cantorStageFun
          by_cases hlt : y < 1 / 3
          · rw [if_pos hlt, if_pos hlt]; congr 1
            exact ihn (3 * y) fun hmem => hy (Or.inl ⟨3 * y, hmem, by ring⟩)
          · by_cases hle : y ≤ 2 / 3
            · rw [if_neg hlt, if_pos hle, if_neg hlt, if_pos hle]
            · rw [if_neg hlt, if_neg hle, if_neg hlt, if_neg hle]; congr 2
              exact ihn (3 * y - 2) fun hmem => hy (Or.inr ⟨3 * y - 2, hmem, by ring⟩)
      intro t' ht' r hmr
      refine hfix r t' fun hmem => ht' ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmr
      clear hmr
      have hdesc : ∀ s : ℕ, t' ∈ TINT_EXA_00003_cantorStage (m + s) → t' ∈ TINT_EXA_00003_cantorStage m := by
        intro s; induction s with
        | zero => exact id
        | succ s ihs =>
          intro hs; rw [show m + (s + 1) = (m + s) + 1 by omega] at hs
          exact ihs (TINT_PRO_00015_cantor_structure.2.2.1 (m + s) hs)
      exact hdesc d hmem
    have hgap_notC : t ∉ TINT_EXA_00003_cantorStage m := by
      rw [TINT_PRO_00015_cantor_structure.1 m]
      rintro ⟨_, ⟨i, rfl⟩, hi⟩
      dsimp only at hi
      by_cases hij : i.val ≤ j
      · rcases lt_or_eq_of_le hij with hlt | heq
        · have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
          linarith [hi.2, ht.1, hordL m i.val j hlt (by omega), hp]
        · rw [heq] at hi; linarith [hi.2, ht.1]
      · rcases lt_or_eq_of_le (show j + 1 ≤ i.val by omega) with hlt | heq
        · have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
          linarith [hi.1, ht.2, hordL m (j + 1) i.val hlt i.isLt]
        · rw [← heq] at hi; linarith [hi.1, ht.2]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk
    induction d with
    | zero => exact (TINT_EXA_00005_cantorStageFun_eq_piecewise m j (by omega)).2 hj t ht
    | succ d ihd =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, hnotC t hgap_notC (m + d) (by omega)]
      exact ihd
  -- Helper: todo `x ∈ [0, 1] \ C` yace en algún hueco abierto `G_{m, j}` con `G_{m, j} ⊆ (0, 1) \ C`
  have hmem_gap : ∀ x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet,
      ∃ m j : ℕ, j + 1 < 2 ^ m ∧
        x ∈ Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
          (TINT_PRO_00015_cantorLeft m (j + 1)) ∧
        Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
          (TINT_PRO_00015_cantorLeft m (j + 1)) ⊆ Set.Ioo 0 1 \ TINT_EXA_00003_cantorSet := by
    intro x ⟨hxI, hxC⟩
    have hnot : ∃ m : ℕ, x ∉ TINT_EXA_00003_cantorStage m := by
      by_contra hall; push Not at hall
      exact hxC (Set.mem_iInter.mpr hall)
    obtain ⟨m, hm⟩ := hnot
    -- Encontrar `j` tal que `a_{m, j} + 3^{-m} < x < a_{m, j+1}`
    have hfind : ∀ n : ℕ, ∀ y ∈ Set.Icc (0 : ℝ) 1, y ∉ TINT_EXA_00003_cantorStage n →
        ∃ j : ℕ, j + 1 < 2 ^ n ∧
          y ∈ Set.Ioo (TINT_PRO_00015_cantorLeft n j + (1 / 3 : ℝ) ^ n)
            (TINT_PRO_00015_cantorLeft n (j + 1)) := fun n => by
      induction n with
      | zero => intro y hy hnot0; exact (hnot0 hy).elim
      | succ n ihn =>
        intro y hy hnotn
        have hpow3 : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
        by_cases h1 : y < 1 / 3
        · obtain ⟨j, hj1, hyj⟩ := ihn (3 * y) ⟨by linarith [hy.1], by linarith⟩
            (fun hm' => hnotn (Or.inl ⟨3 * y, hm', by ring⟩))
          refine ⟨j, by rw [pow_succ]; omega, ?_⟩
          simp only [TINT_PRO_00015_cantorLeft, if_pos (by omega : j < 2 ^ n), if_pos hj1]
          rw [hpow3]; exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
        · by_cases h2 : y ≤ 2 / 3
          · have hy1 : 1 / 3 < y := by
              rcases eq_or_lt_of_le (le_of_not_gt h1) with rfl | hlt
              · exfalso; apply hnotn; left
                refine ⟨1, ?_, by norm_num⟩
                clear * -; induction n with
                | zero => exact ⟨by norm_num, le_rfl⟩
                | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩
              · exact hlt
            have hy2 : y < 2 / 3 := by
              rcases eq_or_lt_of_le h2 with rfl | hlt
              · exfalso; apply hnotn; right
                refine ⟨0, ?_, by norm_num⟩
                clear * -; induction n with
                | zero => exact ⟨le_rfl, by norm_num⟩
                | succ n ih => exact Or.inl ⟨0, ih, by norm_num⟩
              · exact hlt
            have hzero : TINT_PRO_00015_cantorLeft n 0 = 0 := by
              clear * -; induction n with
              | zero => rfl
              | succ n ih => simp [TINT_PRO_00015_cantorLeft, Nat.two_pow_pos n, ih]
            have hend : ∀ k : ℕ, TINT_PRO_00015_cantorLeft k (2 ^ k - 1) + (1 / 3 : ℝ) ^ k = 1 := by
              intro k; induction k with
              | zero => simp [TINT_PRO_00015_cantorLeft]
              | succ k ihk =>
                have hlt' : ¬ (2 ^ (k + 1) - 1 < 2 ^ k) := by rw [pow_succ]; omega
                have hsub : 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 := by rw [pow_succ]; omega
                simp only [TINT_PRO_00015_cantorLeft, if_neg hlt', hsub]
                rw [show (1 / 3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k / 3 by rw [pow_succ]; ring]
                linarith
            refine ⟨2 ^ n - 1, by rw [pow_succ]; have := Nat.two_pow_pos n; omega, ?_⟩
            have hlt1 : 2 ^ n - 1 < 2 ^ n := by have := Nat.two_pow_pos n; omega
            have hnot2 : ¬ ((2 ^ n - 1) + 1 < 2 ^ n) := by have := Nat.two_pow_pos n; omega
            simp only [TINT_PRO_00015_cantorLeft, if_pos hlt1, if_neg hnot2,
              show (2 ^ n - 1) + 1 - 2 ^ n = 0 by have := Nat.two_pow_pos n; omega, hzero]
            rw [hpow3]
            exact ⟨by linarith [hend n, hy1], by linarith [hy2]⟩
          · obtain ⟨j, hj1, hyj⟩ := ihn (3 * y - 2) ⟨by linarith, by linarith [hy.2]⟩
              (fun hm' => hnotn (Or.inr ⟨3 * y - 2, hm', by ring⟩))
            refine ⟨j + 2 ^ n, by rw [pow_succ]; omega, ?_⟩
            have hn1 : ¬ j + 2 ^ n < 2 ^ n := by omega
            have hn2 : ¬ j + 2 ^ n + 1 < 2 ^ n := by omega
            simp only [TINT_PRO_00015_cantorLeft, if_neg hn1, if_neg hn2,
              show j + 2 ^ n - 2 ^ n = j by omega,
              show j + 2 ^ n + 1 - 2 ^ n = j + 1 by omega]
            rw [hpow3]; exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
    obtain ⟨j, hj1, hxj⟩ := hfind m x hxI hm
    have hb : ∀ n i : ℕ, i < 2 ^ n →
        0 ≤ TINT_PRO_00015_cantorLeft n i ∧
        TINT_PRO_00015_cantorLeft n i + (1 / 3 : ℝ) ^ n ≤ 1 := fun n => by
      induction n with
      | zero => intro i _; simp [TINT_PRO_00015_cantorLeft]
      | succ n ihn =>
        intro i hi
        have hp : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
        by_cases hlt : i < 2 ^ n
        · obtain ⟨a, b⟩ := ihn i hlt; simp only [TINT_PRO_00015_cantorLeft, if_pos hlt]
          rw [hp]; constructor <;> linarith
        · obtain ⟨a, b⟩ := ihn (i - 2 ^ n) (by rw [pow_succ] at hi; omega)
          simp only [TINT_PRO_00015_cantorLeft, if_neg hlt]; rw [hp]; constructor <;> linarith
    refine ⟨m, j, hj1, hxj, fun t ht => ⟨?_, fun htC => ?_⟩⟩
    · have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
      exact ⟨by linarith [ht.1, (hb m j (by omega)).1, hp],
             by linarith [ht.2, (hb m (j + 1) hj1).2, hp]⟩
    · have ht_stage : t ∈ TINT_EXA_00003_cantorStage m := Set.mem_iInter.mp htC m
      rw [TINT_PRO_00015_cantor_structure.1 m] at ht_stage
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := ht_stage
      dsimp only at hi
      by_cases hij : i.val ≤ j
      · rcases lt_or_eq_of_le hij with hlt | heq
        · have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
          linarith [hi.2, ht.1, hordL m i.val j hlt (by omega), hp]
        · rw [heq] at hi; linarith [hi.2, ht.1]
      · rcases lt_or_eq_of_le (show j + 1 ≤ i.val by omega) with hlt | heq
        · have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ m := by positivity
          linarith [hi.1, ht.2, hordL m (j + 1) i.val hlt i.isLt]
        · rw [← heq] at hi; linarith [hi.1, ht.2]
  have hloc : ∀ x ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet,
      ∃ u v : ℝ, x ∈ Set.Ioo u v ∧ Set.Ioo u v ⊆ Set.Ioo 0 1 \ TINT_EXA_00003_cantorSet ∧
        (∀ t ∈ Set.Ioo u v, TINT_EXA_00005_cantorFun t = TINT_EXA_00005_cantorFun x) ∧
        HasDerivAt TINT_EXA_00005_cantorFun 0 x := by
    intro x hx
    obtain ⟨m, j, hj1, hxj, hsub⟩ := hmem_gap x hx
    have hval : ∀ t ∈ Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
        (TINT_PRO_00015_cantorLeft m (j + 1)),
        TINT_EXA_00005_cantorFun t = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := fun t ht => by
      have htend := cantorStageFun_tendsto t
      have hev : (fun k => TINT_EXA_00005_cantorStageFun k t) =ᶠ[atTop]
          fun _ => ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
        Filter.eventually_atTop.mpr ⟨m, fun k hk => hgap_const m j hj1 t ht k hk⟩
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
    have hconst : ∀ t ∈ Set.Ioo (TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m)
        (TINT_PRO_00015_cantorLeft m (j + 1)),
        TINT_EXA_00005_cantorFun t = TINT_EXA_00005_cantorFun x := fun t ht => by
      rw [hval t ht, hval x hxj]
    have hderiv : HasDerivAt TINT_EXA_00005_cantorFun 0 x :=
      (hasDerivAt_const x (TINT_EXA_00005_cantorFun x)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxj) hconst)
    exact ⟨_, _, hxj, hsub, hconst, hderiv⟩
  have hsurj : TINT_EXA_00005_cantorFun '' Set.Icc 0 1 = Set.Icc 0 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨by rw [← h0]; exact hmono hx.1, by rw [← h1]; exact hmono hx.2⟩
    · intro y hy
      have hivt := intermediate_value_Icc zero_le_one hcont.continuousOn
      rw [h0, h1] at hivt
      exact hivt hy
  have hsurjC : TINT_EXA_00005_cantorFun '' TINT_EXA_00003_cantorSet = Set.Icc 0 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hxI := TINT_PRO_00015_cantor_structure.2.2.2.2.1 hx
      exact ⟨by rw [← h0]; exact hmono hxI.1, by rw [← h1]; exact hmono hxI.2⟩
    · intro y hy
      obtain ⟨t, htI, rfl⟩ := hsurj ▸ hy
      by_cases htC : t ∈ TINT_EXA_00003_cantorSet
      · exact ⟨t, htC, rfl⟩
      · obtain ⟨m, j, hj1, htj, _⟩ := hmem_gap t ⟨htI, htC⟩
        let bpt := TINT_PRO_00015_cantorLeft m j + (1 / 3 : ℝ) ^ m
        -- El extremo izquierdo `bpt` del hueco pertenece a `C`
        have hbpt_in_C : bpt ∈ TINT_EXA_00003_cantorSet := by
          have hend_in : ∀ n i : ℕ, i < 2 ^ n →
              TINT_PRO_00015_cantorLeft n i + (1 / 3 : ℝ) ^ n ∈ TINT_EXA_00003_cantorSet := by
            intro n; induction n with
            | zero =>
              intro i _; simp only [TINT_PRO_00015_cantorLeft, pow_zero, zero_add]
              exact Set.mem_iInter.mpr fun k => by
                clear * -; induction k with
                | zero => exact ⟨by norm_num, le_rfl⟩
                | succ k ih => exact Or.inr ⟨1, ih, by norm_num⟩
            | succ n ihn =>
              intro i hi
              have hdiv3 : ∀ z ∈ TINT_EXA_00003_cantorSet, z / 3 ∈ TINT_EXA_00003_cantorSet := by
                intro z hz; exact Set.mem_iInter.mpr fun k => by
                  cases k with
                  | zero =>
                    have hzI := TINT_PRO_00015_cantor_structure.2.2.2.2.1 hz
                    exact ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
                  | succ k => exact Or.inl ⟨z, Set.mem_iInter.mp hz k, rfl⟩
              have hr3 : ∀ z ∈ TINT_EXA_00003_cantorSet, (2 + z) / 3 ∈ TINT_EXA_00003_cantorSet := by
                intro z hz; exact Set.mem_iInter.mpr fun k => by
                  cases k with
                  | zero =>
                    have hzI := TINT_PRO_00015_cantor_structure.2.2.2.2.1 hz
                    exact ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
                  | succ k => exact Or.inr ⟨z, Set.mem_iInter.mp hz k, rfl⟩
              have hp : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
              by_cases hlt : i < 2 ^ n
              · simp only [TINT_PRO_00015_cantorLeft, if_pos hlt]; rw [hp]
                have heq : TINT_PRO_00015_cantorLeft n i / 3 + (1 / 3 : ℝ) ^ n / 3 =
                    (TINT_PRO_00015_cantorLeft n i + (1 / 3 : ℝ) ^ n) / 3 := by ring
                rw [heq]; exact hdiv3 _ (ihn i hlt)
              · simp only [TINT_PRO_00015_cantorLeft, if_neg hlt]; rw [hp]
                have heq : (2 + TINT_PRO_00015_cantorLeft n (i - 2 ^ n)) / 3 + (1 / 3 : ℝ) ^ n / 3 =
                    (2 + (TINT_PRO_00015_cantorLeft n (i - 2 ^ n) + (1 / 3 : ℝ) ^ n)) / 3 := by ring
                rw [heq]; exact hr3 _ (ihn (i - 2 ^ n) (by rw [pow_succ] at hi; omega))
          exact hend_in m j (by omega)
        have hval_bpt : TINT_EXA_00005_cantorFun bpt = TINT_EXA_00005_cantorFun t := by
          have hseq : ∀ k : ℕ, ∃ s : ℝ, s ∈ Set.Ioo bpt (TINT_PRO_00015_cantorLeft m (j + 1)) ∧
              |s - bpt| < 1 / ((k : ℝ) + 1) := fun k => by
            let d := min ((TINT_PRO_00015_cantorLeft m (j + 1) - bpt) / 2) (1 / (2 * ((k : ℝ) + 1)))
            have hd : 0 < d := lt_min (by linarith [htj.1, htj.2]) (by positivity)
            exact ⟨bpt + d, ⟨by linarith, by linarith [min_le_left ((TINT_PRO_00015_cantorLeft m (j + 1) - bpt) / 2) (1 / (2 * ((k : ℝ) + 1))), htj.1, htj.2]⟩,
              by rw [add_sub_cancel_left, abs_of_pos hd]
                 exact lt_of_le_of_lt (min_le_right _ _) (by field_simp; norm_num)⟩
          have hlim : Tendsto (fun k => (hseq k).choose) atTop (nhds bpt) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
            refine ⟨N, fun k hk => ?_⟩
            rw [Real.dist_eq]
            refine lt_trans (hseq k).choose_spec.2 ?_
            have hk' : 1 / ε < (k : ℝ) + 1 := lt_trans hN (by exact_mod_cast Nat.lt_succ_of_le hk)
            exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
              (by have := (div_lt_iff₀ hε).mp hk'; linarith)
          have hfc : Tendsto (fun k => TINT_EXA_00005_cantorFun ((hseq k).choose))
              atTop (nhds (TINT_EXA_00005_cantorFun bpt)) :=
            (hcont.tendsto bpt).comp hlim
          have heq : (fun k => TINT_EXA_00005_cantorFun ((hseq k).choose)) =
              fun _ => TINT_EXA_00005_cantorFun t := funext fun k => by
            have hs := (hseq k).choose_spec.1
            have hcs := tendsto_nhds_unique (cantorStageFun_tendsto (hseq k).choose)
              (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
                ⟨m, fun r hr => (hgap_const m j hj1 _ hs r hr).symm⟩))
            have hct := tendsto_nhds_unique (cantorStageFun_tendsto t)
              (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
                ⟨m, fun r hr => (hgap_const m j hj1 _ htj r hr).symm⟩))
            exact hcs.trans hct.symm
          rw [heq] at hfc
          exact tendsto_nhds_unique hfc tendsto_const_nhds
        exact ⟨bpt, hbpt_in_C, hval_bpt⟩
  exact ⟨hcont, hmono, h0, h1, hbv, htv, hloc, hsurj, hsurjC⟩

/-! ## `TINT-CEX-00028` — Fracaso del TFC y de la propiedad `(N)` de Lusin -/

/-- `TINT-CEX-00028`: La función de Cantor–Lebesgue `c` pertenece a `C([0, 1]) ∩ BV([0, 1])`,
satisface `c'(x) = 0` para `λ₁`-c.t.p. `x ∈ [0, 1]`, cumple `∫_{[0, 1]} c' dλ₁ = 0 < 1 = c(1) - c(0)`,
y envía el conjunto nulo `C` (`λ₁(C) = 0`) en `[0, 1]` (`λ₁(c '' C) = 1`). -/
theorem TINT_CEX_00028_cantorFun_breaks_ftc_and_lusinN :
    ContinuousOn TINT_EXA_00005_cantorFun (Set.Icc 0 1) ∧
    TINT_DEF_00011_IsBV zero_lt_one TINT_EXA_00005_cantorFun ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc (0 : ℝ) 1 → HasDerivAt TINT_EXA_00005_cantorFun 0 x) ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (fun x => ofReal |deriv TINT_EXA_00005_cantorFun x|) = 0 ∧
    (0 : ℝ) < TINT_EXA_00005_cantorFun 1 - TINT_EXA_00005_cantorFun 0 ∧
    TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00003_cantorSet = 0 ∧
    TINT_DEF_00022_lebesgueMeasure1D
      (TINT_EXA_00005_cantorFun '' TINT_EXA_00003_cantorSet) = 1 := by
  have hp := TINT_PRO_00050_cantorFun_properties
  have hC_meas : TINT_EXA_00003_cantorSet ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_COR_00006_cantor.2.1
  have hC_zero : TINT_DEF_00022_lebesgueMeasure1D TINT_EXA_00003_cantorSet = 0 :=
    TINT_COR_00006_cantor.2.2.2
  have hae : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc (0 : ℝ) 1 → HasDerivAt TINT_EXA_00005_cantorFun 0 x) :=
    ⟨TINT_EXA_00003_cantorSet, hC_meas, hC_zero, fun x hxNot hxI => by
      obtain ⟨_, _, _, _, _, hd⟩ := hp.2.2.2.2.2.2.1 x ⟨hxI, hxNot⟩
      exact hd⟩
  have hmeas_zero : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun _ => 0) :=
    fun a => by
      by_cases h : TINT_DEF_00015_ExtReal.finite a < (0 : TINT_DEF_00015_NNExtReal).toExtReal
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (0 : TINT_DEF_00015_NNExtReal).toExtReal } = Set.univ := by
          ext; simp [h]
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (0 : TINT_DEF_00015_NNExtReal).toExtReal } = ∅ := by
          ext; simp [h]
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.empty_mem
  have hmeas_ind : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
        ofReal |deriv TINT_EXA_00005_cantorFun x|) := by
    have hcomp := TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D hmeas_zero
    intro a
    -- Fuera de `C`, el integrando es exactamente `0`
    have hzero_off : ∀ x, x ∉ TINT_EXA_00003_cantorSet →
        TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
          ofReal |deriv TINT_EXA_00005_cantorFun x| = 0 := fun x hxC => by
      by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
      · obtain ⟨_, _, _, _, _, hd⟩ := hp.2.2.2.2.2.2.1 x ⟨hxI, hxC⟩
        rw [hd.deriv, abs_zero, ofReal_of_nonneg le_rfl]
        exact mul_zero _
      · simp [TINT_DEF_00024_nnIndicator, hxI]
    have hsub : { x : ℝ | TINT_DEF_00015_ExtReal.finite a <
        (TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
          ofReal |deriv TINT_EXA_00005_cantorFun x|).toExtReal } ⊆
        (if a < 0 then Set.univ else TINT_EXA_00003_cantorSet) := by
      intro x hx
      split_ifs with ha
      · trivial
      · by_contra hxC
        change TINT_DEF_00015_ExtReal.finite a <
          (TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
            ofReal |deriv TINT_EXA_00005_cantorFun x|).toExtReal at hx
        rw [hzero_off x hxC] at hx
        exact not_lt_of_ge (show (0 : ℝ) ≤ a from le_of_not_gt ha) hx
    by_cases ha : a < 0
    · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite a <
          (TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
            ofReal |deriv TINT_EXA_00005_cantorFun x|).toExtReal } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        have h0le : TINT_DEF_00015_ExtReal.finite 0 ≤
            (TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
              ofReal |deriv TINT_EXA_00005_cantorFun x|).toExtReal := by
          cases hval : TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
              ofReal |deriv TINT_EXA_00005_cantorFun x| with
          | finite r hr => exact hr
          | posInf => trivial
        exact lt_of_lt_of_le (show TINT_DEF_00015_ExtReal.finite a < .finite 0 from ha) h0le
      rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
    · have hsubC : { x : ℝ | TINT_DEF_00015_ExtReal.finite a <
          (TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
            ofReal |deriv TINT_EXA_00005_cantorFun x|).toExtReal } ⊆ TINT_EXA_00003_cantorSet := by
        simpa [ha] using hsub
      -- Completitud de λ₁: todo subconjunto de `C` (medida 0) es medible
      have hout : TINT_PRO_00027_lebesgueOuter 1
          (TINT_DEF_00022_embed1D '' { x : ℝ | TINT_DEF_00015_ExtReal.finite a <
            (TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
              ofReal |deriv TINT_EXA_00005_cantorFun x|).toExtReal }) = 0 :=
        le_antisymm
          (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hsubC)) (le_of_eq hC_zero))
          (TINT_DEF_00015_NNExtReal.zero_le _)
      intro A
      have hnull_meas : ∀ (E : Set ℝ),
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' E) = 0 →
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' A) =
            TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ E)) +
            TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A \ E)) := fun E hE0 => by
        refine le_antisymm ?_ ?_
        · have hsp : TINT_DEF_00022_embed1D '' A =
              (TINT_DEF_00022_embed1D '' (A ∩ E)) ∪ (TINT_DEF_00022_embed1D '' (A \ E)) := by
            rw [← Set.image_union, Set.inter_union_sdiff]
          rw [hsp]; exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
        · have h1 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (A ∩ E)) = 0 :=
            le_antisymm
              (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.inter_subset_right))
                (le_of_eq hE0))
              (TINT_DEF_00015_NNExtReal.zero_le _)
          rw [h1, zero_add]
          exact (TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.sdiff_subset)
      exact hnull_meas _ hout
  have hint_zero : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1)
      (fun x => ofReal |deriv TINT_EXA_00005_cantorFun x|) = 0 := by
    unfold TINT_DEF_00026_nnIntegralOn
    have hcomm : (fun x => ofReal |deriv TINT_EXA_00005_cantorFun x| *
        TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) =
        fun x => TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x *
          ofReal |deriv TINT_EXA_00005_cantorFun x| := funext fun x => mul_comm _ _
    rw [hcomm]
    refine ((TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D hmeas_ind).1).mpr ?_
    refine ⟨TINT_EXA_00003_cantorSet, hC_meas, hC_zero, fun x hxC => ?_⟩
    by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨_, _, _, _, _, hd⟩ := hp.2.2.2.2.2.2.1 x ⟨hxI, hxC⟩
      rw [hd.deriv, abs_zero, ofReal_of_nonneg le_rfl]
      exact mul_zero _
    · simp [TINT_DEF_00024_nnIndicator, hxI]
  have himg_meas : TINT_DEF_00022_lebesgueMeasure1D
      (TINT_EXA_00005_cantorFun '' TINT_EXA_00003_cantorSet) = 1 := by
    rw [hp.2.2.2.2.2.2.2.2]
    have heq : TINT_DEF_00022_embed1D '' Set.Icc (0 : ℝ) 1 =
        TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩ i; fin_cases i; exact hx
      · intro hz; exact ⟨z 0, hz 0, by funext i; fin_cases i; rfl⟩
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc 0 1) = 1
    rw [heq]
    have hv := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => (0 : ℝ)) (fun _ => 1)
      (fun _ => zero_le_one)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_zero] at hv
    rw [hv, ofReal_of_nonneg zero_le_one]; rfl
  exact ⟨hp.1.continuousOn, hp.2.2.2.2.1, hae, hint_zero,
         by rw [hp.2.2.2.1, hp.2.2.1]; norm_num, hC_zero, himg_meas⟩

end TratadoIntegracion.Chapter10.CantorStaircase
