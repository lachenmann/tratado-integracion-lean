import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Capítulo 1 (§1.2) — Sumas finitas de potencias y desigualdades arquimedianas

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cuatro
resultados de la Sección 1.2 del *Tratado de integración* (`TINT-C01 v1.0.0`):

- `TINT-PRO-00001` (`Proposición 1.2.1`): suma de los primeros naturales;
- `TINT-PRO-00002` (`Proposición 1.2.2`): suma de los primeros cuadrados;
- `TINT-COR-00001` (`Corolario 1.2.3`): desigualdades arquimedianas de cuadrados;
- `TINT-PRO-00003` (`Proposición 1.2.4`): suma de los primeros cubos.

Las pruebas reproducen por inducción explícita sobre `ℕ` las demostraciones
`TINT-PRF-00001` a `TINT-PRF-00004`, sin utilizar resultados de teoría de la
medida ni de integración de Mathlib.
-/

namespace TratadoIntegracion.Chapter1.PowerSums

open Finset

/-- `TINT-PRO-00001` (Proposición 1.2.1 — Suma de los primeros naturales).
Para todo `n : ℕ`, `∑ k ∈ Icc 1 n, (k : ℝ) = n * (n + 1) / 2`. -/
theorem TINT_PRO_00001_sum_naturals (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
    push_cast
    ring

/-- `TINT-PRO-00002` (Proposición 1.2.2 — Suma de los primeros cuadrados).
Para todo `n : ℕ`, `∑ k ∈ Icc 1 n, (k : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6`. -/
theorem TINT_PRO_00002_sum_squares (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
    push_cast
    ring

/-- Lema auxiliar: el término `k = 0` no altera la suma de cuadrados. -/
private lemma sum_Icc_zero_squares_eq (m : ℕ) :
    (∑ k ∈ Finset.Icc 0 m, ((k : ℝ) ^ 2)) = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (m + 1)),
        Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]

/-- `TINT-COR-00001` (Corolario 1.2.3 — Desigualdades arquimedianas de cuadrados).
Para todo `n ≥ 1`, `∑ k ∈ Icc 0 (n - 1), k² < n³ / 3 < ∑ k ∈ Icc 1 n, k²`. -/
theorem TINT_COR_00001_archimedean_squares_bounds (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 0 (n - 1), ((k : ℝ) ^ 2)) < (n : ℝ) ^ 3 / 3 ∧
    (n : ℝ) ^ 3 / 3 < (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)) := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_n := TINT_PRO_00002_sum_squares n
  have hright : (n : ℝ) ^ 3 / 3 < (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)) := by
    rw [hsum_n]
    have hdiff : (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 - (n : ℝ) ^ 3 / 3 =
        ((n : ℝ) ^ 2) / 2 + (n : ℝ) / 6 := by
      ring
    have hpos : 0 < ((n : ℝ) ^ 2) / 2 + (n : ℝ) / 6 := by
      nlinarith
    linarith
  have hleft : (∑ k ∈ Finset.Icc 0 (n - 1), ((k : ℝ) ^ 2)) < (n : ℝ) ^ 3 / 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, sum_Icc_zero_squares_eq m]
    have hsplit : (∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ) ^ 2)) =
        (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)) + ((m + 1 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_Icc_succ_top (f := fun k : ℕ => (k : ℝ) ^ 2) (Nat.succ_le_succ (Nat.zero_le m))
    have hsum_m1 := TINT_PRO_00002_sum_squares (m + 1)
    have heq : (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)) =
        ((m + 1 : ℕ) : ℝ) ^ 3 / 3 -
          ((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) / 6 := by
      linarith [hsplit, hsum_m1]
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) * (3 * ((m + 1 : ℕ) : ℝ) - 1) / 6 := by
      nlinarith
    linarith
  exact ⟨hleft, hright⟩

/-- `TINT-PRO-00003` (Proposición 1.2.4 — Suma de los primeros cubos).
Para todo `n : ℕ`, `∑ k ∈ Icc 1 n, k³ = (n (n + 1) / 2)² = (∑ k ∈ Icc 1 n, k)²`. -/
theorem TINT_PRO_00003_sum_cubes (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 3)) = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 ∧
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 3)) = (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) ^ 2 := by
  have hclosed :
      (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 3)) = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]
      push_cast
      ring
  refine ⟨hclosed, ?_⟩
  rw [hclosed, TINT_PRO_00001_sum_naturals n]

end TratadoIntegracion.Chapter1.PowerSums
