import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import TratadoIntegracion.Chapter1.Exhaustion

/-!
# Capítulo 1 (§1.6) — Potencias racionales positivas y cuadratura de Fermat

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cuatro
resultados de la Sección 1.6 del *Tratado de integración* (`TINT-C01 v1.0.0`):

- `TINT-DEF-00002` (`Definición 1.6.1`): potencia racional positiva `x^{p/q}`
  a partir de la única raíz `q`-ésima real no negativa;
- `TINT-PRO-00007` (`Proposición 1.6.2`): buena definición independiente del
  representante, multiplicatividad, ley `(x^k)^α = (x^α)^k` (incluyendo `k = 0`
  y `x = 0`), `x^{α + 1} = x^α · x` y monotonía estricta;
- `TINT-LEM-00002` (`Lema 1.6.3`): desigualdad algebraica bilateral y control
  de brecha `pq(1 - s)` para el cociente geométrico de Fermat;
- `TINT-THM-00003` (`Teorema 1.6.4`): cuadratura de Fermat
  `𝒜(x^α; 0, a) = a^{α+1} / (α + 1)` y sobre `[b, a]` usando únicamente
  aditividad finita.
-/

namespace TratadoIntegracion.Chapter1.Fermat

open Filter Topology Finset
open TratadoIntegracion.Chapter1.Exhaustion

/-! ## `TINT-DEF-00002` — Definición 1.6.1: Raíz `q`-ésima única y potencia racional positiva -/

/-- Existencia y unicidad de la raíz `q`-ésima no negativa en `ℝ` (`q ≥ 1`, `x ≥ 0`). -/
private lemma exists_unique_nthRoot {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    ∃! y : ℝ, 0 ≤ y ∧ y ^ q = x := by
  have hq0 : q ≠ 0 := by omega
  -- Existencia por el teorema del valor intermedio sobre [0, max x 1]
  let M : ℝ := max x 1
  have hM1 : 1 ≤ M := le_max_right x 1
  have hMx : x ≤ M := le_max_left x 1
  have hM0 : 0 ≤ M := by linarith
  have h0q : (0 : ℝ) ^ q = 0 := zero_pow hq0
  have hMq : M ≤ M ^ q := by
    calc
      M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ q := pow_le_pow_right₀ hM1 hq
  have hx_mem : x ∈ Set.Icc ((0 : ℝ) ^ q) (M ^ q) := ⟨by rw [h0q]; exact hx, le_trans hMx hMq⟩
  have hcont : ContinuousOn (fun y : ℝ => y ^ q) (Set.Icc 0 M) := continuousOn_pow q
  obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc hM0 hcont hx_mem
  refine ⟨y, ⟨hyIcc.1, hy_eq⟩, ?_⟩
  -- Unicidad por monotonía estricta de y ↦ y^q en [0, ∞)
  intro z ⟨hz0, hz_eq⟩
  rcases lt_trichotomy z y with hlt | heq | hgt
  · have := pow_lt_pow_left₀ hlt hz0 hq0
    linarith
  · exact heq
  · have := pow_lt_pow_left₀ hgt hyIcc.1 hq0
    linarith

/-- Raíz `q`-ésima real única no negativa `q√x` para `q ≥ 1` y `x ≥ 0`. -/
noncomputable def TINT_DEF_00002_nthRoot (q : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx : 0 ≤ x) : ℝ :=
  (exists_unique_nthRoot hq hx).choose

lemma TINT_DEF_00002_nthRoot_nonneg {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ TINT_DEF_00002_nthRoot q hq x hx :=
  (exists_unique_nthRoot hq hx).choose_spec.1.1

lemma TINT_DEF_00002_nthRoot_pow {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    (TINT_DEF_00002_nthRoot q hq x hx) ^ q = x :=
  (exists_unique_nthRoot hq hx).choose_spec.1.2

lemma TINT_DEF_00002_nthRoot_unique {q : ℕ} (hq : 1 ≤ q) {x y : ℝ} (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hyq : y ^ q = x) :
    y = TINT_DEF_00002_nthRoot q hq x hx :=
  (exists_unique_nthRoot hq hx).choose_spec.2 y ⟨hy0, hyq⟩

/-- `TINT-DEF-00002` (Definición 1.6.1) — Potencia racional asociada a un par `(p, q)` (`p, q ≥ 1`). -/
noncomputable def TINT_DEF_00002_ratPowPair
    (x : ℝ) (hx : 0 ≤ x) (p q : ℕ) (_hp : 1 ≤ p) (hq : 1 ≤ q) : ℝ :=
  (TINT_DEF_00002_nthRoot q hq x hx) ^ p

/-- `TINT-DEF-00002` (Definición 1.6.1) — Potencia racional positiva `x^α` para `α ∈ ℚ_{>0}`. -/
noncomputable def TINT_DEF_00002_ratPow
    (x : ℝ) (hx : 0 ≤ x) (α : ℚ) (hα : 0 < α) : ℝ :=
  TINT_DEF_00002_ratPowPair x hx α.num.toNat α.den
    (by
      have hnum : 0 < α.num := Rat.num_pos.mpr hα
      omega)
    (Nat.succ_le_of_lt α.pos)

/-! ## `TINT-PRO-00007` — Proposición 1.6.2: Buena definición, álgebra y monotonía estricta -/

/-- `TINT-PRO-00007` Parte (1) — Independencia del representante `(p, q)` y coincidencia con `ratPow`. -/
theorem TINT_PRO_00007_well_defined
    {x : ℝ} (hx : 0 ≤ x) {p q p' q' : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hp' : 1 ≤ p') (hq' : 1 ≤ q')
    (heq : p * q' = p' * q) :
    TINT_DEF_00002_ratPowPair x hx p q hp hq =
      TINT_DEF_00002_ratPowPair x hx p' q' hp' hq' := by
  let u := TINT_DEF_00002_ratPowPair x hx p q hp hq
  let v := TINT_DEF_00002_ratPowPair x hx p' q' hp' hq'
  have hu0 : 0 ≤ u := pow_nonneg (TINT_DEF_00002_nthRoot_nonneg hq hx) p
  have hv0 : 0 ≤ v := pow_nonneg (TINT_DEF_00002_nthRoot_nonneg hq' hx) p'
  have hqq' : 1 ≤ q * q' := Nat.mul_pos hq hq'
  have hu_pow : u ^ (q * q') = x ^ (p * q') := by
    dsimp only [u, TINT_DEF_00002_ratPowPair]
    calc
      ((TINT_DEF_00002_nthRoot q hq x hx) ^ p) ^ (q * q')
          = (TINT_DEF_00002_nthRoot q hq x hx) ^ (p * (q * q')) := (pow_mul _ _ _).symm
      _ = (TINT_DEF_00002_nthRoot q hq x hx) ^ (q * (p * q')) := by ring_nf
      _ = ((TINT_DEF_00002_nthRoot q hq x hx) ^ q) ^ (p * q') := pow_mul _ _ _
      _ = x ^ (p * q') := by rw [TINT_DEF_00002_nthRoot_pow hq hx]
  have hv_pow : v ^ (q * q') = x ^ (p * q') := by
    dsimp only [v, TINT_DEF_00002_ratPowPair]
    calc
      ((TINT_DEF_00002_nthRoot q' hq' x hx) ^ p') ^ (q * q')
          = (TINT_DEF_00002_nthRoot q' hq' x hx) ^ (p' * (q * q')) := (pow_mul _ _ _).symm
      _ = (TINT_DEF_00002_nthRoot q' hq' x hx) ^ (q' * (p' * q)) := by ring_nf
      _ = ((TINT_DEF_00002_nthRoot q' hq' x hx) ^ q') ^ (p' * q) := pow_mul _ _ _
      _ = x ^ (p' * q) := by rw [TINT_DEF_00002_nthRoot_pow hq' hx]
      _ = x ^ (p * q') := by rw [heq]
  have hroot_u := TINT_DEF_00002_nthRoot_unique hqq' (pow_nonneg hx (p * q')) hu0 hu_pow
  have hroot_v := TINT_DEF_00002_nthRoot_unique hqq' (pow_nonneg hx (p * q')) hv0 hv_pow
  exact hroot_u.trans hroot_v.symm

/-- Compatibilidad entre `TINT_DEF_00002_ratPow` y cualquier representante fraccionario `α = p / q`. -/
lemma TINT_PRO_00007_ratPow_eq_pair
    {x : ℝ} (hx : 0 ≤ x) {α : ℚ} (hα : 0 < α) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hrep : α = (p : ℚ) / (q : ℚ)) :
    TINT_DEF_00002_ratPow x hx α hα = TINT_DEF_00002_ratPowPair x hx p q hp hq := by
  unfold TINT_DEF_00002_ratPow
  apply TINT_PRO_00007_well_defined hx
  have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα
  have hnum_cast : (α.num.toNat : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hmul_q : (α.num : ℚ) / (α.den : ℚ) = (p : ℚ) / (q : ℚ) := by
    rw [Rat.num_div_den, hrep]
  have hden_ne : (α.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt α.pos)
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcross_q : (α.num : ℚ) * (q : ℚ) = (p : ℚ) * (α.den : ℚ) := by
    field_simp [hden_ne, hq_ne] at hmul_q
    linarith
  have hcross_z : α.num * (q : ℤ) = (p : ℤ) * (α.den : ℤ) := by exact_mod_cast hcross_q
  rw [← hnum_cast] at hcross_z
  exact_mod_cast hcross_z

lemma TINT_PRO_00007_ratPow_nonneg {x : ℝ} (hx : 0 ≤ x) {α : ℚ} (hα : 0 < α) :
    0 ≤ TINT_DEF_00002_ratPow x hx α hα := by
  unfold TINT_DEF_00002_ratPow TINT_DEF_00002_ratPowPair
  exact pow_nonneg (TINT_DEF_00002_nthRoot_nonneg _ hx) _

lemma TINT_PRO_00007_ratPow_zero {α : ℚ} (hα : 0 < α) :
    TINT_DEF_00002_ratPow 0 le_rfl α hα = 0 := by
  unfold TINT_DEF_00002_ratPow TINT_DEF_00002_ratPowPair
  have hroot0 : TINT_DEF_00002_nthRoot α.den (Nat.succ_le_of_lt α.pos) 0 le_rfl = 0 :=
    (TINT_DEF_00002_nthRoot_unique (Nat.succ_le_of_lt α.pos) le_rfl le_rfl
      (zero_pow (ne_of_gt α.pos))).symm
  rw [hroot0]
  have hp : α.num.toNat ≠ 0 := by
    have hnum : 0 < α.num := Rat.num_pos.mpr hα
    omega
  exact zero_pow hp

lemma TINT_PRO_00007_ratPow_one {α : ℚ} (hα : 0 < α) :
    TINT_DEF_00002_ratPow 1 (by norm_num) α hα = 1 := by
  unfold TINT_DEF_00002_ratPow TINT_DEF_00002_ratPowPair
  have hroot1 : TINT_DEF_00002_nthRoot α.den (Nat.succ_le_of_lt α.pos) 1 (by norm_num) = 1 :=
    (TINT_DEF_00002_nthRoot_unique (Nat.succ_le_of_lt α.pos) (by norm_num) (by norm_num)
      (one_pow _)).symm
  rw [hroot1, one_pow]

/-- `TINT-PRO-00007` Parte (2) — Multiplicatividad, `(x^k)^α = (x^α)^k` (incluyendo `k = 0`, `x = 0`)
y `x^{α+1} = x^α · x`. -/
theorem TINT_PRO_00007_algebra
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {α : ℚ} (hα : 0 < α) (k : ℕ) :
    TINT_DEF_00002_ratPow (x * y) (mul_nonneg hx hy) α hα =
      TINT_DEF_00002_ratPow x hx α hα * TINT_DEF_00002_ratPow y hy α hα ∧
    TINT_DEF_00002_ratPow (x ^ k) (pow_nonneg hx k) α hα =
      (TINT_DEF_00002_ratPow x hx α hα) ^ k ∧
    TINT_DEF_00002_ratPow x hx (α + 1) (by linarith) =
      TINT_DEF_00002_ratPow x hx α hα * x := by
  have hmul :
      ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v),
        TINT_DEF_00002_ratPow (u * v) (mul_nonneg hu hv) α hα =
          TINT_DEF_00002_ratPow u hu α hα * TINT_DEF_00002_ratPow v hv α hα := by
    intro u v hu hv
    unfold TINT_DEF_00002_ratPow TINT_DEF_00002_ratPowPair
    have hq : 1 ≤ α.den := Nat.succ_le_of_lt α.pos
    have hroot_mul :
        TINT_DEF_00002_nthRoot α.den hq u hu * TINT_DEF_00002_nthRoot α.den hq v hv =
          TINT_DEF_00002_nthRoot α.den hq (u * v) (mul_nonneg hu hv) := by
      apply TINT_DEF_00002_nthRoot_unique hq (mul_nonneg hu hv)
      · exact mul_nonneg (TINT_DEF_00002_nthRoot_nonneg hq hu) (TINT_DEF_00002_nthRoot_nonneg hq hv)
      · rw [mul_pow, TINT_DEF_00002_nthRoot_pow hq hu, TINT_DEF_00002_nthRoot_pow hq hv]
    rw [← hroot_mul, mul_pow]
  have hpowk : TINT_DEF_00002_ratPow (x ^ k) (pow_nonneg hx k) α hα =
      (TINT_DEF_00002_ratPow x hx α hα) ^ k := by
    induction k with
    | zero =>
      simp only [pow_zero]
      exact TINT_PRO_00007_ratPow_one hα
    | succ k ih =>
      have heq : x ^ (k + 1) = x ^ k * x := pow_succ x k
      calc
        TINT_DEF_00002_ratPow (x ^ (k + 1)) (pow_nonneg hx (k + 1)) α hα
            = TINT_DEF_00002_ratPow (x ^ k * x) (mul_nonneg (pow_nonneg hx k) hx) α hα := by
                congr 1
        _ = TINT_DEF_00002_ratPow (x ^ k) (pow_nonneg hx k) α hα *
              TINT_DEF_00002_ratPow x hx α hα := hmul (pow_nonneg hx k) hx
        _ = (TINT_DEF_00002_ratPow x hx α hα) ^ k * TINT_DEF_00002_ratPow x hx α hα := by rw [ih]
        _ = (TINT_DEF_00002_ratPow x hx α hα) ^ (k + 1) := (pow_succ _ k).symm
  have hsucc : TINT_DEF_00002_ratPow x hx (α + 1) (by linarith) =
      TINT_DEF_00002_ratPow x hx α hα * x := by
    let p := α.num.toNat
    let q := α.den
    have hp : 1 ≤ p := by have := Rat.num_pos.mpr hα; omega
    have hq : 1 ≤ q := Nat.succ_le_of_lt α.pos
    have hrep_α : α = (p : ℚ) / (q : ℚ) := by
      have hnum : (p : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hα))
      rw [← Rat.num_div_den α]
      congr 1
      exact_mod_cast hnum.symm
    have hrep_α1 : α + 1 = ((p + q : ℕ) : ℚ) / (q : ℚ) := by
      rw [hrep_α]
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hq_ne]
    rw [TINT_PRO_00007_ratPow_eq_pair hx (by linarith) (by omega : 1 ≤ p + q) hq hrep_α1,
        TINT_PRO_00007_ratPow_eq_pair hx hα hp hq hrep_α]
    unfold TINT_DEF_00002_ratPowPair
    rw [pow_add, TINT_DEF_00002_nthRoot_pow hq hx]
  exact ⟨hmul hx hy, hpowk, hsucc⟩

/-- `TINT-PRO-00007` Parte (3) — Monotonía estricta y preservación del intervalo `(0, 1)`. -/
theorem TINT_PRO_00007_strictMono
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) {α : ℚ} (hα : 0 < α) :
    0 ≤ TINT_DEF_00002_ratPow x hx α hα ∧
    TINT_DEF_00002_ratPow x hx α hα < TINT_DEF_00002_ratPow y (le_of_lt (lt_of_le_of_lt hx hxy)) α hα := by
  have hy : 0 ≤ y := le_of_lt (lt_of_le_of_lt hx hxy)
  refine ⟨TINT_PRO_00007_ratPow_nonneg hx hα, ?_⟩
  unfold TINT_DEF_00002_ratPow TINT_DEF_00002_ratPowPair
  have hq : 1 ≤ α.den := Nat.succ_le_of_lt α.pos
  have hq0 : α.den ≠ 0 := ne_of_gt α.pos
  have hp0 : α.num.toNat ≠ 0 := by have := Rat.num_pos.mpr hα; omega
  let u := TINT_DEF_00002_nthRoot α.den hq x hx
  let v := TINT_DEF_00002_nthRoot α.den hq y hy
  have hu0 : 0 ≤ u := TINT_DEF_00002_nthRoot_nonneg hq hx
  have hv0 : 0 ≤ v := TINT_DEF_00002_nthRoot_nonneg hq hy
  have huv : u < v := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact hlt
    · exfalso
      have := congrArg (fun t => t ^ α.den) heq
      rw [TINT_DEF_00002_nthRoot_pow hq hx, TINT_DEF_00002_nthRoot_pow hq hy] at this
      linarith
    · exfalso
      have hpow := pow_lt_pow_left₀ hgt hv0 hq0
      rw [TINT_DEF_00002_nthRoot_pow hq hx, TINT_DEF_00002_nthRoot_pow hq hy] at hpow
      linarith
  exact pow_lt_pow_left₀ huv hu0 hp0

theorem TINT_PRO_00007_unit_interval
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {α : ℚ} (hα : 0 < α) :
    (0 < TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα ∧
     TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα < 1) ∧
    (0 < TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith) ∧
     TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith) < 1) := by
  have h1 := (TINT_PRO_00007_strictMono le_rfl hr0 hα).2
  rw [TINT_PRO_00007_ratPow_zero hα] at h1
  have h2 := (TINT_PRO_00007_strictMono (le_of_lt hr0) hr1 hα).2
  rw [TINT_PRO_00007_ratPow_one hα] at h2
  have h3 := (TINT_PRO_00007_strictMono le_rfl hr0 (by linarith : 0 < α + 1)).2
  rw [TINT_PRO_00007_ratPow_zero (by linarith : 0 < α + 1)] at h3
  have h4 := (TINT_PRO_00007_strictMono (le_of_lt hr0) hr1 (by linarith : 0 < α + 1)).2
  rw [TINT_PRO_00007_ratPow_one (by linarith : 0 < α + 1)] at h4
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-! ## `TINT-LEM-00002` — Lema 1.6.3: Desigualdad algebraica bilateral para el cociente de Fermat -/

/-- `TINT-LEM-00002` (Lema 1.6.3 — Desigualdad algebraica bilateral y control de brecha para el
cociente geométrico de Fermat). -/
theorem TINT_LEM_00002_fermat_quotient_bounds
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let α : ℚ := (p : ℚ) / (q : ℚ)
    let hα : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
    let s : ℝ := TINT_DEF_00002_nthRoot q hq r (le_of_lt hr0)
    let Q : ℝ := (1 - r) / (1 - TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith))
    TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * Q < 1 / ((α : ℝ) + 1) ∧
    1 / ((α : ℝ) + 1) < Q ∧
    Q < (q : ℝ) ∧
    0 < Q - TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * Q ∧
    Q - TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * Q < (p : ℝ) * (q : ℝ) * (1 - s) := by
  dsimp only
  let α : ℚ := (p : ℚ) / (q : ℚ)
  have hα : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  let s : ℝ := TINT_DEF_00002_nthRoot q hq r (le_of_lt hr0)
  have hs0 : 0 < s := by
    by_contra hle
    push Not at hle
    have hs_eq : s = 0 := le_antisymm hle (TINT_DEF_00002_nthRoot_nonneg hq (le_of_lt hr0))
    have hr_eq : r = 0 := by
      rw [← TINT_DEF_00002_nthRoot_pow hq (le_of_lt hr0)]
      dsimp only [s] at hs_eq
      rw [hs_eq, zero_pow (by omega)]
    linarith
  have hs1 : s < 1 := by
    by_contra hge
    push Not at hge
    have hpow : 1 ≤ s ^ q := one_le_pow₀ hge
    rw [TINT_DEF_00002_nthRoot_pow hq (le_of_lt hr0)] at hpow
    linarith
  have hsq : s ^ q = r := TINT_DEF_00002_nthRoot_pow hq (le_of_lt hr0)
  have hrα : TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα = s ^ p := by
    rw [TINT_PRO_00007_ratPow_eq_pair (le_of_lt hr0) hα hp hq rfl]
    rfl
  have hrα1 : TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith) = s ^ (p + q) := by
    rw [(TINT_PRO_00007_algebra (le_of_lt hr0) (le_of_lt hr0) hα 0).2.2, hrα, pow_add, hsq]
  have h1s_pos : 0 < 1 - s := by linarith
  have h1s_ne : 1 - s ≠ 0 := ne_of_gt h1s_pos
  -- Identidades geométricas finitas: 1 - s^m = (1 - s) * ∑_{j < m} s^j
  have hgeom_m : ∀ m : ℕ, 1 - s ^ m = (1 - s) * ∑ j ∈ Finset.range m, s ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
      ring
  let A : ℝ := ∑ j ∈ Finset.range q, s ^ j
  let B : ℝ := ∑ j ∈ Finset.range (p + q), s ^ j
  have hA_pos : 0 < A := by
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    have hle : s ^ 0 ≤ A := Finset.single_le_sum (fun j _ => pow_nonneg (le_of_lt hs0) j) h0
    rw [pow_zero] at hle
    linarith
  have hB_gt1 : 1 < B := by
    have hpq2 : 2 ≤ p + q := by omega
    have hsplit : B = s ^ 0 + (s ^ 1 + ∑ j ∈ Finset.Ico 2 (p + q), s ^ j) := by
      dsimp only [B]
      have h01 : Finset.range (p + q) = insert 0 (insert 1 (Finset.Ico 2 (p + q))) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.Ico 2 (p + q), s ^ j :=
      Finset.sum_nonneg (fun j _ => pow_nonneg (le_of_lt hs0) j)
    rw [hsplit, pow_zero, pow_one]
    linarith
  have hB_pos : 0 < B := by linarith
  have hQ_eq : (1 - r) / (1 - TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith)) =
      A / B := by
    rw [hrα1, ← hsq, hgeom_m q, hgeom_m (p + q)]
    dsimp only [A, B]
    field_simp [h1s_ne, ne_of_gt hB_pos]
  -- (c) Cota uniforme Q < q
  have hA_le_q : A ≤ (q : ℝ) := by
    have hle : A ≤ ∑ _j ∈ Finset.range q, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => pow_le_one₀ (le_of_lt hs0) (le_of_lt hs1))
    simpa using hle
  have hQ_lt_q : A / B < (q : ℝ) := by
    rw [div_lt_iff₀ hB_pos]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    nlinarith
  -- Expresión racional de 1 / (α + 1) = q / (p + q)
  have hα1_eq : (1 : ℝ) / ((α : ℝ) + 1) = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
    dsimp only [α]
    push_cast
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpq_ne : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
    field_simp [hq_ne, hpq_ne]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  -- (b) Desigualdad derecha: 1 / (α + 1) < A / B
  have hright : (1 : ℝ) / ((α : ℝ) + 1) < A / B := by
    rw [hα1_eq, div_lt_div_iff₀ hpq_pos hB_pos]
    have hB_split : B = A + ∑ j ∈ Finset.Ico q (p + q), s ^ j := by
      dsimp only [B, A]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : q ≤ p + q)]
    have htail_lt : (∑ j ∈ Finset.Ico q (p + q), s ^ j) < (p : ℝ) * s ^ (q - 1) := by
      have hne : (Finset.Ico q (p + q)).Nonempty := ⟨q, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hlt : (∑ j ∈ Finset.Ico q (p + q), s ^ j) <
          ∑ _j ∈ Finset.Ico q (p + q), s ^ (q - 1) := by
        refine Finset.sum_lt_sum_of_nonempty hne (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        exact pow_lt_pow_right_of_lt_one₀ hs0 hs1 (by omega)
      simpa [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel] using hlt
    have hhead_ge : (q : ℝ) * s ^ (q - 1) ≤ A := by
      have hge : (∑ _j ∈ Finset.range q, s ^ (q - 1)) ≤ A := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        exact pow_le_pow_of_le_one (le_of_lt hs0) (le_of_lt hs1) (by omega)
      simpa using hge
    rw [hB_split]
    nlinarith
  -- (a) Desigualdad izquierda: s^p * (A / B) < 1 / (α + 1)
  have hleft : s ^ p * (A / B) < (1 : ℝ) / ((α : ℝ) + 1) := by
    rw [hα1_eq, mul_div_assoc', div_lt_div_iff₀ hB_pos hpq_pos]
    have hspA : s ^ p * A = ∑ j ∈ Finset.Ico p (p + q), s ^ j := by
      dsimp only [A]
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun j => p + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j₁ _ j₂ _ h; dsimp only at h; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨k - p, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro j _; rw [pow_add]
    have hB_split : B = (∑ j ∈ Finset.range p, s ^ j) + ∑ j ∈ Finset.Ico p (p + q), s ^ j := by
      dsimp only [B]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : p ≤ p + q)]
    have htail_le : (∑ j ∈ Finset.Ico p (p + q), s ^ j) ≤ (q : ℝ) * s ^ p := by
      have hle : (∑ j ∈ Finset.Ico p (p + q), s ^ j) ≤ ∑ _j ∈ Finset.Ico p (p + q), s ^ p := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        exact pow_le_pow_of_le_one (le_of_lt hs0) (le_of_lt hs1) hj.1
      simpa [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left] using hle
    have hhead_gt : (p : ℝ) * s ^ p < ∑ j ∈ Finset.range p, s ^ j := by
      have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hlt : (∑ _j ∈ Finset.range p, s ^ p) < ∑ j ∈ Finset.range p, s ^ j := by
        refine Finset.sum_lt_sum_of_nonempty hne (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        exact pow_lt_pow_right_of_lt_one₀ hs0 hs1 hj
      simpa using hlt
    rw [hspA, hB_split]
    nlinarith
  -- (d)-(e) Control de brecha 0 < Q - r^α Q < p q (1 - s)
  have hsp_lt1 : s ^ p < 1 := pow_lt_one₀ (le_of_lt hs0) hs1 (by omega)
  have hgap_pos : 0 < A / B - s ^ p * (A / B) := by
    have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
    nlinarith
  have h1sp_le : 1 - s ^ p ≤ (p : ℝ) * (1 - s) := by
    rw [hgeom_m p]
    have hsum_le : (∑ j ∈ Finset.range p, s ^ j) ≤ (p : ℝ) := by
      have hle : (∑ j ∈ Finset.range p, s ^ j) ≤ ∑ _j ∈ Finset.range p, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => pow_le_one₀ (le_of_lt hs0) (le_of_lt hs1))
      simpa using hle
    nlinarith
  have hgap_lt : A / B - s ^ p * (A / B) < (p : ℝ) * (q : ℝ) * (1 - s) := by
    have hfac : A / B - s ^ p * (A / B) = (1 - s ^ p) * (A / B) := by ring
    rw [hfac]
    have h1sp_pos : 0 < 1 - s ^ p := by linarith
    have hstep1 : (1 - s ^ p) * (A / B) < (1 - s ^ p) * (q : ℝ) :=
      mul_lt_mul_of_pos_left hQ_lt_q h1sp_pos
    have hstep2 : (1 - s ^ p) * (q : ℝ) ≤ (p : ℝ) * (1 - s) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right h1sp_le (le_of_lt hq_pos)
    linarith
  rw [hQ_eq, hrα]
  exact ⟨hleft, hright, hQ_lt_q, hgap_pos, hgap_lt⟩

/-! ## `TINT-THM-00003` — Teorema 1.6.4: Cuadratura de Fermat para potencias racionales positivas -/

/-- Función potencia `x^α` extendida por `0` en `(-∞, 0)` para trabajar sobre `ℝ → ℝ`. -/
noncomputable def TINT_THM_00003_powerFun (α : ℚ) (hα : 0 < α) (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then TINT_DEF_00002_ratPow x hx α hα else 0

/-- `TINT-THM-00003` (Teorema 1.6.4 — Cuadratura de Fermat para potencias racionales positivas). -/
theorem TINT_THM_00003_fermat_quadrature
    {a : ℝ} (ha : 0 < a) {α : ℚ} (hα : 0 < α)
    (𝒜 : TINT_DEF_00001_AdmissibleArea 0 a ha (TINT_THM_00003_powerFun α hα)) :
    𝒜.area 0 a = TINT_DEF_00002_ratPow a (le_of_lt ha) (α + 1) (by linarith) / ((α : ℝ) + 1) ∧
    ∀ b : ℝ, (hb0 : 0 ≤ b) → b < a →
      𝒜.area b a =
        (TINT_DEF_00002_ratPow a (le_of_lt ha) (α + 1) (by linarith) -
          TINT_DEF_00002_ratPow b hb0 (α + 1) (by linarith)) / ((α : ℝ) + 1) := by
  -- Paso 1: Lema reutilizable sobre cualquier intervalo [0, c] con c > 0
  have hmain : ∀ {c : ℝ} (hc : 0 < c)
      (ℬ : TINT_DEF_00001_AdmissibleArea 0 c hc (TINT_THM_00003_powerFun α hα)),
      ℬ.area 0 c = TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) / ((α : ℝ) + 1) := by
    intro c hc ℬ
    let p : ℕ := α.num.toNat
    let q : ℕ := α.den
    have hp : 1 ≤ p := by have := Rat.num_pos.mpr hα; omega
    have hq : 1 ≤ q := Nat.succ_le_of_lt α.pos
    have hrep : α = (p : ℚ) / (q : ℚ) := by
      have hnum : (p : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hα))
      rw [← Rat.num_div_den α]
      congr 1
      exact_mod_cast hnum.symm
    have hcα1_pos : 0 < TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) := by
      have h0 := (TINT_PRO_00007_strictMono le_rfl hc (by linarith : 0 < α + 1)).2
      rw [TINT_PRO_00007_ratPow_zero (by linarith : 0 < α + 1)] at h0
      exact h0
    -- Encierro geométrico para todo r ∈ (0, 1) usando solo aditividad finita + límite N → ∞
    have hbracket : ∀ r : ℝ, (hr0 : 0 < r) → r < 1 →
        TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
          (TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα *
            ((1 - r) / (1 - TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith)))) ≤
          ℬ.area 0 c ∧
        ℬ.area 0 c ≤
          TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
            ((1 - r) / (1 - TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith))) := by
      intro r hr0 hr1
      let ρ : ℝ := TINT_DEF_00002_ratPow r (le_of_lt hr0) (α + 1) (by linarith)
      have hρ_unit := (TINT_PRO_00007_unit_interval hr0 hr1 hα).2
      have hρ0 : 0 < ρ := hρ_unit.1
      have hρ1 : ρ < 1 := hρ_unit.2
      have hN_bounds : ∀ N : ℕ, 1 ≤ N →
          TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
            TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * (1 - r) *
            (∑ k ∈ Finset.range N, ρ ^ k) ≤ ℬ.area 0 c ∧
          ℬ.area 0 c ≤
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * ρ ^ N +
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 - r) *
              (∑ k ∈ Finset.range N, ρ ^ k) := by
        intro N hN
        -- Partición finita: x 0 = 0, x j = c * r^(N + 1 - j) para 1 ≤ j ≤ N + 1
        let x : ℕ → ℝ := fun j => if j = 0 then 0 else c * r ^ (N + 1 - j)
        have hx0 : x 0 = 0 := by simp [x]
        have hxN1 : x (N + 1) = c := by simp [x]
        have hstep : ∀ j, j < N + 1 → x j ≤ x (j + 1) := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            dsimp only [x]
            simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
            positivity
          · dsimp only [x]
            rw [if_neg hj0, if_neg (by omega)]
            have hpow : r ^ (N + 1 - j) ≤ r ^ (N + 1 - (j + 1)) :=
              pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
            exact mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
        have hadd := TINT_PRO_00004_finite_additivity ℬ (N + 1) (by omega) x
          (by rw [hx0]) (by rw [hxN1]) hstep
        rw [hx0, hxN1] at hadd
        -- Separar la cola [0, c * r^N] (j = 1) de los N intervalos geométricos (j = 2 .. N + 1)
        have hsplit_sum :
            (∑ j ∈ Finset.Icc 1 (N + 1), ℬ.area (x (j - 1)) (x j)) =
              ℬ.area 0 (c * r ^ N) +
              ∑ k ∈ Finset.range N, ℬ.area (c * r ^ (k + 1)) (c * r ^ k) := by
          have h1 : 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          have hIcc : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hhead : ℬ.area (x 0) (x 1) = ℬ.area 0 (c * r ^ N) := by
            simp [x]
          rw [hhead]
          congr 1
          refine Finset.sum_nbij (fun j => N + 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
            dsimp only at h; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_range] at hk
            refine ⟨N + 1 - k, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            dsimp only [x]
            rw [if_neg (by omega : j - 1 ≠ 0), if_neg (by omega : j ≠ 0)]
            have he1 : N + 1 - (j - 1) = N + 1 - j + 1 := by omega
            rw [he1]
        rw [hsplit_sum] at hadd
        -- Cota en la cola [0, c * r^N]
        have hcrN_nonneg : 0 ≤ c * r ^ N := by positivity
        have hcrN_le : c * r ^ N ≤ c := by
          have h1 : r ^ N ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
          nlinarith
        have htail_A3 := ℬ.A3_bounds 0 (c * r ^ N) 0
          (TINT_DEF_00002_ratPow (c * r ^ N) hcrN_nonneg α hα) le_rfl hcrN_nonneg hcrN_le
          (fun t ht0 ht1 => by
            dsimp only [TINT_THM_00003_powerFun]
            rw [dif_pos ht0]
            refine ⟨TINT_PRO_00007_ratPow_nonneg ht0 hα, ?_⟩
            rcases eq_or_lt_of_le ht1 with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (TINT_PRO_00007_strictMono ht0 hlt hα).2)
        have htail_val :
            TINT_DEF_00002_ratPow (c * r ^ N) hcrN_nonneg α hα * (c * r ^ N - 0) =
              TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * ρ ^ N := by
          have ha1 := (TINT_PRO_00007_algebra (le_of_lt hc) (pow_nonneg (le_of_lt hr0) N) hα N).1
          have ha2 := (TINT_PRO_00007_algebra (le_of_lt hr0) (le_of_lt hr0) hα N).2.1
          have ha3 := (TINT_PRO_00007_algebra (le_of_lt hc) (le_of_lt hc) hα 0).2.2
          have ha4 := (TINT_PRO_00007_algebra (le_of_lt hr0) (le_of_lt hr0) hα 0).2.2
          rw [ha1, ha2, sub_zero]
          dsimp only [ρ]
          rw [ha3, ha4, mul_pow]
          ring
        rw [zero_mul, htail_val] at htail_A3
        -- Cota en cada bloque geométrico [c * r^(k+1), c * r^k]
        have hblock : ∀ k ∈ Finset.range N,
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * (1 - r) * ρ ^ k ≤
              ℬ.area (c * r ^ (k + 1)) (c * r ^ k) ∧
            ℬ.area (c * r ^ (k + 1)) (c * r ^ k) ≤
              TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 - r) * ρ ^ k := by
          intro k _
          have hu0 : 0 ≤ c * r ^ (k + 1) := by positivity
          have hv0 : 0 ≤ c * r ^ k := by positivity
          have huv : c * r ^ (k + 1) ≤ c * r ^ k := by
            have : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (Nat.le_succ k)
            exact mul_le_mul_of_nonneg_left this (le_of_lt hc)
          have hvc : c * r ^ k ≤ c := by
            have : r ^ k ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
            nlinarith
          have hA3 := ℬ.A3_bounds (c * r ^ (k + 1)) (c * r ^ k)
            (TINT_DEF_00002_ratPow (c * r ^ (k + 1)) hu0 α hα)
            (TINT_DEF_00002_ratPow (c * r ^ k) hv0 α hα)
            hu0 huv hvc (fun t ht1 ht2 => by
              have ht0 : 0 ≤ t := le_trans hu0 ht1
              dsimp only [TINT_THM_00003_powerFun]
              rw [dif_pos ht0]
              constructor
              · rcases eq_or_lt_of_le ht1 with rfl | hlt
                · exact le_rfl
                · exact le_of_lt (TINT_PRO_00007_strictMono hu0 hlt hα).2
              · rcases eq_or_lt_of_le ht2 with rfl | hlt
                · exact le_rfl
                · exact le_of_lt (TINT_PRO_00007_strictMono ht0 hlt hα).2)
          have ha3 := (TINT_PRO_00007_algebra (le_of_lt hc) (le_of_lt hc) hα 0).2.2
          have ha4 := (TINT_PRO_00007_algebra (le_of_lt hr0) (le_of_lt hr0) hα 0).2.2
          have hlo_eq :
              TINT_DEF_00002_ratPow (c * r ^ (k + 1)) hu0 α hα * (c * r ^ k - c * r ^ (k + 1)) =
                TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
                  TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * (1 - r) * ρ ^ k := by
            have hm1 := (TINT_PRO_00007_algebra (le_of_lt hc) (pow_nonneg (le_of_lt hr0) (k + 1)) hα 0).1
            have hm2 := (TINT_PRO_00007_algebra (le_of_lt hr0) (le_of_lt hr0) hα (k + 1)).2.1
            rw [hm1, hm2, pow_succ]
            dsimp only [ρ]
            rw [ha3, ha4, mul_pow, pow_succ]
            ring
          have hhi_eq :
              TINT_DEF_00002_ratPow (c * r ^ k) hv0 α hα * (c * r ^ k - c * r ^ (k + 1)) =
                TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 - r) * ρ ^ k := by
            have hm1 := (TINT_PRO_00007_algebra (le_of_lt hc) (pow_nonneg (le_of_lt hr0) k) hα 0).1
            have hm2 := (TINT_PRO_00007_algebra (le_of_lt hr0) (le_of_lt hr0) hα k).2.1
            rw [hm1, hm2]
            dsimp only [ρ]
            rw [ha3, ha4, mul_pow, pow_succ]
            ring
          rw [hlo_eq, hhi_eq] at hA3
          exact hA3
        have hsum_lo := Finset.sum_le_sum (fun k hk => (hblock k hk).1)
        have hsum_hi := Finset.sum_le_sum (fun k hk => (hblock k hk).2)
        rw [← Finset.mul_sum] at hsum_lo hsum_hi
        rw [hadd]
        constructor <;> linarith [htail_A3.1, htail_A3.2]
      -- Paso al límite N → ∞ con r fijo
      have hρ_tendsto : Tendsto (fun N : ℕ => ρ ^ N) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1
      have hgeom_tendsto : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ρ ^ k) atTop (nhds (1 / (1 - ρ))) := by
        have hrew : ∀ N : ℕ, (∑ k ∈ Finset.range N, ρ ^ k) = (1 - ρ ^ N) / (1 - ρ) := by
          intro N
          have hne : 1 - ρ ≠ 0 := by linarith
          have hprod : (1 - ρ) * (∑ k ∈ Finset.range N, ρ ^ k) = 1 - ρ ^ N := by
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
              ring
          exact (eq_div_iff hne).mpr (by linarith)
        have hlim : Tendsto (fun N : ℕ => (1 - ρ ^ N) / (1 - ρ)) atTop (nhds ((1 - 0) / (1 - ρ))) :=
          (tendsto_const_nhds.sub hρ_tendsto).div_const (1 - ρ)
        simpa [hrew] using hlim
      have hlo_lim :
          Tendsto
            (fun N : ℕ => TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * (1 - r) *
              (∑ k ∈ Finset.range N, ρ ^ k))
            atTop
            (nhds (TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              (TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * ((1 - r) / (1 - ρ))))) := by
        have hmul := hgeom_tendsto.const_mul
          (TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
            TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * (1 - r))
        have hval :
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * (1 - r) * (1 / (1 - ρ)) =
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              (TINT_DEF_00002_ratPow r (le_of_lt hr0) α hα * ((1 - r) / (1 - ρ))) := by ring
        rw [hval] at hmul
        exact hmul
      have hhi_lim :
          Tendsto
            (fun N : ℕ => TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * ρ ^ N +
              TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 - r) *
                (∑ k ∈ Finset.range N, ρ ^ k))
            atTop
            (nhds (TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              ((1 - r) / (1 - ρ)))) := by
        have h1 := hρ_tendsto.const_mul (TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith))
        have h2 := hgeom_tendsto.const_mul
          (TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 - r))
        have hadd := h1.add h2
        have hval :
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * 0 +
              TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 - r) * (1 / (1 - ρ)) =
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * ((1 - r) / (1 - ρ)) := by ring
        rw [hval] at hadd
        exact hadd
      constructor
      · exact le_of_tendsto hlo_lim (eventually_atTop.mpr ⟨1, fun N hN => (hN_bounds N hN).1⟩)
      · exact ge_of_tendsto hhi_lim (eventually_atTop.mpr ⟨1, fun N hN => (hN_bounds N hN).2⟩)
    -- Evaluación en r_n = (1 - 1 / (n + 1))^q y exhaución vía TINT-LEM-00002 y TINT-THM-00001
    let sSeq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
    let rSeq : ℕ → ℝ := fun n => (sSeq n) ^ q
    have hs_pos : ∀ n : ℕ, 1 ≤ n → 0 < sSeq n := by
      intro n hn
      dsimp only [sSeq]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 1 < (n : ℝ) + 1 := by linarith
      have hlt : 1 / ((n : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr hden
      linarith
    have hs_lt1 : ∀ n : ℕ, 1 ≤ n → sSeq n < 1 := by
      intro n hn
      dsimp only [sSeq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hr_pos : ∀ n : ℕ, 1 ≤ n → 0 < rSeq n := fun n hn => pow_pos (hs_pos n hn) q
    have hr_lt1 : ∀ n : ℕ, 1 ≤ n → rSeq n < 1 := fun n hn =>
      pow_lt_one₀ (le_of_lt (hs_pos n hn)) (hs_lt1 n hn) (by omega)
    let I : ℕ → ℝ := fun n =>
      if h : 1 ≤ n then
        TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
          (TINT_DEF_00002_ratPow (rSeq n) (le_of_lt (hr_pos n h)) α hα *
            ((1 - rSeq n) /
              (1 - TINT_DEF_00002_ratPow (rSeq n) (le_of_lt (hr_pos n h)) (α + 1) (by linarith))))
      else 0
    let C : ℕ → ℝ := fun n =>
      if h : 1 ≤ n then
        TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
          ((1 - rSeq n) /
            (1 - TINT_DEF_00002_ratPow (rSeq n) (le_of_lt (hr_pos n h)) (α + 1) (by linarith)))
      else 0
    have hA_b : ∀ n, 1 ≤ n → I n ≤ ℬ.area 0 c ∧ ℬ.area 0 c ≤ C n := by
      intro n hn
      dsimp only [I, C]
      rw [dif_pos hn, dif_pos hn]
      exact hbracket (rSeq n) (hr_pos n hn) (hr_lt1 n hn)
    have hB_b : ∀ n, 1 ≤ n →
        I n ≤ TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) / ((α : ℝ) + 1) ∧
        TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) / ((α : ℝ) + 1) ≤ C n := by
      intro n hn
      dsimp only [I, C]
      rw [dif_pos hn, dif_pos hn]
      have hlem := TINT_LEM_00002_fermat_quotient_bounds hp hq (hr_pos n hn) (hr_lt1 n hn)
      have hα_eq : (p : ℚ) / (q : ℚ) = α := hrep.symm
      simp only [hα_eq] at hlem
      have h1 := mul_lt_mul_of_pos_left hlem.1 hcα1_pos
      have h2 := mul_lt_mul_of_pos_left hlem.2.1 hcα1_pos
      have hdiv : TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (1 / ((α : ℝ) + 1)) =
          TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) / ((α : ℝ) + 1) := by ring
      rw [hdiv] at h1 h2
      exact ⟨le_of_lt h1, le_of_lt h2⟩
    have hGap : Tendsto (fun n => C n - I n) atTop (nhds 0) := by
      have hupper : Tendsto
          (fun n : ℕ =>
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (p : ℝ) * (q : ℝ) /
              ((n : ℝ) + 1))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
            (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [Nat.cast_add, Nat.cast_one] using h0
        have h2 := h1.const_mul
          (TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (p : ℝ) * (q : ℝ))
        simpa [div_eq_mul_inv, mul_one] using h2
      refine squeeze_zero' ?_ ?_ hupper
      · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        dsimp only [I, C]
        rw [dif_pos hn, dif_pos hn]
        have hlem := TINT_LEM_00002_fermat_quotient_bounds hp hq (hr_pos n hn) (hr_lt1 n hn)
        have hα_eq : (p : ℚ) / (q : ℚ) = α := hrep.symm
        simp only [hα_eq] at hlem
        have hmul := mul_pos hcα1_pos hlem.2.2.2.1
        linarith
      · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
        dsimp only [I, C]
        rw [dif_pos hn, dif_pos hn]
        have hlem := TINT_LEM_00002_fermat_quotient_bounds hp hq (hr_pos n hn) (hr_lt1 n hn)
        have hα_eq : (p : ℚ) / (q : ℚ) = α := hrep.symm
        simp only [hα_eq] at hlem
        have hs_root : TINT_DEF_00002_nthRoot q hq (rSeq n) (le_of_lt (hr_pos n hn)) = sSeq n :=
          (TINT_DEF_00002_nthRoot_unique hq (le_of_lt (hr_pos n hn)) (le_of_lt (hs_pos n hn)) rfl).symm
        rw [hs_root] at hlem
        have h1s : 1 - sSeq n = 1 / ((n : ℝ) + 1) := by dsimp only [sSeq]; ring
        have hmul := mul_lt_mul_of_pos_left hlem.2.2.2.2 hcα1_pos
        rw [h1s] at hmul
        have hrhs :
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) *
              ((p : ℝ) * (q : ℝ) * (1 / ((n : ℝ) + 1))) =
            TINT_DEF_00002_ratPow c (le_of_lt hc) (α + 1) (by linarith) * (p : ℝ) * (q : ℝ) /
              ((n : ℝ) + 1) := by ring
        linarith
    exact TINT_THM_00001_exhaustion_unique hGap hA_b hB_b
  -- Conclusión sobre [0, a] y sobre [b, a]
  have h0a := hmain ha 𝒜
  refine ⟨h0a, ?_⟩
  intro b hb0 hba
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rw [TINT_PRO_00007_ratPow_zero (by linarith), sub_zero]
    exact h0a
  · let ℬ : TINT_DEF_00001_AdmissibleArea 0 b hb_pos (TINT_THM_00003_powerFun α hα) :=
      { area := 𝒜.area
        A1_zero := fun u hu0 hub => 𝒜.A1_zero u hu0 (le_trans hub (le_of_lt hba))
        A2_add := fun u v w hu0 huv hvw hwb =>
          𝒜.A2_add u v w hu0 huv hvw (le_trans hwb (le_of_lt hba))
        A3_bounds := fun u v m M hu0 huv hvb h =>
          𝒜.A3_bounds u v m M hu0 huv (le_trans hvb (le_of_lt hba)) h }
    have h0b : 𝒜.area 0 b =
        TINT_DEF_00002_ratPow b (le_of_lt hb_pos) (α + 1) (by linarith) / ((α : ℝ) + 1) :=
      hmain hb_pos ℬ
    have hsplit := 𝒜.A2_add 0 b a le_rfl (le_of_lt hb_pos) (le_of_lt hba) le_rfl
    have hdiff :
        TINT_DEF_00002_ratPow a (le_of_lt ha) (α + 1) (by linarith) / ((α : ℝ) + 1) -
          TINT_DEF_00002_ratPow b hb0 (α + 1) (by linarith) / ((α : ℝ) + 1) =
        (TINT_DEF_00002_ratPow a (le_of_lt ha) (α + 1) (by linarith) -
          TINT_DEF_00002_ratPow b hb0 (α + 1) (by linarith)) / ((α : ℝ) + 1) := by ring
    linarith

end TratadoIntegracion.Chapter1.Fermat
