import TratadoIntegracion.Chapter1.PowerSums
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Capítulo 5, Sección 5.2 — La recta real extendida `ℝ̄` y las series en `[0, +∞]`

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §5.2
de `TINT-C05 v1.0.0` (`choice-use: none` en todos los nodos):

- `TINT-DEF-00015` (§5.2.1): Recta real extendida `ExtReal`, orden total, operaciones
  parciales (dejando `(posInf, negInf)` y `(negInf, posInf)` explícitamente indefinidos)
  y semieje no negativo `[0, +∞]` (`NNExtReal`).
- `TINT-CNV-00002` (§5.2.2): Convención `0 · (±∞) = (±∞) · 0 = 0` en aritmética de
  medidas e integrales.
- `TINT-PRO-00023` (§5.2.3): Completitud de orden de `ExtReal` y `NNExtReal`, leyes
  aritméticas en `[0, +∞]`, identidad `(sup A) + c = sup {a + c | a ∈ A}` y límites
  monótonos en `[0, +∞]`.
- `TINT-DEF-00016` (§5.2.4): Series de términos en `[0, +∞]` como supremo de sumas
  parciales finitas.
- `TINT-THM-00022` (§5.2.5): Caracterización por subconjuntos finitos, monotonía,
  linealidad positiva, invariancia por reordenación, biyectividad explícita de la
  aplicación triangular de Cantor `κ(i, j) = T_{i+j} + j` (apoyada en `TINT-PRO-00001`)
  y teorema de Tonelli discreto.

Construcción enteramente propia sobre `ℝ`, sin importar módulos preconstruidos de
reales extendidos, teoría de la medida ni integración de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter5.ExtendedReals

open TratadoIntegracion.Chapter1.PowerSums

/-! ### `TINT-DEF-00015` (§5.2.1): Recta real extendida `ExtReal` y semieje `[0, +∞]` -/

/-- `TINT-DEF-00015`: La recta real extendida `ℝ̄ := ℝ ∪ {-∞, +∞}`. -/
inductive TINT_DEF_00015_ExtReal : Type
  | negInf : TINT_DEF_00015_ExtReal
  | finite : ℝ → TINT_DEF_00015_ExtReal
  | posInf : TINT_DEF_00015_ExtReal

namespace TINT_DEF_00015_ExtReal

/-- Orden total extendido en `ℝ̄`: `-∞ ≤ x ≤ +∞` y orden real sobre `ℝ`. -/
def le : TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → Prop
  | negInf, _ => True
  | finite _, negInf => False
  | finite r, finite s => r ≤ s
  | finite _, posInf => True
  | posInf, posInf => True
  | posInf, _ => False

/-- Orden estricto extendido en `ℝ̄`. -/
def lt : TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → Prop
  | negInf, negInf => False
  | negInf, _ => True
  | finite _, negInf => False
  | finite r, finite s => r < s
  | finite _, posInf => True
  | posInf, _ => False

instance : LE TINT_DEF_00015_ExtReal := ⟨le⟩
instance : LT TINT_DEF_00015_ExtReal := ⟨lt⟩

@[simp] lemma negInf_le (x : TINT_DEF_00015_ExtReal) : negInf ≤ x := trivial
@[simp] lemma le_posInf (x : TINT_DEF_00015_ExtReal) : x ≤ posInf := by cases x <;> trivial
@[simp] lemma finite_le_finite {r s : ℝ} : finite r ≤ finite s ↔ r ≤ s := Iff.rfl
@[simp] lemma finite_lt_finite {r s : ℝ} : finite r < finite s ↔ r < s := Iff.rfl

private lemma le_refl' (x : TINT_DEF_00015_ExtReal) : x ≤ x := by
  cases x with
  | negInf => trivial
  | finite r => exact le_refl r
  | posInf => trivial

private lemma le_trans' {x y z : TINT_DEF_00015_ExtReal} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  cases x with
  | negInf => trivial
  | posInf =>
    cases y with
    | posInf => exact hyz
    | negInf => exact False.elim hxy
    | finite _ => exact False.elim hxy
  | finite rx =>
    cases y with
    | negInf => exact False.elim hxy
    | posInf =>
      cases z with
      | posInf => trivial
      | negInf => exact False.elim hyz
      | finite _ => exact False.elim hyz
    | finite ry =>
      cases z with
      | negInf => exact False.elim hyz
      | posInf => trivial
      | finite rz => exact le_trans (a := rx) (b := ry) (c := rz) hxy hyz

private lemma le_antisymm' {x y : TINT_DEF_00015_ExtReal} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  cases x with
  | negInf =>
    cases y with
    | negInf => rfl
    | finite _ => exact False.elim hyx
    | posInf => exact False.elim hyx
  | posInf =>
    cases y with
    | posInf => rfl
    | negInf => exact False.elim hxy
    | finite _ => exact False.elim hxy
  | finite rx =>
    cases y with
    | negInf => exact False.elim hxy
    | posInf => exact False.elim hyx
    | finite ry => exact congrArg finite (le_antisymm (a := rx) (b := ry) hxy hyx)

private lemma le_total' (x y : TINT_DEF_00015_ExtReal) : x ≤ y ∨ y ≤ x := by
  cases x with
  | negInf => exact Or.inl trivial
  | posInf => exact Or.inr (le_posInf y)
  | finite rx =>
    cases y with
    | negInf => exact Or.inr trivial
    | posInf => exact Or.inl trivial
    | finite ry => exact le_total rx ry

private lemma lt_iff_le_not_ge' (x y : TINT_DEF_00015_ExtReal) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  cases x with
  | negInf =>
    cases y with
    | negInf => exact ⟨False.elim, fun h => h.2 trivial⟩
    | finite _ => exact ⟨fun _ => ⟨trivial, not_false⟩, fun _ => trivial⟩
    | posInf => exact ⟨fun _ => ⟨trivial, not_false⟩, fun _ => trivial⟩
  | posInf =>
    cases y with
    | negInf => exact ⟨False.elim, fun h => False.elim h.1⟩
    | finite _ => exact ⟨False.elim, fun h => False.elim h.1⟩
    | posInf => exact ⟨False.elim, fun h => h.2 trivial⟩
  | finite rx =>
    cases y with
    | negInf => exact ⟨False.elim, fun h => False.elim h.1⟩
    | posInf => exact ⟨fun _ => ⟨trivial, not_false⟩, fun _ => trivial⟩
    | finite ry => exact lt_iff_le_not_ge (a := rx) (b := ry)

noncomputable instance : LinearOrder TINT_DEF_00015_ExtReal where
  le := le
  lt := lt
  le_refl := le_refl'
  le_trans := fun _ _ _ => le_trans'
  le_antisymm := fun _ _ => le_antisymm'
  le_total := le_total'
  lt_iff_le_not_ge := lt_iff_le_not_ge'
  toDecidableLE := Classical.decRel _

/-- Opuesto en `ℝ̄`: `-(+∞) = -∞`, `-(-∞) = +∞`, `-(finite r) = finite (-r)`. -/
def neg : TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal
  | negInf => posInf
  | finite r => finite (-r)
  | posInf => negInf

instance : Neg TINT_DEF_00015_ExtReal := ⟨neg⟩

@[simp] lemma neg_negInf : -negInf = posInf := rfl
@[simp] lemma neg_posInf : -posInf = negInf := rfl
@[simp] lemma neg_finite (r : ℝ) : -(finite r) = finite (-r) := rfl

lemma neg_neg (x : TINT_DEF_00015_ExtReal) : -(-x) = x := by
  cases x with
  | negInf => rfl
  | finite r => simp
  | posInf => rfl

lemma neg_le_neg_iff {x y : TINT_DEF_00015_ExtReal} : -x ≤ -y ↔ y ≤ x := by
  cases x with
  | negInf =>
    cases y with
    | negInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | finite _ => exact ⟨False.elim, False.elim⟩
    | posInf => exact ⟨False.elim, False.elim⟩
  | posInf =>
    cases y with
    | negInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | finite _ => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | posInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | finite rx =>
    cases y with
    | negInf => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | posInf => exact ⟨False.elim, False.elim⟩
    | finite ry => exact _root_.neg_le_neg_iff (a := rx) (b := ry)

end TINT_DEF_00015_ExtReal

/-- Dominio exacto de la suma parcial en `ℝ̄`: deja `(+∞) + (-∞)` y `(-∞) + (+∞)`
estrictamente indefinidos (`DQA-01`). -/
def TINT_DEF_00015_AddDefined : TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → Prop
  | .posInf, .negInf => False
  | .negInf, .posInf => False
  | _, _ => True

/-- Suma parcial en `ℝ̄`, retornando `none` exactamente en `(+∞) + (-∞)` y `(-∞) + (+∞)`. -/
def TINT_DEF_00015_addPartial :
    TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → Option TINT_DEF_00015_ExtReal
  | .finite r, .finite s => some (.finite (r + s))
  | .finite _, .posInf => some .posInf
  | .posInf, .finite _ => some .posInf
  | .posInf, .posInf => some .posInf
  | .finite _, .negInf => some .negInf
  | .negInf, .finite _ => some .negInf
  | .negInf, .negInf => some .negInf
  | .posInf, .negInf => none
  | .negInf, .posInf => none

lemma TINT_DEF_00015_addPartial_isSome_iff (x y : TINT_DEF_00015_ExtReal) :
    (TINT_DEF_00015_addPartial x y).isSome ↔ TINT_DEF_00015_AddDefined x y := by
  cases x <;> cases y <;> simp [TINT_DEF_00015_addPartial, TINT_DEF_00015_AddDefined]

/-- Dominio del producto parcial en `ℝ̄` fuera de `0 · (±∞)` y `(±∞) · 0`. -/
def TINT_DEF_00015_MulPartialDefined : TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → Prop
  | .finite r, .posInf => r ≠ 0
  | .finite r, .negInf => r ≠ 0
  | .posInf, .finite r => r ≠ 0
  | .negInf, .finite r => r ≠ 0
  | _, _ => True

/-- Producto parcial en `ℝ̄` fuera de `0 · (±∞)` y `(±∞) · 0`. -/
noncomputable def TINT_DEF_00015_mulPartial :
    TINT_DEF_00015_ExtReal → TINT_DEF_00015_ExtReal → Option TINT_DEF_00015_ExtReal
  | .finite r, .finite s => some (.finite (r * s))
  | .finite r, .posInf =>
      if r > 0 then some .posInf else if r < 0 then some .negInf else none
  | .posInf, .finite r =>
      if r > 0 then some .posInf else if r < 0 then some .negInf else none
  | .finite r, .negInf =>
      if r > 0 then some .negInf else if r < 0 then some .posInf else none
  | .negInf, .finite r =>
      if r > 0 then some .negInf else if r < 0 then some .posInf else none
  | .posInf, .posInf => some .posInf
  | .negInf, .negInf => some .posInf
  | .posInf, .negInf => some .negInf
  | .negInf, .posInf => some .negInf

/-! ### `TINT-CNV-00002` (§5.2.2): Convención `0 · (±∞) = 0` en medidas e integrales -/

/-- `TINT-CNV-00002`: Producto extendido sobre `ℝ̄` activando localmente
`0 · (±∞) = (±∞) · 0 := 0` exclusivamente para la aritmética de medidas e integrales. -/
noncomputable def TINT_CNV_00002_mulMeasure
    (x y : TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  match TINT_DEF_00015_mulPartial x y with
  | some z => z
  | none => .finite 0

@[simp] theorem TINT_CNV_00002_zero_mul_posInf :
    TINT_CNV_00002_mulMeasure (.finite 0) .posInf = .finite 0 := by
  simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]

@[simp] theorem TINT_CNV_00002_posInf_mul_zero :
    TINT_CNV_00002_mulMeasure .posInf (.finite 0) = .finite 0 := by
  simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]

@[simp] theorem TINT_CNV_00002_zero_mul_negInf :
    TINT_CNV_00002_mulMeasure (.finite 0) .negInf = .finite 0 := by
  simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]

@[simp] theorem TINT_CNV_00002_negInf_mul_zero :
    TINT_CNV_00002_mulMeasure .negInf (.finite 0) = .finite 0 := by
  simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]

/-! ### Semieje no negativo extendido `[0, +∞]` (`NNExtReal`) -/

/-- `TINT-DEF-00015`: Semieje extendido no negativo `[0, +∞]`. -/
inductive TINT_DEF_00015_NNExtReal : Type
  | finite (r : ℝ) (hr : 0 ≤ r) : TINT_DEF_00015_NNExtReal
  | posInf : TINT_DEF_00015_NNExtReal

namespace TINT_DEF_00015_NNExtReal

/-- Incrustación canónica `[0, +∞] ↪ ℝ̄`. -/
def toExtReal : TINT_DEF_00015_NNExtReal → TINT_DEF_00015_ExtReal
  | finite r _ => .finite r
  | posInf => .posInf

/-- Equivalencia canónica entre `NNExtReal` y `{x : ExtReal // 0 ≤ x}`. -/
def equivSubtype :
    TINT_DEF_00015_NNExtReal ≃ { x : TINT_DEF_00015_ExtReal // TINT_DEF_00015_ExtReal.finite 0 ≤ x } where
  toFun
    | finite r hr => ⟨.finite r, hr⟩
    | posInf => ⟨.posInf, trivial⟩
  invFun
    | ⟨.negInf, h⟩ => False.elim h
    | ⟨.finite r, hr⟩ => finite r hr
    | ⟨.posInf, _⟩ => posInf
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | negInf => exact False.elim hx
    | finite r => rfl
    | posInf => rfl

/-- Inmersión desde `ℝ` truncando valores negativos a `0`. -/
noncomputable def ofReal (r : ℝ) : TINT_DEF_00015_NNExtReal :=
  finite (max r 0) (le_max_right r 0)

@[simp] lemma ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ofReal r = finite r hr := by
  simp [ofReal, max_eq_left hr]

/-- Proyección a `ℝ` (enviando `+∞` a `0`). -/
def toReal : TINT_DEF_00015_NNExtReal → ℝ
  | finite r _ => r
  | posInf => 0

@[simp] lemma toReal_finite (r : ℝ) (hr : 0 ≤ r) : (finite r hr).toReal = r := rfl
@[simp] lemma toReal_posInf : posInf.toReal = 0 := rfl

lemma toReal_nonneg (x : TINT_DEF_00015_NNExtReal) : 0 ≤ x.toReal := by
  cases x with
  | finite r hr => exact hr
  | posInf => exact le_refl 0

lemma ext_finite {r s : ℝ} {hr : 0 ≤ r} {hs : 0 ≤ s} (h : r = s) :
    finite r hr = finite s hs := by
  subst h; rfl

def le : TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal → Prop
  | _, posInf => True
  | posInf, finite _ _ => False
  | finite r _, finite s _ => r ≤ s

def lt : TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal → Prop
  | finite _ _, posInf => True
  | posInf, _ => False
  | finite r _, finite s _ => r < s

instance : LE TINT_DEF_00015_NNExtReal := ⟨le⟩
instance : LT TINT_DEF_00015_NNExtReal := ⟨lt⟩
instance : Zero TINT_DEF_00015_NNExtReal := ⟨finite 0 (le_refl 0)⟩
instance : One TINT_DEF_00015_NNExtReal := ⟨finite 1 zero_le_one⟩

lemma zero_def : (0 : TINT_DEF_00015_NNExtReal) = finite 0 (le_refl 0) := rfl
lemma one_def : (1 : TINT_DEF_00015_NNExtReal) = finite 1 zero_le_one := rfl
@[simp] lemma le_posInf (x : TINT_DEF_00015_NNExtReal) : x ≤ posInf := by cases x <;> trivial
@[simp] lemma not_posInf_le_finite (r : ℝ) (hr : 0 ≤ r) : ¬ posInf ≤ finite r hr := not_false
@[simp] lemma zero_le (x : TINT_DEF_00015_NNExtReal) : (0 : TINT_DEF_00015_NNExtReal) ≤ x := by
  cases x with
  | finite r hr => exact hr
  | posInf => trivial
@[simp] lemma finite_le_finite {r s : ℝ} {hr : 0 ≤ r} {hs : 0 ≤ s} :
    finite r hr ≤ finite s hs ↔ r ≤ s := Iff.rfl
@[simp] lemma finite_lt_finite {r s : ℝ} {hr : 0 ≤ r} {hs : 0 ≤ s} :
    finite r hr < finite s hs ↔ r < s := Iff.rfl
@[simp] lemma finite_lt_posInf (r : ℝ) (hr : 0 ≤ r) : finite r hr < posInf := trivial
@[simp] lemma not_posInf_lt (x : TINT_DEF_00015_NNExtReal) : ¬ posInf < x := by
  cases x <;> exact not_false

noncomputable instance : LinearOrder TINT_DEF_00015_NNExtReal where
  le := le
  lt := lt
  le_refl x := by cases x with | finite r hr => exact le_refl r | posInf => trivial
  le_trans x y z hxy hyz := by
    cases x with
    | posInf =>
      cases y with
      | posInf => exact hyz
      | finite _ _ => exact False.elim hxy
    | finite rx hrx =>
      cases y with
      | posInf =>
        cases z with
        | posInf => trivial
        | finite _ _ => exact False.elim hyz
      | finite ry hry =>
        cases z with
        | posInf => trivial
        | finite rz hrz => exact le_trans (a := rx) (b := ry) (c := rz) hxy hyz
  le_antisymm x y hxy hyx := by
    cases x with
    | posInf =>
      cases y with
      | posInf => rfl
      | finite _ _ => exact False.elim hxy
    | finite rx hrx =>
      cases y with
      | posInf => exact False.elim hyx
      | finite ry hry => exact ext_finite (le_antisymm (a := rx) (b := ry) hxy hyx)
  le_total x y := by
    cases x with
    | posInf => exact Or.inr (le_posInf y)
    | finite rx hrx =>
      cases y with
      | posInf => exact Or.inl trivial
      | finite ry hry => exact le_total rx ry
  lt_iff_le_not_ge x y := by
    cases x with
    | posInf =>
      cases y with
      | posInf => exact ⟨False.elim, fun h => h.2 trivial⟩
      | finite _ _ => exact ⟨False.elim, fun h => False.elim h.1⟩
    | finite rx hrx =>
      cases y with
      | posInf => exact ⟨fun _ => ⟨trivial, not_false⟩, fun _ => trivial⟩
      | finite ry hry => exact lt_iff_le_not_ge (a := rx) (b := ry)
  toDecidableLE := Classical.decRel _

lemma lt_posInf_iff_exists_finite (x : TINT_DEF_00015_NNExtReal) :
    x < posInf ↔ ∃ (r : ℝ) (hr : 0 ≤ r), x = finite r hr := by
  cases x with
  | finite r hr => exact ⟨fun _ => ⟨r, hr, rfl⟩, fun _ => trivial⟩
  | posInf => simp [LT.lt, lt]

lemma ne_posInf_iff_lt_posInf {x : TINT_DEF_00015_NNExtReal} :
    x ≠ posInf ↔ x < posInf := by
  cases x with
  | finite r hr => simp [LT.lt, lt]
  | posInf => simp [LT.lt, lt]

/-- Suma total en `[0, +∞]`. -/
def add : TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal
  | finite r hr, finite s hs => finite (r + s) (add_nonneg hr hs)
  | _, posInf => posInf
  | posInf, _ => posInf

/-- Producto total en `[0, +∞]` incorporando `TINT-CNV-00002` (`0 · (+∞) = (+∞) · 0 = 0`). -/
noncomputable def mul :
    TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal
  | finite r hr, finite s hs => finite (r * s) (mul_nonneg hr hs)
  | finite r _, posInf => if r = 0 then 0 else posInf
  | posInf, finite r _ => if r = 0 then 0 else posInf
  | posInf, posInf => posInf

instance : Add TINT_DEF_00015_NNExtReal := ⟨add⟩
noncomputable instance : Mul TINT_DEF_00015_NNExtReal := ⟨mul⟩

@[simp] lemma finite_add_finite (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    finite r hr + finite s hs = finite (r + s) (add_nonneg hr hs) := rfl
@[simp] lemma add_posInf (x : TINT_DEF_00015_NNExtReal) : x + posInf = posInf := by
  cases x <;> rfl
@[simp] lemma posInf_add (x : TINT_DEF_00015_NNExtReal) : posInf + x = posInf := by
  cases x <;> rfl
@[simp] lemma finite_mul_finite (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    finite r hr * finite s hs = finite (r * s) (mul_nonneg hr hs) := rfl
@[simp] lemma finite_mul_posInf (r : ℝ) (hr : 0 ≤ r) :
    finite r hr * posInf = if r = 0 then 0 else posInf := rfl
@[simp] lemma posInf_mul_finite (r : ℝ) (hr : 0 ≤ r) :
    posInf * finite r hr = if r = 0 then 0 else posInf := rfl
@[simp] lemma posInf_mul_posInf : posInf * posInf = posInf := rfl

lemma zero_mul' (x : TINT_DEF_00015_NNExtReal) : (0 : TINT_DEF_00015_NNExtReal) * x = 0 := by
  cases x with
  | finite r hr => exact ext_finite (zero_mul r)
  | posInf => simp [HMul.hMul, Mul.mul, mul]

lemma mul_zero' (x : TINT_DEF_00015_NNExtReal) : x * (0 : TINT_DEF_00015_NNExtReal) = 0 := by
  cases x with
  | finite r hr => exact ext_finite (mul_zero r)
  | posInf => simp [HMul.hMul, Mul.mul, mul]

lemma add_comm' (x y : TINT_DEF_00015_NNExtReal) : x + y = y + x := by
  cases x <;> cases y <;> first | rfl | exact ext_finite (add_comm _ _)

lemma add_assoc' (x y z : TINT_DEF_00015_NNExtReal) : (x + y) + z = x + (y + z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact ext_finite (add_assoc _ _ _)

lemma zero_add' (x : TINT_DEF_00015_NNExtReal) : 0 + x = x := by
  cases x <;> first | rfl | exact ext_finite (zero_add _)

lemma add_zero' (x : TINT_DEF_00015_NNExtReal) : x + 0 = x := by
  cases x <;> first | rfl | exact ext_finite (add_zero _)

instance : AddCommMonoid TINT_DEF_00015_NNExtReal where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  nsmul := nsmulRec

lemma mul_comm' (x y : TINT_DEF_00015_NNExtReal) : x * y = y * x := by
  cases x <;> cases y <;> first | rfl | exact ext_finite (mul_comm _ _)

lemma mul_assoc' (x y z : TINT_DEF_00015_NNExtReal) : (x * y) * z = x * (y * z) := by
  cases x with
  | finite rx hrx =>
    cases y with
    | finite ry hry =>
      cases z with
      | finite rz hrz => exact ext_finite (mul_assoc rx ry rz)
      | posInf =>
        by_cases hx : rx = 0 <;> by_cases hy : ry = 0
        · subst hx; subst hy; simp [zero_def]
        · subst hx; simp [zero_def]
        · subst hy; simp [zero_def]
        · simp [hx, hy, mul_ne_zero hx hy]
    | posInf =>
      cases z with
      | finite rz hrz =>
        by_cases hx : rx = 0 <;> by_cases hz : rz = 0
        · subst hx; subst hz; simp [zero_def]
        · subst hx; simp [zero_def]
        · subst hz; simp [zero_def]
        · simp [hx, hz]
      | posInf =>
        by_cases hx : rx = 0
        · subst hx; simp [zero_def]
        · simp [hx]
  | posInf =>
    cases y with
    | finite ry hry =>
      cases z with
      | finite rz hrz =>
        by_cases hy : ry = 0 <;> by_cases hz : rz = 0
        · subst hy; subst hz; simp [zero_def]
        · subst hy; simp [zero_def]
        · subst hz; simp [zero_def]
        · simp [hy, hz, mul_ne_zero hy hz]
      | posInf =>
        by_cases hy : ry = 0
        · subst hy; simp [zero_def]
        · simp [hy]
    | posInf =>
      cases z with
      | finite rz hrz =>
        by_cases hz : rz = 0
        · subst hz; simp [zero_def]
        · simp [hz]
      | posInf => rfl

lemma one_mul' (x : TINT_DEF_00015_NNExtReal) : 1 * x = x := by
  cases x with
  | finite r hr => exact ext_finite (one_mul r)
  | posInf => rw [one_def, finite_mul_posInf]; simp

lemma mul_one' (x : TINT_DEF_00015_NNExtReal) : x * 1 = x := by
  rw [mul_comm', one_mul']

lemma left_distrib' (c a b : TINT_DEF_00015_NNExtReal) : c * (a + b) = c * a + c * b := by
  cases c with
  | finite rc hrc =>
    by_cases hc : rc = 0
    · subst hc
      have h0 : finite 0 hrc = 0 := rfl
      rw [h0, zero_mul', zero_mul', zero_mul', add_zero']
    · cases a with
      | finite ra hra =>
        cases b with
        | finite rb hrb => exact ext_finite (mul_add rc ra rb)
        | posInf => simp [hc]
      | posInf =>
        cases b with
        | finite rb hrb => simp [hc]
        | posInf => simp [hc]
  | posInf =>
    cases a with
    | finite ra hra =>
      cases b with
      | finite rb hrb =>
        by_cases ha : ra = 0 <;> by_cases hb : rb = 0
        · subst ha; subst hb; simp [zero_def]
        · subst ha; simp [hb, zero_def]
        · subst hb; simp [ha, zero_def]
        · have hne : ra + rb ≠ 0 := by linarith [lt_of_le_of_ne hra (Ne.symm ha)]
          simp [ha, hb, hne]
      | posInf =>
        by_cases ha : ra = 0 <;> simp [ha]
    | posInf =>
      cases b with
      | finite rb hrb =>
        by_cases hb : rb = 0 <;> simp [hb]
      | posInf => rfl

lemma right_distrib' (a b c : TINT_DEF_00015_NNExtReal) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

noncomputable instance : CommSemiring TINT_DEF_00015_NNExtReal where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  mul_comm := mul_comm'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib := left_distrib'
  right_distrib := right_distrib'

lemma add_le_add' {a a' b b' : TINT_DEF_00015_NNExtReal} (ha : a ≤ a') (hb : b ≤ b') :
    a + b ≤ a' + b' := by
  cases a with
  | posInf =>
    cases a' with
    | posInf => simp
    | finite _ _ => exact False.elim ha
  | finite ra hra =>
    cases a' with
    | posInf => simp
    | finite ra' hra' =>
      cases b with
      | posInf =>
        cases b' with
        | posInf => simp
        | finite _ _ => exact False.elim hb
      | finite rb hrb =>
        cases b' with
        | posInf => simp
        | finite rb' hrb' => exact add_le_add (a := ra) (b := ra') (c := rb) (d := rb') ha hb

lemma mul_le_mul' {a a' b b' : TINT_DEF_00015_NNExtReal} (ha : a ≤ a') (hb : b ≤ b') :
    a * b ≤ a' * b' := by
  cases a with
  | finite ra hra =>
    cases a' with
    | finite ra' hra' =>
      cases b with
      | finite rb hrb =>
        cases b' with
        | finite rb' hrb' => exact mul_le_mul (a := ra) (b := ra') (c := rb) (d := rb') ha hb hrb hra'
        | posInf =>
          by_cases h0 : ra' = 0
          · have hra0 : ra = 0 := le_antisymm (h0 ▸ ha) hra
            simp [h0, hra0, zero_def]
          · simp [h0]
      | posInf =>
        cases b' with
        | finite _ _ => exact False.elim hb
        | posInf =>
          by_cases ha0 : ra = 0
          · simp [ha0]
          · have ha'0 : ra' ≠ 0 := fun h => ha0 (le_antisymm (h ▸ ha) hra)
            simp [ha0, ha'0]
    | posInf =>
      cases b with
      | finite rb hrb =>
        cases b' with
        | finite rb' hrb' =>
          by_cases hb'0 : rb' = 0
          · have hrb0 : rb = 0 := le_antisymm (hb'0 ▸ hb) hrb
            simp [hb'0, hrb0, zero_def]
          · simp [hb'0]
        | posInf => simp
      | posInf =>
        cases b' with
        | finite _ _ => exact False.elim hb
        | posInf => simp
  | posInf =>
    cases a' with
    | finite _ _ => exact False.elim ha
    | posInf =>
      cases b with
      | finite rb hrb =>
        cases b' with
        | finite rb' hrb' =>
          by_cases hb0 : rb = 0
          · simp [hb0]
          · have hb'0 : rb' ≠ 0 := fun h => hb0 (le_antisymm (h ▸ hb) hrb)
            simp [hb0, hb'0]
        | posInf => simp
      | posInf =>
        cases b' with
        | finite _ _ => exact False.elim hb
        | posInf => exact le_refl _

lemma add_right_cancel_of_lt_posInf {a b c : TINT_DEF_00015_NNExtReal}
    (hc : c < posInf) (h : a + c = b + c) : a = b := by
  obtain ⟨rc, hrc, rfl⟩ := (lt_posInf_iff_exists_finite c).mp hc
  cases a with
  | finite ra hra =>
    cases b with
    | finite rb hrb =>
      simp only [finite_add_finite, finite.injEq] at h
      exact ext_finite (by linarith)
    | posInf => simp at h
  | posInf =>
    cases b with
    | finite rb hrb => simp at h
    | posInf => rfl

lemma le_add_right (a b : TINT_DEF_00015_NNExtReal) : a ≤ a + b := by
  simpa using add_le_add' (le_refl a) (zero_le b)

lemma le_add_left (a b : TINT_DEF_00015_NNExtReal) : b ≤ a + b := by
  rw [add_comm]; exact le_add_right b a

/-- Resta truncada en `[0, +∞]` (útil cuando el sustraendo es finito). -/
noncomputable def sub :
    TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal → TINT_DEF_00015_NNExtReal
  | posInf, finite _ _ => posInf
  | posInf, posInf => 0
  | finite _ _, posInf => 0
  | finite r _, finite s _ => ofReal (r - s)

lemma add_sub_cancel_of_le {a b : TINT_DEF_00015_NNExtReal} (hab : a ≤ b) (ha : a < posInf) :
    a + sub b a = b := by
  obtain ⟨ra, hra, rfl⟩ := (lt_posInf_iff_exists_finite a).mp ha
  cases b with
  | posInf => simp [sub]
  | finite rb hrb =>
    have hle : ra ≤ rb := hab
    have hd : 0 ≤ rb - ra := sub_nonneg.mpr hle
    simp only [sub, ofReal_of_nonneg hd, finite_add_finite]
    exact ext_finite (by ring)

lemma sum_finite {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, ofReal (f i)) = ofReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ofReal, zero_def]
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih hfs,
        ofReal_of_nonneg hfa, ofReal_of_nonneg hsum,
        ofReal_of_nonneg (add_nonneg hfa hsum), finite_add_finite]

lemma sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → TINT_DEF_00015_NNExtReal}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add' (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma sum_le_sum_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → TINT_DEF_00015_NNExtReal) : (∑ i ∈ s, f i) ≤ ∑ i ∈ t, f i := by
  classical
  rw [← Finset.sum_sdiff hst]
  exact le_add_left _ _

lemma single_le_sum {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (f : ι → TINT_DEF_00015_NNExtReal) : f i ≤ ∑ j ∈ s, f j := by
  simpa using sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hi) f

end TINT_DEF_00015_NNExtReal

/-! ### `TINT-PRO-00023` (§5.2.3): Completitud de orden de `ExtReal` y `NNExtReal` -/

open Classical in
open TINT_DEF_00015_ExtReal in
/-- Supremo en `ℝ̄`: definido para todo subconjunto `A ⊆ ℝ̄` (`sup ∅ = -∞`). -/
noncomputable def TINT_PRO_00023_extSup
    (A : Set TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  let R : Set ℝ := { r | finite r ∈ A }
  if posInf ∈ A then posInf
  else if R.Nonempty then
    if BddAbove R then finite (sSup R) else posInf
  else negInf

open TINT_DEF_00015_ExtReal in
/-- Ínfimo en `ℝ̄`: `inf A := -sup(-A)` (`inf ∅ = +∞`). -/
noncomputable def TINT_PRO_00023_extInf
    (A : Set TINT_DEF_00015_ExtReal) : TINT_DEF_00015_ExtReal :=
  -(TINT_PRO_00023_extSup { x | -x ∈ A })

open TINT_DEF_00015_ExtReal in
/-- `TINT-PRO-00023` (Parte 2a): `extSup A` es el único supremo de `A` en `ℝ̄`. -/
theorem TINT_PRO_00023_isLUB_extSup (A : Set TINT_DEF_00015_ExtReal) :
    IsLUB A (TINT_PRO_00023_extSup A) := by
  unfold TINT_PRO_00023_extSup
  dsimp only
  set R : Set ℝ := { r | finite r ∈ A }
  by_cases hpos : posInf ∈ A
  · rw [if_pos hpos]
    exact ⟨fun x _ => le_posInf x, fun u hu => hu hpos⟩
  · rw [if_neg hpos]
    by_cases hR : R.Nonempty
    · rw [if_pos hR]
      by_cases hba : BddAbove R
      · rw [if_pos hba]
        constructor
        · intro x hx
          cases x with
          | negInf => exact negInf_le _
          | finite r => exact le_csSup hba hx
          | posInf => exact False.elim (hpos hx)
        · intro u hu
          cases u with
          | posInf => exact le_posInf _
          | negInf =>
            obtain ⟨r, hr⟩ := hR
            exact False.elim (hu hr)
          | finite u =>
            exact csSup_le hR fun r hr => hu hr
      · rw [if_neg hba]
        constructor
        · intro x _; exact le_posInf x
        · intro u hu
          cases u with
          | posInf => exact le_refl _
          | negInf =>
            obtain ⟨r, hr⟩ := hR
            exact False.elim (hu hr)
          | finite u =>
            exfalso
            exact hba ⟨u, fun r hr => hu hr⟩
    · rw [if_neg hR]
      constructor
      · intro x hx
        cases x with
        | negInf => exact le_refl _
        | finite r => exact False.elim (hR ⟨r, hx⟩)
        | posInf => exact False.elim (hpos hx)
      · intro u _; exact negInf_le u

open TINT_DEF_00015_ExtReal in
/-- `TINT-PRO-00023` (Parte 2b): `extInf A` es el único ínfimo de `A` en `ℝ̄`, con
`extSup ∅ = -∞` y `extInf ∅ = +∞`. -/
theorem TINT_PRO_00023_isGLB_extInf (A : Set TINT_DEF_00015_ExtReal) :
    IsGLB A (TINT_PRO_00023_extInf A) := by
  have hlub := TINT_PRO_00023_isLUB_extSup { x | -x ∈ A }
  constructor
  · intro x hx
    have hmem : -x ∈ { y | -y ∈ A } := by simpa [neg_neg] using hx
    have hle : -x ≤ TINT_PRO_00023_extSup { y | -y ∈ A } := hlub.1 hmem
    unfold TINT_PRO_00023_extInf
    rw [← neg_le_neg_iff, neg_neg]
    exact hle
  · intro l hl
    unfold TINT_PRO_00023_extInf
    rw [← neg_le_neg_iff, neg_neg]
    refine hlub.2 fun y hy => ?_
    have hle : l ≤ -y := hl hy
    rwa [← neg_le_neg_iff, neg_neg] at hle

theorem TINT_PRO_00023_extSup_empty :
    TINT_PRO_00023_extSup ∅ = TINT_DEF_00015_ExtReal.negInf := by
  simp [TINT_PRO_00023_extSup]

theorem TINT_PRO_00023_extInf_empty :
    TINT_PRO_00023_extInf ∅ = TINT_DEF_00015_ExtReal.posInf := by
  simp [TINT_PRO_00023_extInf, TINT_PRO_00023_extSup]

/-! #### Supremo e ínfimo en `[0, +∞]` (`NNExtReal`) -/

open Classical in
open TINT_DEF_00015_NNExtReal in
/-- Supremo en `[0, +∞]` (`nnSup ∅ = 0`). -/
noncomputable def TINT_PRO_00023_nnSup
    (A : Set TINT_DEF_00015_NNExtReal) : TINT_DEF_00015_NNExtReal :=
  let R : Set ℝ := { r | ∃ hr : 0 ≤ r, finite r hr ∈ A }
  if posInf ∈ A then posInf
  else if hR : R.Nonempty then
    if hba : BddAbove R then
      finite (sSup R) (by
        obtain ⟨r, hr, _⟩ := hR
        exact le_trans hr (le_csSup hba ⟨hr, ‹_›⟩))
    else posInf
  else 0

open Classical in
open TINT_DEF_00015_NNExtReal in
/-- Ínfimo en `[0, +∞]` (`nnInf ∅ = +∞`). -/
noncomputable def TINT_PRO_00023_nnInf
    (A : Set TINT_DEF_00015_NNExtReal) : TINT_DEF_00015_NNExtReal :=
  let R : Set ℝ := { r | ∃ hr : 0 ≤ r, finite r hr ∈ A }
  if hR : R.Nonempty then
    finite (sInf R) (le_csInf hR fun _ ⟨hr, _⟩ => hr)
  else posInf

namespace TINT_DEF_00015_NNExtReal

theorem isLUB_nnSup (A : Set TINT_DEF_00015_NNExtReal) :
    IsLUB A (TINT_PRO_00023_nnSup A) := by
  unfold TINT_PRO_00023_nnSup
  dsimp only
  set R : Set ℝ := { r | ∃ hr : 0 ≤ r, finite r hr ∈ A }
  by_cases hpos : posInf ∈ A
  · rw [if_pos hpos]
    exact ⟨fun x _ => le_posInf x, fun u hu => hu hpos⟩
  · rw [if_neg hpos]
    by_cases hR : R.Nonempty
    · rw [dif_pos hR]
      by_cases hba : BddAbove R
      · rw [dif_pos hba]
        constructor
        · intro x hx
          cases x with
          | finite r hr => exact le_csSup hba ⟨hr, hx⟩
          | posInf => exact False.elim (hpos hx)
        · intro u hu
          cases u with
          | posInf => exact le_posInf _
          | finite u _ => exact csSup_le hR fun r ⟨hr, hmem⟩ => hu hmem
      · rw [dif_neg hba]
        constructor
        · intro x _; exact le_posInf x
        · intro u hu
          cases u with
          | posInf => exact le_refl _
          | finite u _ =>
            exfalso
            exact hba ⟨u, fun r ⟨hr, hmem⟩ => hu hmem⟩
    · rw [dif_neg hR]
      constructor
      · intro x hx
        cases x with
        | finite r hr => exact False.elim (hR ⟨r, hr, hx⟩)
        | posInf => exact False.elim (hpos hx)
      · intro u _; exact zero_le u

theorem isGLB_nnInf (A : Set TINT_DEF_00015_NNExtReal) :
    IsGLB A (TINT_PRO_00023_nnInf A) := by
  unfold TINT_PRO_00023_nnInf
  dsimp only
  set R : Set ℝ := { r | ∃ hr : 0 ≤ r, finite r hr ∈ A }
  by_cases hR : R.Nonempty
  · rw [dif_pos hR]
    have hbb : BddBelow R := ⟨0, fun _ ⟨hr, _⟩ => hr⟩
    constructor
    · intro x hx
      cases x with
      | posInf => exact le_posInf _
      | finite r hr => exact csInf_le hbb ⟨hr, hx⟩
    · intro l hl
      cases l with
      | finite l _ => exact le_csInf hR fun r ⟨hr, hmem⟩ => hl hmem
      | posInf =>
        obtain ⟨r, hr, hmem⟩ := hR
        exact False.elim (hl hmem)
  · rw [dif_neg hR]
    constructor
    · intro x hx
      cases x with
      | posInf => exact le_refl _
      | finite r hr => exact False.elim (hR ⟨r, hr, hx⟩)
    · intro l _; exact le_posInf l

lemma le_nnSup {A : Set TINT_DEF_00015_NNExtReal} {x : TINT_DEF_00015_NNExtReal} (hx : x ∈ A) :
    x ≤ TINT_PRO_00023_nnSup A := (isLUB_nnSup A).1 hx

lemma nnSup_le {A : Set TINT_DEF_00015_NNExtReal} {u : TINT_DEF_00015_NNExtReal}
    (hu : ∀ x ∈ A, x ≤ u) : TINT_PRO_00023_nnSup A ≤ u := (isLUB_nnSup A).2 hu

lemma nnInf_le {A : Set TINT_DEF_00015_NNExtReal} {x : TINT_DEF_00015_NNExtReal} (hx : x ∈ A) :
    TINT_PRO_00023_nnInf A ≤ x := (isGLB_nnInf A).1 hx

lemma le_nnInf {A : Set TINT_DEF_00015_NNExtReal} {l : TINT_DEF_00015_NNExtReal}
    (hl : ∀ x ∈ A, l ≤ x) : l ≤ TINT_PRO_00023_nnInf A := (isGLB_nnInf A).2 hl

lemma nnSup_mono {A B : Set TINT_DEF_00015_NNExtReal} (hAB : A ⊆ B) :
    TINT_PRO_00023_nnSup A ≤ TINT_PRO_00023_nnSup B :=
  nnSup_le fun _ hx => le_nnSup (hAB hx)

lemma nnInf_mono {A B : Set TINT_DEF_00015_NNExtReal} (hAB : A ⊆ B) :
    TINT_PRO_00023_nnInf B ≤ TINT_PRO_00023_nnInf A :=
  le_nnInf fun _ hx => nnInf_le (hAB hx)

lemma exists_lt_of_lt_nnSup {A : Set TINT_DEF_00015_NNExtReal} {y : TINT_DEF_00015_NNExtReal}
    (hy : y < TINT_PRO_00023_nnSup A) : ∃ x ∈ A, y < x := by
  by_contra h
  push Not at h
  exact not_le_of_gt hy (nnSup_le h)

lemma exists_lt_of_nnInf_lt {A : Set TINT_DEF_00015_NNExtReal} {y : TINT_DEF_00015_NNExtReal}
    (hy : TINT_PRO_00023_nnInf A < y) : ∃ x ∈ A, x < y := by
  by_contra h
  push Not at h
  exact not_le_of_gt hy (le_nnInf h)

end TINT_DEF_00015_NNExtReal

open TINT_DEF_00015_NNExtReal in
/-- `TINT-PRO-00023` (Parte 3 — traslación de supremos):
Para todo `A ⊆ [0, +∞]` no vacío y todo `c ∈ [0, +∞]`,
`(sup A) + c = sup { a + c | a ∈ A }`. -/
theorem TINT_PRO_00023_nnSup_add_const
    {A : Set TINT_DEF_00015_NNExtReal} (hA : A.Nonempty) (c : TINT_DEF_00015_NNExtReal) :
    TINT_PRO_00023_nnSup A + c = TINT_PRO_00023_nnSup { x | ∃ a ∈ A, x = a + c } := by
  cases c with
  | posInf =>
    rw [add_posInf]
    obtain ⟨a, ha⟩ := hA
    exact le_antisymm (le_nnSup ⟨a, ha, by simp⟩) (le_posInf _)
  | finite rc hrc =>
    refine le_antisymm ?_ ?_
    · set S := TINT_PRO_00023_nnSup { x | ∃ a ∈ A, x = a + finite rc hrc }
      cases hS : S with
      | posInf => exact le_posInf _
      | finite u hu =>
        have hle : TINT_PRO_00023_nnSup A ≤ ofReal (u - rc) := by
          refine nnSup_le fun a ha => ?_
          have hmem : a + finite rc hrc ≤ finite u hu := by
            rw [← hS]; exact le_nnSup ⟨a, ha, rfl⟩
          cases a with
          | posInf => simp at hmem
          | finite ra hra =>
            have h1 : ra + rc ≤ u := hmem
            have hsub : 0 ≤ u - rc := by linarith
            rw [ofReal_of_nonneg hsub]
            show ra ≤ u - rc; linarith
        have hrc_le_u : rc ≤ u := by
          obtain ⟨a, ha⟩ := hA
          have hmem : a + finite rc hrc ≤ finite u hu := by
            rw [← hS]; exact le_nnSup ⟨a, ha, rfl⟩
          cases a with
          | posInf => simp at hmem
          | finite ra hra =>
            have h1 : ra + rc ≤ u := hmem
            linarith
        have hsub : 0 ≤ u - rc := sub_nonneg.mpr hrc_le_u
        calc TINT_PRO_00023_nnSup A + finite rc hrc
            ≤ ofReal (u - rc) + finite rc hrc := add_le_add' hle (le_refl _)
          _ = finite u hu := by
              rw [ofReal_of_nonneg hsub, finite_add_finite]
              exact ext_finite (by ring)
    · refine nnSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact add_le_add' (le_nnSup ha) (le_refl _)

open TINT_DEF_00015_NNExtReal in
/-- `TINT-PRO-00023` (Parte 3 — leyes algebraicas y cancelación finita en `[0, +∞]`). -/
theorem TINT_PRO_00023_arithmetic_laws (a b c a' b' : TINT_DEF_00015_NNExtReal) :
    (a + b = b + a) ∧
    ((a + b) + c = a + (b + c)) ∧
    (a * b = b * a) ∧
    ((a * b) * c = a * (b * c)) ∧
    (c * (a + b) = c * a + c * b) ∧
    (a ≤ a' → b ≤ b' → a + b ≤ a' + b' ∧ a * b ≤ a' * b') ∧
    (c < posInf → a + c = b + c → a = b) :=
  ⟨add_comm a b, add_assoc a b c, mul_comm a b, mul_assoc a b c, left_distrib c a b,
   fun ha hb => ⟨add_le_add' ha hb, mul_le_mul' ha hb⟩,
   fun hc h => add_right_cancel_of_lt_posInf hc h⟩

open TINT_DEF_00015_NNExtReal in
/-- `TINT-PRO-00023` (Parte 4): Límites monótonos en `[0, +∞]`.
Si `(x_n)` es no decreciente y acotada por `M ∈ ℝ`, entonces `sup_n x_n` es finito y
coincide con el límite real de `(x_n)`. -/
theorem TINT_PRO_00023_monotone_limit (x : ℕ → TINT_DEF_00015_NNExtReal) (hx : Monotone x) :
    (∀ M : ℝ, (∀ n, x n ≤ ofReal M) →
      ∃ L : ℝ, ∃ hL : 0 ≤ L,
        TINT_PRO_00023_nnSup (Set.range x) = finite L hL ∧
        Filter.Tendsto (fun n => (x n).toReal) Filter.atTop (nhds L)) ∧
    ((∀ M : ℝ, ∃ n, ofReal M < x n) → TINT_PRO_00023_nnSup (Set.range x) = posInf) := by
  constructor
  · intro M hM
    have hfin : ∀ n, x n < posInf := fun n =>
      lt_of_le_of_lt (hM n) (finite_lt_posInf _ _)
    have hre_mono : Monotone (fun n => (x n).toReal) := by
      intro m n hmn
      dsimp only
      have hle := hx hmn
      obtain ⟨rm, hrm, hm⟩ := (lt_posInf_iff_exists_finite (x m)).mp (hfin m)
      obtain ⟨rn, hrn, hn⟩ := (lt_posInf_iff_exists_finite (x n)).mp (hfin n)
      rw [hm, hn] at hle ⊢
      exact hle
    have hre_bdd : BddAbove (Set.range fun n => (x n).toReal) := by
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hle := hM n
      obtain ⟨rn, hrn, hn⟩ := (lt_posInf_iff_exists_finite (x n)).mp (hfin n)
      rw [hn] at hle ⊢
      exact hle
    let L : ℝ := sSup (Set.range fun n => (x n).toReal)
    have hL : 0 ≤ L := le_trans (toReal_nonneg (x 0)) (le_csSup hre_bdd ⟨0, rfl⟩)
    refine ⟨L, hL, ?_, tendsto_atTop_ciSup hre_mono hre_bdd⟩
    refine le_antisymm ?_ ?_
    · refine nnSup_le ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨rn, hrn, hn⟩ := (lt_posInf_iff_exists_finite (x n)).mp (hfin n)
      rw [hn]
      exact le_csSup hre_bdd ⟨n, by dsimp only; rw [hn]; rfl⟩
    · have hleL : TINT_PRO_00023_nnSup (Set.range x) ≤ ofReal M :=
        nnSup_le (by rintro _ ⟨n, rfl⟩; exact hM n)
      obtain ⟨S, hS, hSeq⟩ :=
        (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt hleL (finite_lt_posInf _ _))
      rw [hSeq]
      show L ≤ S
      refine csSup_le ⟨(x 0).toReal, 0, rfl⟩ ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hle : x n ≤ finite S hS := hSeq ▸ le_nnSup ⟨n, rfl⟩
      obtain ⟨rn, hrn, hn⟩ := (lt_posInf_iff_exists_finite (x n)).mp (hfin n)
      rw [hn] at hle ⊢
      exact hle
  · intro hunb
    refine le_antisymm (le_posInf _) ?_
    by_contra hlt
    have hlt' : TINT_PRO_00023_nnSup (Set.range x) < posInf := lt_of_not_ge hlt
    obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt'
    obtain ⟨n, hn⟩ := hunb S
    have h1 : ofReal S < x n := hn
    rw [ofReal_of_nonneg hS] at h1
    have h2 : x n ≤ finite S hS := hSeq ▸ le_nnSup ⟨n, rfl⟩
    exact not_lt_of_ge h2 h1

/-! ### `TINT-DEF-00016` (§5.2.4): Series de términos en `[0, +∞]` -/

/-- Sumas parciales finitas `S_N := ∑_{n=0}^N a_n` en `[0, +∞]`. -/
def TINT_DEF_00016_partialSum (a : ℕ → TINT_DEF_00015_NNExtReal) (N : ℕ) :
    TINT_DEF_00015_NNExtReal :=
  ∑ n ∈ Finset.range (N + 1), a n

/-- `TINT-DEF-00016`: Suma de una serie en `[0, +∞]`:
`∑_{n=0}^∞ a_n := sup_{N ∈ ℕ} ∑_{n=0}^N a_n`. -/
noncomputable def TINT_DEF_00016_extSeries (a : ℕ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00015_NNExtReal :=
  TINT_PRO_00023_nnSup (Set.range (TINT_DEF_00016_partialSum a))

lemma TINT_DEF_00016_partialSum_mono (a : ℕ → TINT_DEF_00015_NNExtReal) :
    Monotone (TINT_DEF_00016_partialSum a) := by
  intro m n hmn
  exact TINT_DEF_00015_NNExtReal.sum_le_sum_of_subset
    (Finset.range_mono (Nat.succ_le_succ hmn)) a

lemma TINT_DEF_00016_partialSum_le_extSeries (a : ℕ → TINT_DEF_00015_NNExtReal) (N : ℕ) :
    TINT_DEF_00016_partialSum a N ≤ TINT_DEF_00016_extSeries a :=
  TINT_DEF_00015_NNExtReal.le_nnSup ⟨N, rfl⟩

lemma TINT_DEF_00016_term_le_extSeries (a : ℕ → TINT_DEF_00015_NNExtReal) (n : ℕ) :
    a n ≤ TINT_DEF_00016_extSeries a :=
  le_trans (TINT_DEF_00015_NNExtReal.single_le_sum (Finset.mem_range.mpr (Nat.lt_succ_self n)) a)
    (TINT_DEF_00016_partialSum_le_extSeries a n)

lemma TINT_DEF_00016_extSeries_zero :
    TINT_DEF_00016_extSeries (fun _ => 0) = 0 := by
  refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
  refine TINT_DEF_00015_NNExtReal.nnSup_le ?_
  rintro _ ⟨N, rfl⟩
  simp [TINT_DEF_00016_partialSum]

/-! ### `TINT-THM-00022` (§5.2.5): Linealidad, reordenación y teorema de Tonelli discreto -/

open TINT_DEF_00015_NNExtReal in
/-- `TINT-THM-00022` (Parte 1): Caracterización de una serie en `[0, +∞]` como supremo de
sumas sobre todos los subconjuntos finitos `F ⊆ ℕ`. -/
theorem TINT_THM_00022_extSeries_eq_sSup_finset (a : ℕ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00016_extSeries a =
      TINT_PRO_00023_nnSup { s | ∃ F : Finset ℕ, s = ∑ n ∈ F, a n } := by
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨N, rfl⟩
    exact le_nnSup ⟨Finset.range (N + 1), rfl⟩
  · refine nnSup_le ?_
    rintro _ ⟨F, rfl⟩
    by_cases hF : F.Nonempty
    · let N := F.max' hF
      have hsub : F ⊆ Finset.range (N + 1) := by
        intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F n hn))
      exact le_trans (sum_le_sum_of_subset hsub a) (TINT_DEF_00016_partialSum_le_extSeries a N)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
      exact zero_le _

open TINT_DEF_00015_NNExtReal in
lemma finset_sum_le_extSeries (a : ℕ → TINT_DEF_00015_NNExtReal) (F : Finset ℕ) :
    (∑ n ∈ F, a n) ≤ TINT_DEF_00016_extSeries a := by
  rw [TINT_THM_00022_extSeries_eq_sSup_finset]
  exact le_nnSup ⟨F, rfl⟩

open TINT_DEF_00015_NNExtReal in
/-- `TINT-THM-00022` (Parte 2a): Monotonía de series en `[0, +∞]`. -/
theorem TINT_THM_00022_mono {a b : ℕ → TINT_DEF_00015_NNExtReal} (hab : ∀ n, a n ≤ b n) :
    TINT_DEF_00016_extSeries a ≤ TINT_DEF_00016_extSeries b := by
  refine nnSup_le ?_
  rintro _ ⟨N, rfl⟩
  exact le_trans (sum_le_sum _ fun n _ => hab n) (TINT_DEF_00016_partialSum_le_extSeries b N)

open TINT_DEF_00015_NNExtReal in
/-- `TINT-THM-00022` (Parte 2b): Aditividad de series en `[0, +∞]`. -/
theorem TINT_THM_00022_add (a b : ℕ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00016_extSeries (fun n => a n + b n) =
      TINT_DEF_00016_extSeries a + TINT_DEF_00016_extSeries b := by
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨N, rfl⟩
    unfold TINT_DEF_00016_partialSum
    rw [Finset.sum_add_distrib]
    exact add_le_add' (TINT_DEF_00016_partialSum_le_extSeries a N)
      (TINT_DEF_00016_partialSum_le_extSeries b N)
  · have hpair : ∀ M N : ℕ,
        TINT_DEF_00016_partialSum a M + TINT_DEF_00016_partialSum b N ≤
          TINT_DEF_00016_extSeries (fun n => a n + b n) := fun M N => by
      let K := max M N
      have h1 := TINT_DEF_00016_partialSum_mono a (le_max_left M N)
      have h2 := TINT_DEF_00016_partialSum_mono b (le_max_right M N)
      calc TINT_DEF_00016_partialSum a M + TINT_DEF_00016_partialSum b N
          ≤ TINT_DEF_00016_partialSum a K + TINT_DEF_00016_partialSum b K := add_le_add' h1 h2
        _ = TINT_DEF_00016_partialSum (fun n => a n + b n) K := by
            simp [TINT_DEF_00016_partialSum, Finset.sum_add_distrib]
        _ ≤ TINT_DEF_00016_extSeries (fun n => a n + b n) :=
            TINT_DEF_00016_partialSum_le_extSeries _ K
    have hleft : ∀ N : ℕ,
        TINT_DEF_00016_extSeries a + TINT_DEF_00016_partialSum b N ≤
          TINT_DEF_00016_extSeries (fun n => a n + b n) := fun N => by
      have hneA : (Set.range (TINT_DEF_00016_partialSum a)).Nonempty := ⟨_, 0, rfl⟩
      rw [TINT_DEF_00016_extSeries, TINT_PRO_00023_nnSup_add_const hneA]
      refine nnSup_le ?_
      rintro _ ⟨_, ⟨M, rfl⟩, rfl⟩
      exact hpair M N
    have hneB : (Set.range (TINT_DEF_00016_partialSum b)).Nonempty := ⟨_, 0, rfl⟩
    rw [add_comm, TINT_DEF_00016_extSeries, TINT_PRO_00023_nnSup_add_const hneB]
    refine nnSup_le ?_
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    rw [add_comm]
    exact hleft N

open TINT_DEF_00015_NNExtReal in
/-- `TINT-THM-00022` (Parte 2c): Homogeneidad positiva en `[0, +∞]` (incluyendo `c = 0` y
`c = +∞` bajo la Convención 5.2.2). -/
theorem TINT_THM_00022_mul_const (c : TINT_DEF_00015_NNExtReal)
    (a : ℕ → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00016_extSeries (fun n => c * a n) = c * TINT_DEF_00016_extSeries a := by
  cases c with
  | posInf =>
    by_cases hall : ∀ n, a n = 0
    · have ha0 : a = fun _ => 0 := funext hall
      rw [ha0]
      have h1 : (fun _ : ℕ => posInf * (0 : TINT_DEF_00015_NNExtReal)) = fun _ => 0 :=
        funext fun _ => mul_zero posInf
      rw [h1, TINT_DEF_00016_extSeries_zero, mul_zero]
    · push Not at hall
      obtain ⟨n₀, hn₀⟩ := hall
      have hterm : posInf * a n₀ = posInf := by
        cases h : a n₀ with
        | posInf => rfl
        | finite r hr =>
          have hr0 : r ≠ 0 := fun hr0 => hn₀ (by rw [h]; exact ext_finite hr0)
          simp [hr0]
      have hlhs : TINT_DEF_00016_extSeries (fun n => posInf * a n) = posInf := by
        have h1 := TINT_DEF_00016_term_le_extSeries (fun n => posInf * a n) n₀
        rw [hterm] at h1
        exact le_antisymm (le_posInf _) h1
      have hne0 : TINT_DEF_00016_extSeries a ≠ 0 := by
        intro h0
        have hle := TINT_DEF_00016_term_le_extSeries a n₀
        rw [h0] at hle
        exact hn₀ (le_antisymm hle (zero_le _))
      have hrhs : posInf * TINT_DEF_00016_extSeries a = posInf := by
        cases h : TINT_DEF_00016_extSeries a with
        | posInf => rfl
        | finite r hr =>
          have hr0 : r ≠ 0 := fun hr0 => hne0 (by rw [h]; exact ext_finite hr0)
          simp [HMul.hMul, Mul.mul, mul, hr0]
      rw [hlhs, hrhs]
  | finite rc hrc =>
    by_cases hc : rc = 0
    · subst hc
      have h0 : finite 0 hrc = 0 := rfl
      rw [h0, zero_mul]
      simpa using TINT_DEF_00016_extSeries_zero
    · have hrc_pos : 0 < rc := lt_of_le_of_ne hrc (Ne.symm hc)
      refine le_antisymm ?_ ?_
      · refine nnSup_le ?_
        rintro _ ⟨N, rfl⟩
        unfold TINT_DEF_00016_partialSum
        rw [← Finset.mul_sum]
        exact mul_le_mul' (le_refl _) (TINT_DEF_00016_partialSum_le_extSeries a N)
      · set S := TINT_DEF_00016_extSeries (fun n => finite rc hrc * a n)
        cases hS : S with
        | posInf => exact le_posInf _
        | finite u hu =>
          have hbound : TINT_DEF_00016_extSeries a ≤ finite (u / rc) (div_nonneg hu hrc) := by
            refine nnSup_le ?_
            rintro _ ⟨N, rfl⟩
            have hle : finite rc hrc * TINT_DEF_00016_partialSum a N ≤ finite u hu := by
              rw [← hS]
              have hEq : finite rc hrc * TINT_DEF_00016_partialSum a N =
                  TINT_DEF_00016_partialSum (fun n => finite rc hrc * a n) N := by
                simp [TINT_DEF_00016_partialSum, Finset.mul_sum]
              rw [hEq]
              exact TINT_DEF_00016_partialSum_le_extSeries _ N
            cases hp : TINT_DEF_00016_partialSum a N with
            | posInf =>
              rw [hp] at hle
              simp [HMul.hMul, Mul.mul, mul, hc] at hle
            | finite s hs =>
              rw [hp] at hle
              have h1 : rc * s ≤ u := hle
              show s ≤ u / rc
              exact (le_div_iff₀' hrc_pos).mpr h1
          calc finite rc hrc * TINT_DEF_00016_extSeries a
              ≤ finite rc hrc * finite (u / rc) (div_nonneg hu hrc) :=
                  mul_le_mul' (le_refl _) hbound
            _ = finite u hu := ext_finite (mul_div_cancel₀ u hc)

open TINT_DEF_00015_NNExtReal in
/-- `TINT-THM-00022` (Parte 3): Invariancia por reordenación para toda biyección `π : ℕ ≃ ℕ`. -/
theorem TINT_THM_00022_rearrangement (a : ℕ → TINT_DEF_00015_NNExtReal) (π : ℕ ≃ ℕ) :
    TINT_DEF_00016_extSeries (fun n => a (π n)) = TINT_DEF_00016_extSeries a := by
  rw [TINT_THM_00022_extSeries_eq_sSup_finset, TINT_THM_00022_extSeries_eq_sSup_finset]
  congr 1
  ext s
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.map π.toEmbedding, ?_⟩
    simp [Finset.sum_map]
  · rintro ⟨G, rfl⟩
    refine ⟨G.map π.symm.toEmbedding, ?_⟩
    simp [Finset.sum_map]

/-- Número triangular `T_s = s (s + 1) / 2` (Proposición 1.2.1, `TINT-PRO-00001`). -/
def TINT_THM_00022_triNum (s : ℕ) : ℕ := s * (s + 1) / 2

lemma TINT_THM_00022_triNum_eq_sum_naturals (s : ℕ) :
    (TINT_THM_00022_triNum s : ℝ) = ∑ k ∈ Finset.Icc 1 s, (k : ℝ) := by
  rw [TINT_PRO_00001_sum_naturals s]
  have h2 : 2 * TINT_THM_00022_triNum s = s * (s + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
  have h2r : (2 : ℝ) * (TINT_THM_00022_triNum s : ℝ) = (s : ℝ) * ((s : ℝ) + 1) := by
    exact_mod_cast h2
  linarith

lemma triNum_zero : TINT_THM_00022_triNum 0 = 0 := rfl

lemma triNum_succ (s : ℕ) :
    TINT_THM_00022_triNum (s + 1) = TINT_THM_00022_triNum s + (s + 1) := by
  have h1 : 2 * TINT_THM_00022_triNum s = s * (s + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
  have h2 : 2 * TINT_THM_00022_triNum (s + 1) = (s + 1) * (s + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (s + 1)).two_dvd
  have h3 : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
  omega

lemma triNum_ge (s : ℕ) : s ≤ TINT_THM_00022_triNum s := by
  induction s with
  | zero => exact le_refl 0
  | succ s ih =>
    rw [triNum_succ]
    omega

lemma triNum_strictMono : StrictMono TINT_THM_00022_triNum := by
  refine strictMono_nat_of_lt_succ fun s => ?_
  rw [triNum_succ]
  omega

/-- `TINT-THM-00022` (Parte 4 — biyección triangular de Cantor):
`κ(i, j) := T_{i + j} + j`. -/
def TINT_THM_00022_cantorPair (p : ℕ × ℕ) : ℕ :=
  TINT_THM_00022_triNum (p.1 + p.2) + p.2

/-- Prueba constructiva (sin elección, vía principio de buen orden) de que `κ` es biyectiva. -/
theorem TINT_THM_00022_cantorPair_bijective : Function.Bijective TINT_THM_00022_cantorPair := by
  constructor
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    unfold TINT_THM_00022_cantorPair at h
    dsimp only at h
    set s₁ := i₁ + j₁
    set s₂ := i₂ + j₂
    have hb₁ : TINT_THM_00022_triNum s₁ ≤ TINT_THM_00022_triNum s₁ + j₁ ∧
        TINT_THM_00022_triNum s₁ + j₁ < TINT_THM_00022_triNum (s₁ + 1) := by
      rw [triNum_succ]; omega
    have hb₂ : TINT_THM_00022_triNum s₂ ≤ TINT_THM_00022_triNum s₂ + j₂ ∧
        TINT_THM_00022_triNum s₂ + j₂ < TINT_THM_00022_triNum (s₂ + 1) := by
      rw [triNum_succ]; omega
    have hs : s₁ = s₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : TINT_THM_00022_triNum (s₁ + 1) ≤ TINT_THM_00022_triNum s₂ :=
          triNum_strictMono.monotone (Nat.succ_le_of_lt hlt)
        omega
      · have hstep : TINT_THM_00022_triNum (s₂ + 1) ≤ TINT_THM_00022_triNum s₁ :=
          triNum_strictMono.monotone (Nat.succ_le_of_lt hgt)
        omega
    have hj : j₁ = j₂ := by rw [hs] at h; omega
    have hi : i₁ = i₂ := by omega
    exact Prod.ext hi hj
  · intro k
    have hex : ∃ m : ℕ, k < TINT_THM_00022_triNum (m + 1) := by
      refine ⟨k, ?_⟩
      have h1 := triNum_ge k
      rw [triNum_succ]
      omega
    classical
    let s := Nat.find hex
    have hs_lt : k < TINT_THM_00022_triNum (s + 1) := Nat.find_spec hex
    have hs_le : TINT_THM_00022_triNum s ≤ k := by
      cases hs0 : s with
      | zero => rw [triNum_zero]; exact Nat.zero_le k
      | succ t =>
        have hnot : ¬ k < TINT_THM_00022_triNum (t + 1) :=
          Nat.find_min hex (by omega : t < s)
        omega
    let j := k - TINT_THM_00022_triNum s
    have hj_le : j ≤ s := by
      rw [triNum_succ] at hs_lt
      omega
    let i := s - j
    refine ⟨(i, j), ?_⟩
    unfold TINT_THM_00022_cantorPair
    dsimp only
    have hij : i + j = s := Nat.sub_add_cancel hj_le
    rw [hij]
    exact Nat.add_sub_of_le hs_le

/-- Equivalencia canónica `(ℕ × ℕ) ≃ ℕ` inducida por la biyección triangular de Cantor. -/
noncomputable def TINT_THM_00022_cantorEquiv : (ℕ × ℕ) ≃ ℕ :=
  Equiv.ofBijective TINT_THM_00022_cantorPair TINT_THM_00022_cantorPair_bijective

open TINT_DEF_00015_NNExtReal in
/-- Suma finita de series en `[0, +∞]` (inducción sobre `TINT_THM_00022_add`). -/
theorem TINT_THM_00022_finset_sum_extSeries {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → TINT_DEF_00015_NNExtReal) :
    (∑ i ∈ s, TINT_DEF_00016_extSeries (a i)) =
      TINT_DEF_00016_extSeries (fun j => ∑ i ∈ s, a i j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using TINT_DEF_00016_extSeries_zero.symm
  | insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀, ih, ← TINT_THM_00022_add]
    congr 1
    ext j
    rw [Finset.sum_insert hi₀]

open TINT_DEF_00015_NNExtReal in
/-- `TINT-THM-00022` (Parte 4 — Teorema de Tonelli discreto):
Para toda doble sucesión `(a_{i, j})` en `[0, +∞]` y toda biyección `φ : ℕ ≃ ℕ × ℕ`,
`∑_i ∑_j a_{i,j} = ∑_j ∑_i a_{i,j} = ∑_k a_{φ(k)}`. -/
theorem TINT_THM_00022_discrete_tonelli (a : ℕ → ℕ → TINT_DEF_00015_NNExtReal)
    (φ : ℕ ≃ ℕ × ℕ) :
    TINT_DEF_00016_extSeries (fun i => TINT_DEF_00016_extSeries (fun j => a i j)) =
      TINT_DEF_00016_extSeries (fun j => TINT_DEF_00016_extSeries (fun i => a i j)) ∧
    TINT_DEF_00016_extSeries (fun i => TINT_DEF_00016_extSeries (fun j => a i j)) =
      TINT_DEF_00016_extSeries (fun k => a (φ k).1 (φ k).2) := by
  let D := TINT_PRO_00023_nnSup { s | ∃ F : Finset (ℕ × ℕ), s = ∑ p ∈ F, a p.1 p.2 }
  have hphi : TINT_DEF_00016_extSeries (fun k => a (φ k).1 (φ k).2) = D := by
    rw [TINT_THM_00022_extSeries_eq_sSup_finset]
    congr 1
    ext s
    constructor
    · rintro ⟨F, rfl⟩
      refine ⟨F.map φ.toEmbedding, ?_⟩
      simp [Finset.sum_map]
    · rintro ⟨G, rfl⟩
      refine ⟨G.map φ.symm.toEmbedding, ?_⟩
      simp [Finset.sum_map]
  have hrow : ∀ b : ℕ → ℕ → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00016_extSeries (fun i => TINT_DEF_00016_extSeries (fun j => b i j)) =
        TINT_PRO_00023_nnSup { s | ∃ F : Finset (ℕ × ℕ), s = ∑ p ∈ F, b p.1 p.2 } := fun b => by
    refine le_antisymm ?_ ?_
    · refine nnSup_le ?_
      rintro _ ⟨M, rfl⟩
      unfold TINT_DEF_00016_partialSum
      rw [TINT_THM_00022_finset_sum_extSeries]
      refine nnSup_le ?_
      rintro _ ⟨N, rfl⟩
      unfold TINT_DEF_00016_partialSum
      rw [Finset.sum_comm]
      have hprod : (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (N + 1), b i j) =
          ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (N + 1), b p.1 p.2 :=
        (Finset.sum_product (Finset.range (M + 1)) (Finset.range (N + 1)) (fun p => b p.1 p.2)).symm
      rw [hprod]
      exact le_nnSup ⟨Finset.range (M + 1) ×ˢ Finset.range (N + 1), rfl⟩
    · refine nnSup_le ?_
      rintro _ ⟨F, rfl⟩
      by_cases hF : F.Nonempty
      · let M := (F.image Prod.fst).max' (hF.image Prod.fst)
        let N := (F.image Prod.snd).max' (hF.image Prod.snd)
        have hsub : F ⊆ Finset.range (M + 1) ×ˢ Finset.range (N + 1) := by
          intro p hp
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
          · exact Nat.lt_succ_of_le (Finset.le_max' _ p.1 (Finset.mem_image_of_mem Prod.fst hp))
          · exact Nat.lt_succ_of_le (Finset.le_max' _ p.2 (Finset.mem_image_of_mem Prod.snd hp))
        calc ∑ p ∈ F, b p.1 p.2
            ≤ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (N + 1), b p.1 p.2 :=
                sum_le_sum_of_subset hsub _
          _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (N + 1), b i j :=
                Finset.sum_product _ _ _
          _ ≤ ∑ i ∈ Finset.range (M + 1), TINT_DEF_00016_extSeries (fun j => b i j) :=
                sum_le_sum _ fun i _ => TINT_DEF_00016_partialSum_le_extSeries (fun j => b i j) N
          _ ≤ TINT_DEF_00016_extSeries (fun i => TINT_DEF_00016_extSeries (fun j => b i j)) :=
                TINT_DEF_00016_partialSum_le_extSeries _ M
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
        exact zero_le _
  have h1 := hrow a
  have h2 := hrow (fun j i => a i j)
  have hDswap :
      TINT_PRO_00023_nnSup { s | ∃ F : Finset (ℕ × ℕ), s = ∑ p ∈ F, a p.2 p.1 } = D := by
    congr 1
    ext s
    let sw : (ℕ × ℕ) ≃ (ℕ × ℕ) := Equiv.prodComm ℕ ℕ
    constructor
    · rintro ⟨F, rfl⟩
      refine ⟨F.map sw.toEmbedding, ?_⟩
      simp [Finset.sum_map, sw]
    · rintro ⟨G, rfl⟩
      refine ⟨G.map sw.toEmbedding, ?_⟩
      simp [Finset.sum_map, sw]
  exact ⟨by rw [h1, h2, hDswap], by rw [h1, hphi]⟩

/-! #### Puente con `Summable` / `tsum` en `ℝ` para términos no negativos -/

open TINT_DEF_00015_NNExtReal in
/-- Si `f : ℕ → ℝ` satisface `0 ≤ f n` y `Summable f`, entonces la serie extendida de
`ofReal (f n)` coincide con `ofReal (∑' n, f n)`. -/
lemma extSeries_ofReal_eq_tsum {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) :
    TINT_DEF_00016_extSeries (fun n => ofReal (f n)) = ofReal (∑' n, f n) := by
  have htsum_nn : 0 ≤ ∑' n, f n := tsum_nonneg hf
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨N, rfl⟩
    unfold TINT_DEF_00016_partialSum
    rw [sum_finite _ _ fun n _ => hf n,
        ofReal_of_nonneg (Finset.sum_nonneg fun n _ => hf n),
        ofReal_of_nonneg htsum_nn]
    exact hs.sum_le_tsum (Finset.range (N + 1)) (fun n _ => hf n)
  · have hbdd : ∀ N, TINT_DEF_00016_partialSum (fun n => ofReal (f n)) N ≤ ofReal (∑' n, f n) := by
      intro N
      unfold TINT_DEF_00016_partialSum
      rw [sum_finite _ _ fun n _ => hf n,
          ofReal_of_nonneg (Finset.sum_nonneg fun n _ => hf n),
          ofReal_of_nonneg htsum_nn]
      exact hs.sum_le_tsum (Finset.range (N + 1)) (fun n _ => hf n)
    have hlt : TINT_DEF_00016_extSeries (fun n => ofReal (f n)) < posInf :=
      lt_of_le_of_lt (nnSup_le (by rintro _ ⟨N, rfl⟩; exact hbdd N)) (finite_lt_posInf _ _)
    obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
    rw [hSeq, ofReal_of_nonneg htsum_nn]
    show ∑' n, f n ≤ S
    refine hs.tsum_le_of_sum_range_le fun N => ?_
    cases N with
    | zero => simpa using hS
    | succ N =>
      have hle : TINT_DEF_00016_partialSum (fun n => ofReal (f n)) N ≤ finite S hS :=
        hSeq ▸ TINT_DEF_00016_partialSum_le_extSeries _ N
      unfold TINT_DEF_00016_partialSum at hle
      rw [sum_finite _ _ fun n _ => hf n,
          ofReal_of_nonneg (Finset.sum_nonneg fun n _ => hf n)] at hle
      exact hle

open TINT_DEF_00015_NNExtReal in
/-- Si la serie extendida de `ofReal (f n)` (con `0 ≤ f n`) es `< +∞`, entonces `f` es sumable
en `ℝ` y su suma real coincide con la serie extendida. -/
lemma summable_of_extSeries_lt_posInf {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hlt : TINT_DEF_00016_extSeries (fun n => ofReal (f n)) < posInf) :
    Summable f ∧ TINT_DEF_00016_extSeries (fun n => ofReal (f n)) = ofReal (∑' n, f n) := by
  obtain ⟨S, hS, hSeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
  have hD_ne : { x : ℝ | ∃ F : Finset ℕ, x = ∑ n ∈ F, f n }.Nonempty := ⟨0, ∅, by simp⟩
  have hD_bdd : BddAbove { x : ℝ | ∃ F : Finset ℕ, x = ∑ n ∈ F, f n } := by
    refine ⟨S, ?_⟩
    rintro _ ⟨F, rfl⟩
    have hle : (∑ n ∈ F, ofReal (f n)) ≤ finite S hS :=
      hSeq ▸ finset_sum_le_extSeries (fun n => ofReal (f n)) F
    rw [sum_finite _ _ fun n _ => hf n,
        ofReal_of_nonneg (Finset.sum_nonneg fun n _ => hf n)] at hle
    exact hle
  let L : ℝ := sSup { x : ℝ | ∃ F : Finset ℕ, x = ∑ n ∈ F, f n }
  have hHas : HasSum f L := by
    change Filter.Tendsto (fun s : Finset ℕ => ∑ b ∈ s, f b) Filter.atTop (nhds L)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨F₀, rfl⟩, hltF⟩ := exists_lt_of_lt_csSup hD_ne (show L - ε < L by linarith)
    refine ⟨F₀, fun F hF => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : ∑ n ∈ F₀, f n ≤ ∑ n ∈ F, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hF fun n _ _ => hf n
    have h2 : ∑ n ∈ F, f n ≤ L := le_csSup hD_bdd ⟨F, rfl⟩
    constructor <;> linarith
  have hsum : Summable f := ⟨L, hHas⟩
  exact ⟨hsum, extSeries_ofReal_eq_tsum hf hsum⟩

end TratadoIntegracion.Chapter5.ExtendedReals
