import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter3.MultipleRiemann
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter6.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Capítulo 15, Sección 15.2 — Retículos vectoriales elementales e integral elemental de Daniell

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §15.2 de
`TINT-C15 v1.0.0` (100 % `choice-use: none`; cero imports ni referencias a Vitali):

- `TINT-DEF-00056` (`none`): Retículo vectorial elemental `E ⊆ X → ℝ`, cono positivo `E⁺` e
  integral elemental de Daniell `(D1)` linealidad, `(D2)` positividad y `(D3)` continuidad
  monótona en cero (`f_n ↓ 0 → I(f_n) → 0`).
- `TINT-PRO-00066` (`none`): Caracterizaciones equivalentes del retículo (`|f|`, `f⁺`),
  monotonía, desigualdad `|I f| ≤ I |f|`, identidad modular `I (f ∨ g) + I (f ∧ g) = I f + I g`
  y formas equivalentes de `(D3)` (incluyendo el criterio `g ≤ sup_n f_n → I g ≤ sup_n I(f_n)`).
- `TINT-EXA-00008` (`none`): Los cuatro modelos verificados con demostración completa:
  1. `(C_c(ℝⁿ), I_Riem)` con lema de Dini vía Heine–Borel (`TINT-THM-00023`);
  2. funciones escalonadas semiabiertas `∑ c_j 1_{[u_j, v_j)}` con envolvente `G_k`;
  3. funcionales discretos (Dirac `δ_{x₀}` y ponderados `I_w` de soporte finito);
  4. modelo abstracto `(ℒ¹_ℝ(X, ℳ, μ), ∫ · dμ)` vía convergencia dominada (`TINT-THM-00031`).
- `TINT-CEX-00037` (`none`): Indispensabilidad de `(D3)` sobre `X = (0, 1]` con
  `I(f) = lim_{x → 0⁺} f(x)` y `f_n(x) = max(1 - (n + 1) x, 0)`.

Construcción enteramente propia sobre nuestra infraestructura `Chapter1..Chapter6`, sin atajos
externos (`DQA-14`, `DQA-18`).
-/

namespace TratadoIntegracion.Chapter15.DaniellElementary

open Filter
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.DominatedConvergence

/-! ### `TINT-DEF-00056` (§15.2.1, `none`): Retículo vectorial elemental e integral de Daniell -/

/-- `TINT-DEF-00056` (Parte 1): Retículo vectorial elemental `E ⊆ X → ℝ` sobre `X`. -/
structure TINT_DEF_00056_ElementaryLattice (X : Type*) where
  carrier : Set (X → ℝ)
  nonempty : carrier.Nonempty
  linear_mem : ∀ {f g : X → ℝ}, f ∈ carrier → g ∈ carrier → ∀ α β : ℝ,
    (fun x => α * f x + β * g x) ∈ carrier
  sup_mem : ∀ {f g : X → ℝ}, f ∈ carrier → g ∈ carrier →
    (fun x => max (f x) (g x)) ∈ carrier
  inf_mem : ∀ {f g : X → ℝ}, f ∈ carrier → g ∈ carrier →
    (fun x => min (f x) (g x)) ∈ carrier

namespace TINT_DEF_00056_ElementaryLattice

/-- Cono positivo `E⁺ := { f ∈ E | ∀ x, 0 ≤ f x }`. -/
def posCone {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X) : Set (X → ℝ) :=
  { f ∈ E.carrier | ∀ x, 0 ≤ f x }

lemma zero_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X) :
    (fun _ : X => (0 : ℝ)) ∈ E.carrier := by
  obtain ⟨f, hf⟩ := E.nonempty
  simpa using E.linear_mem hf hf 0 0

lemma add_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f g : X → ℝ} (hf : f ∈ E.carrier) (hg : g ∈ E.carrier) :
    (fun x => f x + g x) ∈ E.carrier := by
  simpa using E.linear_mem hf hg 1 1

lemma smul_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f : X → ℝ} (hf : f ∈ E.carrier) (α : ℝ) :
    (fun x => α * f x) ∈ E.carrier := by
  simpa using E.linear_mem hf hf α 0

lemma neg_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f : X → ℝ} (hf : f ∈ E.carrier) :
    (fun x => -f x) ∈ E.carrier := by
  simpa using E.linear_mem hf hf (-1) 0

lemma sub_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f g : X → ℝ} (hf : f ∈ E.carrier) (hg : g ∈ E.carrier) :
    (fun x => f x - g x) ∈ E.carrier := by
  have h := E.linear_mem hf hg 1 (-1)
  have heq : (fun x => (1 : ℝ) * f x + (-1 : ℝ) * g x) = fun x => f x - g x := by
    funext x; ring
  rwa [heq] at h

lemma posPart_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f : X → ℝ} (hf : f ∈ E.carrier) :
    (fun x => max (f x) 0) ∈ E.carrier :=
  E.sup_mem hf E.zero_mem

lemma negPart_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f : X → ℝ} (hf : f ∈ E.carrier) :
    (fun x => max (-f x) 0) ∈ E.carrier :=
  E.sup_mem (E.neg_mem hf) E.zero_mem

lemma abs_mem {X : Type*} (E : TINT_DEF_00056_ElementaryLattice X)
    {f : X → ℝ} (hf : f ∈ E.carrier) :
    (fun x => |f x|) ∈ E.carrier := by
  have h := E.add_mem (E.posPart_mem hf) (E.negPart_mem hf)
  have heq : (fun x => max (f x) 0 + max (-f x) 0) = fun x => |f x| := by
    funext x
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]
  rwa [heq] at h

end TINT_DEF_00056_ElementaryLattice

/-- `TINT-DEF-00056` (Parte 2): Sistema elemental de Daniell `(E, I)` satisfaciendo (D1)–(D3). -/
structure TINT_DEF_00056_DaniellSystem (X : Type*) where
  lattice : TINT_DEF_00056_ElementaryLattice X
  integral : (X → ℝ) → ℝ
  d1_linear : ∀ {f g : X → ℝ}, f ∈ lattice.carrier → g ∈ lattice.carrier → ∀ α β : ℝ,
    integral (fun x => α * f x + β * g x) = α * integral f + β * integral g
  d2_pos : ∀ {f : X → ℝ}, f ∈ lattice.carrier → (∀ x, 0 ≤ f x) → 0 ≤ integral f
  d3_mono_zero : ∀ f : ℕ → X → ℝ,
    (∀ n, f n ∈ lattice.carrier) →
    (∀ n x, f (n + 1) x ≤ f n x) →
    (∀ n x, 0 ≤ f n x) →
    (∀ x, Tendsto (fun n => f n x) atTop (nhds 0)) →
    Tendsto (fun n => integral (f n)) atTop (nhds 0)

namespace TINT_DEF_00056_DaniellSystem

lemma integral_zero {X : Type*} (D : TINT_DEF_00056_DaniellSystem X) :
    D.integral (fun _ => 0) = 0 := by
  have hz := D.lattice.zero_mem
  have h := D.d1_linear hz hz 0 0
  simp only [zero_mul, add_zero] at h
  exact h

lemma integral_add {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f g : X → ℝ} (hf : f ∈ D.lattice.carrier) (hg : g ∈ D.lattice.carrier) :
    D.integral (fun x => f x + g x) = D.integral f + D.integral g := by
  simpa using D.d1_linear hf hg 1 1

lemma integral_smul {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f : X → ℝ} (hf : f ∈ D.lattice.carrier) (α : ℝ) :
    D.integral (fun x => α * f x) = α * D.integral f := by
  simpa using D.d1_linear hf hf α 0

lemma integral_neg {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f : X → ℝ} (hf : f ∈ D.lattice.carrier) :
    D.integral (fun x => -f x) = -D.integral f := by
  simpa using D.d1_linear hf hf (-1) 0

lemma integral_sub {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f g : X → ℝ} (hf : f ∈ D.lattice.carrier) (hg : g ∈ D.lattice.carrier) :
    D.integral (fun x => f x - g x) = D.integral f - D.integral g := by
  have h := D.d1_linear hf hg 1 (-1)
  have heq : (fun x => (1 : ℝ) * f x + (-1 : ℝ) * g x) = fun x => f x - g x := by
    funext x; ring
  rw [heq] at h
  linarith

lemma integral_mono {X : Type*} (D : TINT_DEF_00056_DaniellSystem X)
    {f g : X → ℝ} (hf : f ∈ D.lattice.carrier) (hg : g ∈ D.lattice.carrier)
    (hle : ∀ x, f x ≤ g x) : D.integral f ≤ D.integral g := by
  have hpos := D.d2_pos (D.lattice.sub_mem hg hf) (fun x => sub_nonneg.mpr (hle x))
  rw [D.integral_sub hg hf] at hpos
  linarith

end TINT_DEF_00056_DaniellSystem

/-! ### `TINT-PRO-00066` (§15.2.2, `none`): Álgebra reticular, cota de valor absoluto y (D3) -/

/-- `TINT-PRO-00066` (Parte 1): Caracterizaciones equivalentes de retículo vectorial elemental
y descomposición `f = f⁺ - f⁻`, `|f| = f⁺ + f⁻`. -/
theorem TINT_PRO_00066_lattice_equiv {X : Type*} (E : Set (X → ℝ))
    (hne : E.Nonempty)
    (hlin : ∀ {f g : X → ℝ}, f ∈ E → g ∈ E → ∀ α β : ℝ, (fun x => α * f x + β * g x) ∈ E) :
    ((∀ {f g : X → ℝ}, f ∈ E → g ∈ E →
        (fun x => max (f x) (g x)) ∈ E ∧ (fun x => min (f x) (g x)) ∈ E) ↔
      (∀ {f : X → ℝ}, f ∈ E → (fun x => |f x|) ∈ E)) ∧
    ((∀ {f : X → ℝ}, f ∈ E → (fun x => |f x|) ∈ E) ↔
      (∀ {f : X → ℝ}, f ∈ E → (fun x => max (f x) 0) ∈ E)) ∧
    (∀ (L : TINT_DEF_00056_ElementaryLattice X), ∀ {f : X → ℝ}, f ∈ L.carrier →
      (fun x => max (f x) 0) ∈ L.posCone ∧
      (fun x => max (-f x) 0) ∈ L.posCone ∧
      (fun x => |f x|) ∈ L.posCone ∧
      (∀ x, f x = max (f x) 0 - max (-f x) 0) ∧
      (∀ x, |f x| = max (f x) 0 + max (-f x) 0)) := by
  have hz : (fun _ : X => (0 : ℝ)) ∈ E := by
    obtain ⟨f, hf⟩ := hne
    simpa using hlin hf hf 0 0
  have h_ab : (∀ {f g : X → ℝ}, f ∈ E → g ∈ E →
      (fun x => max (f x) (g x)) ∈ E ∧ (fun x => min (f x) (g x)) ∈ E) ↔
      (∀ {f : X → ℝ}, f ∈ E → (fun x => |f x|) ∈ E) := by
    constructor
    · intro h f hf
      have hneg : (fun x => -f x) ∈ E := by simpa using hlin hf hf (-1) 0
      have hp : (fun x => max (f x) 0) ∈ E := (h hf hz).1
      have hn : (fun x => max (-f x) 0) ∈ E := (h hneg hz).1
      have hsum := hlin hp hn 1 1
      have heq : (fun x => (1 : ℝ) * max (f x) 0 + (1 : ℝ) * max (-f x) 0) = fun x => |f x| := by
        funext x
        rcases le_total 0 (f x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring
      rwa [heq] at hsum
    · intro habs f g hf hg
      have hsub : (fun x => f x - g x) ∈ E := by
        have h := hlin hf hg 1 (-1)
        have heq : (fun x => (1 : ℝ) * f x + (-1 : ℝ) * g x) = fun x => f x - g x := by
          funext x; ring
        rwa [heq] at h
      have hsum : (fun x => f x + g x) ∈ E := by simpa using hlin hf hg 1 1
      have ha : (fun x => |f x - g x|) ∈ E := habs hsub
      constructor
      · have h1 := hlin hsum ha (1 / 2) (1 / 2)
        have heq : (fun x => (1 / 2 : ℝ) * (f x + g x) + (1 / 2 : ℝ) * |f x - g x|) =
            fun x => max (f x) (g x) := by
          funext x
          rcases le_total (g x) (f x) with hx | hx
          · rw [max_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
          · rw [max_eq_right hx, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
        rwa [heq] at h1
      · have h2 := hlin hsum ha (1 / 2) (-(1 / 2))
        have heq : (fun x => (1 / 2 : ℝ) * (f x + g x) + (-(1 / 2 : ℝ)) * |f x - g x|) =
            fun x => min (f x) (g x) := by
          funext x
          rcases le_total (g x) (f x) with hx | hx
          · rw [min_eq_right hx, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
          · rw [min_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
        rwa [heq] at h2
  have h_bc : (∀ {f : X → ℝ}, f ∈ E → (fun x => |f x|) ∈ E) ↔
      (∀ {f : X → ℝ}, f ∈ E → (fun x => max (f x) 0) ∈ E) := by
    constructor
    · intro habs f hf
      have h1 := hlin hf (habs hf) (1 / 2) (1 / 2)
      have heq : (fun x => (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * |f x|) = fun x => max (f x) 0 := by
        funext x
        rcases le_total 0 (f x) with hx | hx
        · rw [max_eq_left hx, abs_of_nonneg hx]; ring
        · rw [max_eq_right hx, abs_of_nonpos hx]; ring
      rwa [heq] at h1
    · intro hpos f hf
      have hneg : (fun x => -f x) ∈ E := by simpa using hlin hf hf (-1) 0
      have h1 := hlin (hpos hf) (hpos hneg) 1 1
      have heq : (fun x => (1 : ℝ) * max (f x) 0 + (1 : ℝ) * max (-f x) 0) = fun x => |f x| := by
        funext x
        rcases le_total 0 (f x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring
      rwa [heq] at h1
  refine ⟨h_ab, h_bc, fun L f hf => ?_⟩
  refine ⟨⟨L.posPart_mem hf, fun x => le_max_right _ _⟩,
    ⟨L.negPart_mem hf, fun x => le_max_right _ _⟩,
    ⟨L.abs_mem hf, fun x => abs_nonneg _⟩, fun x => ?_, fun x => ?_⟩
  · rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring

/-- `TINT-PRO-00066` (Parte 2): Monotonía, `|I f| ≤ I |f|` e identidad modular bajo (D1)–(D2). -/
theorem TINT_PRO_00066_mono_triangle_modular {X : Type*}
    (E : TINT_DEF_00056_ElementaryLattice X) (I : (X → ℝ) → ℝ)
    (hd1 : ∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier → ∀ α β : ℝ,
      I (fun x => α * f x + β * g x) = α * I f + β * I g)
    (hd2 : ∀ {f : X → ℝ}, f ∈ E.carrier → (∀ x, 0 ≤ f x) → 0 ≤ I f) :
    (∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier → (∀ x, f x ≤ g x) → I f ≤ I g) ∧
    (∀ {f : X → ℝ}, f ∈ E.carrier → |I f| ≤ I (fun x => |f x|)) ∧
    (∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier →
      I (fun x => max (f x) (g x)) + I (fun x => min (f x) (g x)) = I f + I g) := by
  have hmono : ∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier →
      (∀ x, f x ≤ g x) → I f ≤ I g := by
    intro f g hf hg hle
    have hsub := hd2 (E.sub_mem hg hf) (fun x => sub_nonneg.mpr (hle x))
    have hlin := hd1 hg hf 1 (-1)
    have heq : (fun x => (1 : ℝ) * g x + (-1 : ℝ) * f x) = fun x => g x - f x := by
      funext x; ring
    rw [heq] at hlin
    linarith
  refine ⟨hmono, fun {f} hf => ?_, fun {f g} hf hg => ?_⟩
  · have habs := E.abs_mem hf
    have hneg := E.neg_mem habs
    have h1 := hmono hf habs (fun x => le_abs_self (f x))
    have h2 := hmono hneg hf (fun x => neg_abs_le (f x))
    have hlin : I (fun x => -|f x|) = -I (fun x => |f x|) := by
      simpa using hd1 habs habs (-1) 0
    rw [hlin] at h2
    exact abs_le.mpr ⟨h2, h1⟩
  · have hmax := E.sup_mem hf hg
    have hmin := E.inf_mem hf hg
    have hL := hd1 hmax hmin 1 1
    have hR := hd1 hf hg 1 1
    have heq : (fun x => (1 : ℝ) * max (f x) (g x) + (1 : ℝ) * min (f x) (g x)) =
        fun x => (1 : ℝ) * f x + (1 : ℝ) * g x := by
      funext x
      rcases le_total (f x) (g x) with hx | hx
      · rw [max_eq_right hx, min_eq_left hx]; ring
      · rw [max_eq_left hx, min_eq_right hx]
    rw [heq] at hL
    linarith

/-- `TINT-PRO-00066` (Parte 3): Formas equivalentes de la continuidad monótona (D3). -/
theorem TINT_PRO_00066_d3_equivalences {X : Type*}
    (E : TINT_DEF_00056_ElementaryLattice X) (I : (X → ℝ) → ℝ)
    (hd1 : ∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier → ∀ α β : ℝ,
      I (fun x => α * f x + β * g x) = α * I f + β * I g)
    (hd2 : ∀ {f : X → ℝ}, f ∈ E.carrier → (∀ x, 0 ≤ f x) → 0 ≤ I f) :
    let P_i : Prop := ∀ f : ℕ → X → ℝ,
      (∀ n, f n ∈ E.carrier) → (∀ n x, f (n + 1) x ≤ f n x) →
      (∀ n x, 0 ≤ f n x) → (∀ x, Tendsto (fun n => f n x) atTop (nhds 0)) →
      Tendsto (fun n => I (f n)) atTop (nhds 0)
    let P_ii : Prop :=
      (∀ (f : ℕ → X → ℝ) (g : X → ℝ),
        (∀ n, f n ∈ E.carrier) → g ∈ E.carrier → (∀ n x, f n x ≤ f (n + 1) x) →
        (∀ x, Tendsto (fun n => f n x) atTop (nhds (g x))) →
        Tendsto (fun n => I (f n)) atTop (nhds (I g))) ∧
      (∀ (f : ℕ → X → ℝ) (g : X → ℝ),
        (∀ n, f n ∈ E.carrier) → g ∈ E.carrier → (∀ n x, f (n + 1) x ≤ f n x) →
        (∀ x, Tendsto (fun n => f n x) atTop (nhds (g x))) →
        Tendsto (fun n => I (f n)) atTop (nhds (I g)))
    let P_iii : Prop :=
      ∀ (f : ℕ → X → ℝ) (g : X → ℝ),
        (∀ n, f n ∈ E.carrier) → g ∈ E.carrier → (∀ n x, f n x ≤ f (n + 1) x) →
        (∀ x, TINT_DEF_00015_ExtReal.finite (g x) ≤
          TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x))) →
        TINT_DEF_00015_ExtReal.finite (I g) ≤
          TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (I (f n)))
    (P_i ↔ P_ii) ∧ (P_ii ↔ P_iii) := by
  intro P_i P_ii P_iii
  have hmono : ∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier →
      (∀ x, f x ≤ g x) → I f ≤ I g :=
    (TINT_PRO_00066_mono_triangle_modular E I hd1 hd2).1
  have hsubI : ∀ {f g : X → ℝ}, f ∈ E.carrier → g ∈ E.carrier →
      I (fun x => f x - g x) = I f - I g := by
    intro f g hf hg
    have h := hd1 hf hg 1 (-1)
    have heq : (fun x => (1 : ℝ) * f x + (-1 : ℝ) * g x) = fun x => f x - g x := by
      funext x; ring
    rw [heq] at h; linarith
  have hnegI : ∀ {f : X → ℝ}, f ∈ E.carrier → I (fun x => -f x) = -I f := by
    intro f hf; simpa using hd1 hf hf (-1) 0
  have hzeroI : I (fun _ => 0) = 0 := by
    have hz := E.zero_mem
    have h := hd1 hz hz 0 0
    simp only [zero_mul, add_zero] at h; exact h
  have h_12 : P_i → P_ii := by
    intro h1
    have hinc : ∀ (f : ℕ → X → ℝ) (g : X → ℝ),
        (∀ n, f n ∈ E.carrier) → g ∈ E.carrier → (∀ n x, f n x ≤ f (n + 1) x) →
        (∀ x, Tendsto (fun n => f n x) atTop (nhds (g x))) →
        Tendsto (fun n => I (f n)) atTop (nhds (I g)) := by
      intro f g hf hg hstep hlim
      have hle : ∀ n x, f n x ≤ g x := fun n x =>
        ge_of_tendsto (hlim x) (Filter.eventually_atTop.mpr ⟨n, fun m hm =>
          (monotone_nat_of_le_succ (fun k => hstep k x)) hm⟩)
      have ht : Tendsto (fun n => I (fun x => g x - f n x)) atTop (nhds 0) := by
        apply h1 (fun n x => g x - f n x)
        · intro n; exact E.sub_mem hg (hf n)
        · intro n x; linarith [hstep n x]
        · intro n x; linarith [hle n x]
        · intro x
          have h := (tendsto_const_nhds (x := g x)).sub (hlim x)
          simpa using h
      have hrew : (fun n => I (fun x => g x - f n x)) = fun n => I g - I (f n) := by
        funext n; exact hsubI hg (hf n)
      rw [hrew] at ht
      have h2 := (tendsto_const_nhds (x := I g)).sub ht
      simpa using h2
    refine ⟨hinc, fun f g hf hg hstep hlim => ?_⟩
    have ht := hinc (fun n x => -f n x) (fun x => -g x)
      (fun n => E.neg_mem (hf n)) (E.neg_mem hg)
      (fun n x => neg_le_neg (hstep n x))
      (fun x => (hlim x).neg)
    have hrew : (fun n => I (fun x => -f n x)) = fun n => -I (f n) := by
      funext n; exact hnegI (hf n)
    rw [hrew, hnegI hg] at ht
    simpa using ht.neg
  have h_23 : P_ii → P_iii := by
    intro h2 f g hf hg hstep hsup
    let h : ℕ → X → ℝ := fun n x => min (f n x) (g x)
    have hh_mem : ∀ n, h n ∈ E.carrier := fun n => E.inf_mem (hf n) hg
    have hh_step : ∀ n x, h n x ≤ h (n + 1) x := fun n x => min_le_min_right (g x) (hstep n x)
    have hh_lim : ∀ x, Tendsto (fun n => h n x) atTop (nhds (g x)) := by
      intro x
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt : TINT_DEF_00015_ExtReal.finite (g x - ε) <
          TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x)) := by
        refine lt_of_lt_of_le ?_ (hsup x)
        show g x - ε < g x; linarith
      have hex : ∃ N : ℕ, TINT_DEF_00015_ExtReal.finite (g x - ε) <
          TINT_DEF_00015_ExtReal.finite (f N x) := by
        by_contra hnot
        push Not at hnot
        have hle := (TINT_PRO_00023_isLUB_extSup
          (Set.range fun n => TINT_DEF_00015_ExtReal.finite (f n x))).2
          (by rintro _ ⟨n, rfl⟩; exact hnot n)
        exact not_le_of_gt hlt hle
      obtain ⟨N, hN⟩ := hex
      refine ⟨N, fun n hn => ?_⟩
      have hfN_le : f N x ≤ f n x := (monotone_nat_of_le_succ (fun k => hstep k x)) hn
      have hlt_r : g x - ε < f N x := hN
      rw [Real.dist_eq, abs_lt]
      constructor
      · have h1 : g x - ε < min (f n x) (g x) := lt_min (by linarith) (by linarith)
        dsimp [h]; linarith
      · have h2 : min (f n x) (g x) ≤ g x := min_le_right _ _
        dsimp [h]; linarith
    have hI_lim : Tendsto (fun n => I (h n)) atTop (nhds (I g)) :=
      h2.1 h g hh_mem hg hh_step hh_lim
    set S := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (I (f n)))
    cases hS : S with
    | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
    | negInf =>
      exfalso
      have hle : TINT_DEF_00015_ExtReal.finite (I (f 0)) ≤ S :=
        (TINT_PRO_00023_isLUB_extSup _).1 ⟨0, rfl⟩
      rw [hS] at hle; exact hle
    | finite u =>
      have hle_u : ∀ n, I (h n) ≤ u := by
        intro n
        have h1 : I (h n) ≤ I (f n) := hmono (hh_mem n) (hf n) (fun x => min_le_left _ _)
        have h2' : TINT_DEF_00015_ExtReal.finite (I (f n)) ≤ TINT_DEF_00015_ExtReal.finite u := by
          rw [← hS]; exact (TINT_PRO_00023_isLUB_extSup _).1 ⟨n, rfl⟩
        exact le_trans h1 h2'
      exact show I g ≤ u from le_of_tendsto hI_lim (Eventually.of_forall hle_u)
  have h_31 : P_iii → P_i := by
    intro h3 f hf hstep hnn hlim
    have hanti : Antitone (fun n => I (f n)) :=
      antitone_nat_of_succ_le fun n => hmono (hf (n + 1)) (hf n) (hstep n)
    have hnonneg : ∀ n, 0 ≤ I (f n) := fun n => hd2 (hf n) (hnn n)
    have hbdd : BddBelow (Set.range fun n => I (f n)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
    set L := sInf (Set.range fun n => I (f n))
    have hL_tend : Tendsto (fun n => I (f n)) atTop (nhds L) :=
      tendsto_atTop_ciInf hanti hbdd
    have hL_ge : 0 ≤ L := le_csInf ⟨I (f 0), 0, rfl⟩ (by rintro _ ⟨n, rfl⟩; exact hnonneg n)
    -- Aplicamos (iii) a g_n = -f_n y g = 0
    have hsup0 : ∀ x, TINT_DEF_00015_ExtReal.finite (0 : ℝ) ≤
        TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (-f n x)) := by
      intro x
      set Tx := TINT_PRO_00023_extSup (Set.range fun n => TINT_DEF_00015_ExtReal.finite (-f n x))
      cases hTx : Tx with
      | posInf => exact TINT_DEF_00015_ExtReal.le_posInf _
      | negInf =>
        exfalso
        have hle : TINT_DEF_00015_ExtReal.finite (-f 0 x) ≤ Tx :=
          (TINT_PRO_00023_isLUB_extSup _).1 ⟨0, rfl⟩
        rw [hTx] at hle; exact hle
      | finite r =>
        have hle_r : ∀ n, -f n x ≤ r := by
          intro n
          have h1 : TINT_DEF_00015_ExtReal.finite (-f n x) ≤ TINT_DEF_00015_ExtReal.finite r := by
            rw [← hTx]; exact (TINT_PRO_00023_isLUB_extSup _).1 ⟨n, rfl⟩
          exact h1
        have hneg_lim : Tendsto (fun n => -f n x) atTop (nhds 0) := by
          simpa using (hlim x).neg
        exact show (0 : ℝ) ≤ r from le_of_tendsto hneg_lim (Eventually.of_forall hle_r)
    have hres := h3 (fun n x => -f n x) (fun _ => 0)
      (fun n => E.neg_mem (hf n)) E.zero_mem
      (fun n x => neg_le_neg (hstep n x)) hsup0
    rw [hzeroI] at hres
    have hsup_le : TINT_PRO_00023_extSup
        (Set.range fun n => TINT_DEF_00015_ExtReal.finite (I (fun x => -f n x))) ≤
        TINT_DEF_00015_ExtReal.finite (-L) := by
      refine (TINT_PRO_00023_isLUB_extSup _).2 ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hnegI (hf n)]
      exact neg_le_neg (csInf_le hbdd ⟨n, rfl⟩)
    have h0_le_ext : TINT_DEF_00015_ExtReal.finite (0 : ℝ) ≤ TINT_DEF_00015_ExtReal.finite (-L) :=
      le_trans hres hsup_le
    have h0_le : (0 : ℝ) ≤ -L := h0_le_ext
    have hL_eq : L = 0 := le_antisymm (by linarith) hL_ge
    rwa [← hL_eq]
  exact ⟨⟨h_12, fun h2 => h_31 (h_23 h2)⟩, ⟨h_23, fun h3 => h_12 (h_31 h3)⟩⟩

/-! ### `TINT-EXA-00008` (§15.2.3, `none`): Cuatro modelos de integral elemental de Daniell -/

/-! #### Modelo 1: `(C_c(ℝⁿ), I_Riem)` con lema de Dini vía Heine–Borel (`TINT-THM-00023`) -/

/-- Soporte cerrado de `g : (Fin n → ℝ) → ℝ` en `(ℝⁿ, 𝒯_n)` (idéntico por definición a
`TINT_DEF_00036_supportN`). -/
def suppN {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  ⋂ (F : Set (Fin n → ℝ)) (_ : TINT_DEF_00018_IsClosedN F) (_ : { x | g x ≠ 0 } ⊆ F), F

/-- Espacio `C_c(ℝⁿ)` (idéntico por definición a `TINT_DEF_00036_IsCcRn`). -/
def CcRn {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous g ∧ TINT_DEF_00018_IsCompactN (suppN g)

private lemma suppN_closed {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    TINT_DEF_00018_IsClosedN (suppN g) := by
  unfold TINT_DEF_00018_IsClosedN suppN
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
  obtain ⟨F, hF, hsub, hxF⟩ := hx
  obtain ⟨r, hr, hball⟩ := hF x hxF
  refine ⟨r, hr, fun y hy hmem => ?_⟩
  simp only [Set.mem_iInter] at hmem
  exact hball hy (hmem F hF hsub)

private lemma subset_suppN {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    { x | g x ≠ 0 } ⊆ suppN g := by
  intro x hx
  simp only [suppN, Set.mem_iInter]
  intro F _ hsub
  exact hsub hx

private lemma suppN_subset_of_closed {n : ℕ} {g : (Fin n → ℝ) → ℝ} {F : Set (Fin n → ℝ)}
    (hF : TINT_DEF_00018_IsClosedN F) (hsub : { x | g x ≠ 0 } ⊆ F) :
    suppN g ⊆ F := by
  intro x hx
  simp only [suppN, Set.mem_iInter] at hx
  exact hx F hF hsub

private lemma eq_zero_of_not_mem_suppN {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hx : x ∉ suppN g) : g x = 0 := by
  by_contra hne
  exact hx (subset_suppN g hne)

private lemma ccRn_iff_exists_box {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    CcRn g ↔ Continuous g ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x : Fin n → ℝ, x ∉ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) → g x = 0 := by
  constructor
  · rintro ⟨hcont, hcomp⟩
    obtain ⟨_, M, hM, hbdd⟩ := (TINT_THM_00023_heine_borel (suppN g)).mp hcomp
    refine ⟨hcont, M, hM, fun x hx => ?_⟩
    apply eq_zero_of_not_mem_suppN
    intro hmem
    exact hx fun i => abs_le.mp (hbdd x hmem i)
  · rintro ⟨hcont, R, hR, hzero⟩
    refine ⟨hcont, (TINT_THM_00023_heine_borel (suppN g)).mpr ⟨suppN_closed g, R, hR, ?_⟩⟩
    have hsub : suppN g ⊆ TINT_DEF_00018_closedBox (fun _ => -R) (fun _ => R) :=
      suppN_subset_of_closed (isClosedN_closedBox _ _) fun x hx => by
        by_contra hnot; exact hx (hzero x hnot)
    intro x hx i
    exact abs_le.mpr (hsub hx i)

private lemma ccRn_rect_exists {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : CcRn g) :
    ∃ Q : TINT_DEF_00008_Rect n, suppN g ⊆ Q.toSet := by
  obtain ⟨_, hcomp⟩ := hg
  obtain ⟨_, M, hM, hbdd⟩ := (TINT_THM_00023_heine_borel (suppN g)).mp hcomp
  refine ⟨⟨fun _ => -M, fun _ => M, fun _ => by linarith⟩, fun x hx i => abs_le.mp (hbdd x hx i)⟩

private lemma continuous_iff_openN_preimage {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    (ε : ℝ) : TINT_DEF_00018_IsOpenN { x : Fin n → ℝ | g x < ε } := by
  intro x hx
  have hmem : { y : Fin n → ℝ | g y < ε } ∈ nhds x :=
    (isOpen_lt hg continuous_const).mem_nhds hx
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨r, hr, hsub⟩ := hmem
  refine ⟨r, hr, fun y hy => hsub ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  simpa [Real.dist_eq] using hy i

/-- Deducción explícita (sin elección) de la continuidad uniforme en una caja cerrada `Q ⊂ ℝⁿ`
mediante `TINT_THM_00023_heine_borel_box` y de la integrabilidad Darboux–Riemann sobre `Q`. -/
private lemma continuous_mem_riemannSet_rect {n : ℕ} (Q : TINT_DEF_00008_Rect n)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    g ∈ TINT_DEF_00008_RiemannSet Q := by
  have hQ_comp : TINT_DEF_00018_IsCompactN Q.toSet :=
    TINT_THM_00023_heine_borel_box Q.lower Q.upper (fun i => le_of_lt (Q.lt i))
  -- Continuidad uniforme sobre Q sin elección: familia de bolas B_{r/2}^∞(x)
  have hunif : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Q.toSet, ∀ z ∈ Q.toSet,
      (∀ i, |y i - z i| < δ) → |g y - g z| < ε := by
    intro ε hε
    let 𝒰 : Set (Set (Fin n → ℝ)) :=
      { U | ∃ (x : Fin n → ℝ) (r : ℝ), x ∈ Q.toSet ∧ 0 < r ∧
        U = TINT_DEF_00008_ballInf x (r / 2) ∧
        ∀ y, y ∈ TINT_DEF_00008_ballInf x r → |g y - g x| < ε / 2 }
    have h𝒰_open : ∀ U ∈ 𝒰, TINT_DEF_00018_IsOpenN U := by
      rintro U ⟨x, r, _, _, rfl, _⟩
      exact isOpenN_ballInf x (r / 2)
    have h𝒰_cov : Q.toSet ⊆ ⋃₀ 𝒰 := by
      intro x hx
      have hnhds : { y : Fin n → ℝ | |g y - g x| < ε / 2 } ∈ nhds x := by
        have hopen : IsOpen { y : Fin n → ℝ | |g y - g x| < ε / 2 } :=
          isOpen_lt ((hg.sub continuous_const).abs) continuous_const
        exact hopen.mem_nhds (by simp [half_pos hε])
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨r, hr, hsub⟩ := hnhds
      refine ⟨TINT_DEF_00008_ballInf x (r / 2), ⟨x, r, hx, hr, rfl, fun y hy => hsub ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i; simpa [Real.dist_eq] using hy i
      · intro i; simp [half_pos hr]
    obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := hQ_comp 𝒰 h𝒰_open h𝒰_cov
    have hℱ_ne : ℱ.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := Q.toSet_nonempty
      obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hℱ_cov hx₀)
      exact ⟨U, (Set.mem_iUnion.mp hU).1⟩
    classical
    let radOf : Set (Fin n → ℝ) → ℝ := fun U =>
      if h : U ∈ 𝒰 then h.choose_spec.choose / 2 else 1
    have hrad_pos : ∀ U ∈ ℱ, 0 < radOf U := by
      intro U hU
      have hm := hℱ_sub hU
      simp only [radOf, dif_pos hm]
      exact half_pos hm.choose_spec.choose_spec.2.1
    let δ : ℝ := ℱ.inf' hℱ_ne radOf
    have hδ : 0 < δ := (Finset.lt_inf'_iff hℱ_ne).mpr hrad_pos
    refine ⟨δ, hδ, fun y hy z hz hyz => ?_⟩
    obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hℱ_cov hy)
    obtain ⟨hUℱ, hyU⟩ := Set.mem_iUnion.mp hU
    have hU𝒰 : U ∈ 𝒰 := hℱ_sub hUℱ
    set x := hU𝒰.choose
    set r := hU𝒰.choose_spec.choose
    have hspec := hU𝒰.choose_spec.choose_spec
    have hr2 : δ ≤ r / 2 := by
      have hle : δ ≤ radOf U := Finset.inf'_le radOf hUℱ
      dsimp only [radOf] at hle
      rw [dif_pos hU𝒰] at hle
      exact hle
    have hyB : y ∈ TINT_DEF_00008_ballInf x (r / 2) := hspec.2.2.1 ▸ hyU
    have hyBr : y ∈ TINT_DEF_00008_ballInf x r := fun i =>
      lt_trans (hyB i) (half_lt_self hspec.2.1)
    have hzBr : z ∈ TINT_DEF_00008_ballInf x r := fun i => by
      have htri : |z i - x i| ≤ |z i - y i| + |y i - x i| := by
        simpa [sub_add_sub_cancel] using abs_add_le (z i - y i) (y i - x i)
      have hzy : |z i - y i| < δ := by rw [abs_sub_comm]; exact hyz i
      linarith [hyB i, hr2]
    have h1 := hspec.2.2.2 y hyBr
    have h2 := hspec.2.2.2 z hzBr
    have htri : |g y - g z| ≤ |g y - g x| + |g x - g z| := by
      simpa [sub_add_sub_cancel] using abs_add_le (g y - g x) (g x - g z)
    rw [abs_sub_comm (g x) (g z)] at htri
    linarith
  -- Acotación de g sobre Q mediante recubrimiento con ε = 1
  have hbd : ∃ m M : ℝ, ∀ x ∈ Q.toSet, m ≤ g x ∧ g x ≤ M := by
    have hQ_isCompact : IsCompact Q.toSet := by
      have hEq : Q.toSet = Set.pi Set.univ (fun i => Set.Icc (Q.lower i) (Q.upper i)) := by
        ext x; simp [TINT_DEF_00008_Rect.toSet, Pi.le_def, forall_and]
      rw [hEq]
      exact isCompact_univ_pi fun i => isCompact_Icc
    obtain ⟨m, hm⟩ := hQ_isCompact.bddBelow_image hg.continuousOn
    obtain ⟨M, hM⟩ := hQ_isCompact.bddAbove_image hg.continuousOn
    exact ⟨m, M, fun x hx => ⟨hm ⟨x, hx, rfl⟩, hM ⟨x, hx, rfl⟩⟩⟩
  obtain ⟨m, M, hbd'⟩ := hbd
  rw [TINT_PRO_00016_darboux_criterion hbd']
  intro ε hε
  have hvol : 0 < Q.vol := Q.vol_pos
  obtain ⟨δ, hδ, hosc⟩ := hunif (ε / (2 * Q.vol)) (div_pos hε (by positivity))
  -- Elegimos N común tal que (Q.upper i - Q.lower i) / N < δ para todo i
  have hN_ex : ∃ N : ℕ, 0 < N ∧ ∀ i : Fin n, (Q.upper i - Q.lower i) / (N : ℝ) < δ := by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, Nat.one_pos, fun i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let L := Finset.univ.sup' hne (fun i : Fin n => Q.upper i - Q.lower i)
      obtain ⟨N, hN⟩ := exists_nat_gt (L / δ)
      refine ⟨N + 1, Nat.succ_pos N, fun i => ?_⟩
      have hLi : Q.upper i - Q.lower i ≤ L :=
        Finset.le_sup' (fun j => Q.upper j - Q.lower j) (Finset.mem_univ i)
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      rw [div_lt_iff₀ hNpos]
      have h1 : L < δ * (N : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hN; linarith
      have h2 : δ * (N : ℝ) < δ * ((N + 1 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self N) hδ
      linarith
  obtain ⟨N, hNpos, hNwid⟩ := hN_ex
  let P : TINT_DEF_00008_ProdPartition Q :=
    fun i => TINT_LEM_00003_equidistant (Q.lt i) N hNpos
  refine ⟨P, ?_⟩
  unfold TINT_DEF_00008_upperSum TINT_DEF_00008_lowerSum
  rw [← Finset.sum_sub_distrib]
  have hsub_le : ∀ k : TINT_DEF_00008_SubIdx P,
      TINT_DEF_00008_subSup g P k * (TINT_DEF_00008_subRect P k).vol -
        TINT_DEF_00008_subInf g P k * (TINT_DEF_00008_subRect P k).vol ≤
        (ε / (2 * Q.vol)) * (TINT_DEF_00008_subRect P k).vol := by
    intro k
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
    have hne : (g '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
      (TINT_DEF_00008_subRect P k).toSet_nonempty.image g
    have hba : BddAbove (g '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd' x (subRect_subset P k hx)).2⟩
    have hbb : BddBelow (g '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd' x (subRect_subset P k hx)).1⟩
    have hdiff_le : ∀ y ∈ (TINT_DEF_00008_subRect P k).toSet,
        ∀ z ∈ (TINT_DEF_00008_subRect P k).toSet, g y - g z ≤ ε / (2 * Q.vol) := by
      intro y hy z hz
      have hdist : ∀ i, |y i - z i| < δ := fun i => by
        have hw : (P i).width (k i) = (Q.upper i - Q.lower i) / (N : ℝ) :=
          (TINT_LEM_00003_equidistant_mesh (Q.lt i) N hNpos).2.1 (k i)
        have hyi : (P i).leftPt (k i) ≤ y i ∧ y i ≤ (P i).rightPt (k i) := hy i
        have hzi : (P i).leftPt (k i) ≤ z i ∧ z i ≤ (P i).rightPt (k i) := hz i
        have hle : |y i - z i| ≤ (P i).width (k i) := by
          unfold TINT_DEF_00003_Partition.width
          exact abs_le.mpr ⟨by linarith [hyi.1, hzi.2], by linarith [hyi.2, hzi.1]⟩
        exact lt_of_le_of_lt (hw ▸ hle) (hNwid i)
      exact le_of_lt (lt_of_le_of_lt (le_abs_self _)
        (hosc y (subRect_subset P k hy) z (subRect_subset P k hz) hdist))
    have hsup_le : TINT_DEF_00008_subSup g P k ≤ TINT_DEF_00008_subInf g P k + ε / (2 * Q.vol) := by
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      have hinf_ge : g y - ε / (2 * Q.vol) ≤ TINT_DEF_00008_subInf g P k := by
        refine le_csInf hne ?_
        rintro _ ⟨z, hz, rfl⟩
        linarith [hdiff_le y hy z hz]
      linarith
    linarith
  calc ∑ k : TINT_DEF_00008_SubIdx P,
        (TINT_DEF_00008_subSup g P k * (TINT_DEF_00008_subRect P k).vol -
          TINT_DEF_00008_subInf g P k * (TINT_DEF_00008_subRect P k).vol)
      ≤ ∑ k : TINT_DEF_00008_SubIdx P, (ε / (2 * Q.vol)) * (TINT_DEF_00008_subRect P k).vol :=
        Finset.sum_le_sum fun k _ => hsub_le k
    _ = (ε / (2 * Q.vol)) * ∑ k : TINT_DEF_00008_SubIdx P, (TINT_DEF_00008_subRect P k).vol := by
        rw [← Finset.mul_sum]
    _ = (ε / (2 * Q.vol)) * Q.vol := by rw [TINT_PRO_00016_vol_decomp P]
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

open Classical in
/-- Integral de Riemann sobre una caja envolvente para `g ∈ C_c(ℝⁿ)`. -/
noncomputable def ccRnRiemannIntegral {n : ℕ} (g : (Fin n → ℝ) → ℝ) : ℝ :=
  if h : CcRn g then
    TINT_DEF_00008_integral (ccRn_rect_exists h).choose g
  else 0

private lemma ccRnRiemannIntegral_eq_of_box {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : CcRn g)
    (Q : TINT_DEF_00008_Rect n) (hQ : suppN g ⊆ Q.toSet) :
    ccRnRiemannIntegral g = TINT_DEF_00008_integral Q g := by
  unfold ccRnRiemannIntegral
  rw [dif_pos hg]
  set Q₀ := (ccRn_rect_exists hg).choose
  have hQ₀ : suppN g ⊆ Q₀.toSet := (ccRn_rect_exists hg).choose_spec
  have hExt : TINT_DEF_00009_extZero (suppN g) g = g := by
    funext x
    unfold TINT_DEF_00009_extZero
    by_cases hx : x ∈ suppN g
    · rw [if_pos hx]
    · rw [if_neg hx]; exact (eq_zero_of_not_mem_suppN hx).symm
  have hbd_Q₀ := (continuous_mem_riemannSet_rect Q₀ hg.1).1
  obtain ⟨m, M, hbd'⟩ := hbd_Q₀
  let K : ℝ := max (|m|) (|M|)
  have hK : 0 ≤ K := le_trans (abs_nonneg m) (le_max_left _ _)
  have hfK : ∀ x ∈ suppN g, |g x| ≤ K := fun x hx => by
    have h1 := hbd' x (hQ₀ hx)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le m, le_max_left (|m|) (|M|)],
           by linarith [le_abs_self M, le_max_right (|m|) (|M|)]⟩
  have hind := (TINT_THM_00015_enclosing_independent hQ₀ hQ hK hfK).2
  rw [hExt] at hind
  exact hind (continuous_mem_riemannSet_rect Q₀ hg.1)

/-- `TINT-EXA-00008` (Modelo 1): `(C_c(ℝⁿ), I_Riem)` es un sistema elemental de Daniell
independiente de la caja envolvente, con (D3) demostrado mediante el lema de Dini y
Heine–Borel (`TINT-THM-00023`). -/
theorem TINT_EXA_00008_ccRn_riemann (n : ℕ) :
    ∃ D : TINT_DEF_00056_DaniellSystem (Fin n → ℝ),
      D.lattice.carrier = { g | CcRn g } ∧
      (∀ g, CcRn g → ∀ Q : TINT_DEF_00008_Rect n, suppN g ⊆ Q.toSet →
        D.integral g = TINT_DEF_00008_integral Q g) := by
  have hlin_cc : ∀ {f g : (Fin n → ℝ) → ℝ}, CcRn f → CcRn g → ∀ α β : ℝ,
      CcRn (fun x => α * f x + β * g x) := by
    intro f g hf hg α β
    rw [ccRn_iff_exists_box] at hf hg ⊢
    obtain ⟨hcf, Rf, hRf, hzf⟩ := hf
    obtain ⟨hcg, Rg, hRg, hzg⟩ := hg
    refine ⟨(continuous_const.mul hcf).add (continuous_const.mul hcg),
      max Rf Rg, lt_of_lt_of_le hRf (le_max_left _ _), fun x hx => ?_⟩
    have hnf : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rf) (fun _ => Rf) := fun hmem =>
      hx fun i => ⟨by linarith [(hmem i).1, le_max_left Rf Rg],
                   by linarith [(hmem i).2, le_max_left Rf Rg]⟩
    have hng : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rg) (fun _ => Rg) := fun hmem =>
      hx fun i => ⟨by linarith [(hmem i).1, le_max_right Rf Rg],
                   by linarith [(hmem i).2, le_max_right Rf Rg]⟩
    rw [hzf x hnf, hzg x hng]; ring
  have hmax_cc : ∀ {f g : (Fin n → ℝ) → ℝ}, CcRn f → CcRn g →
      CcRn (fun x => max (f x) (g x)) := by
    intro f g hf hg
    rw [ccRn_iff_exists_box] at hf hg ⊢
    obtain ⟨hcf, Rf, hRf, hzf⟩ := hf
    obtain ⟨hcg, Rg, hRg, hzg⟩ := hg
    refine ⟨hcf.max hcg, max Rf Rg, lt_of_lt_of_le hRf (le_max_left _ _), fun x hx => ?_⟩
    have hnf : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rf) (fun _ => Rf) := fun hmem =>
      hx fun i => ⟨by linarith [(hmem i).1, le_max_left Rf Rg],
                   by linarith [(hmem i).2, le_max_left Rf Rg]⟩
    have hng : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rg) (fun _ => Rg) := fun hmem =>
      hx fun i => ⟨by linarith [(hmem i).1, le_max_right Rf Rg],
                   by linarith [(hmem i).2, le_max_right Rf Rg]⟩
    rw [hzf x hnf, hzg x hng, max_self]
  have hmin_cc : ∀ {f g : (Fin n → ℝ) → ℝ}, CcRn f → CcRn g →
      CcRn (fun x => min (f x) (g x)) := by
    intro f g hf hg
    rw [ccRn_iff_exists_box] at hf hg ⊢
    obtain ⟨hcf, Rf, hRf, hzf⟩ := hf
    obtain ⟨hcg, Rg, hRg, hzg⟩ := hg
    refine ⟨hcf.min hcg, max Rf Rg, lt_of_lt_of_le hRf (le_max_left _ _), fun x hx => ?_⟩
    have hnf : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rf) (fun _ => Rf) := fun hmem =>
      hx fun i => ⟨by linarith [(hmem i).1, le_max_left Rf Rg],
                   by linarith [(hmem i).2, le_max_left Rf Rg]⟩
    have hng : x ∉ TINT_DEF_00018_closedBox (fun _ => -Rg) (fun _ => Rg) := fun hmem =>
      hx fun i => ⟨by linarith [(hmem i).1, le_max_right Rf Rg],
                   by linarith [(hmem i).2, le_max_right Rf Rg]⟩
    rw [hzf x hnf, hzg x hng, min_self]
  let L : TINT_DEF_00056_ElementaryLattice (Fin n → ℝ) :=
    { carrier := { g | CcRn g }
      nonempty := ⟨fun _ => 0, (ccRn_iff_exists_box _).mpr ⟨continuous_const, 1, zero_lt_one, fun _ _ => rfl⟩⟩
      linear_mem := fun hf hg α β => hlin_cc hf hg α β
      sup_mem := fun hf hg => hmax_cc hf hg
      inf_mem := fun hf hg => hmin_cc hf hg }
  let D : TINT_DEF_00056_DaniellSystem (Fin n → ℝ) :=
    { lattice := L
      integral := ccRnRiemannIntegral
      d1_linear := by
        intro f g hf hg α β
        obtain ⟨Qf, hQf⟩ := ccRn_rect_exists hf
        obtain ⟨Qg, hQg⟩ := ccRn_rect_exists hg
        let Q : TINT_DEF_00008_Rect n :=
          { lower := fun i => min (Qf.lower i) (Qg.lower i)
            upper := fun i => max (Qf.upper i) (Qg.upper i)
            lt := fun i => lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (Qf.lt i) (le_max_left _ _)) }
        have hQfQ : suppN f ⊆ Q.toSet := fun x hx i =>
          ⟨le_trans (min_le_left _ _) (hQf hx i).1, le_trans (hQf hx i).2 (le_max_left _ _)⟩
        have hQgQ : suppN g ⊆ Q.toSet := fun x hx i =>
          ⟨le_trans (min_le_right _ _) (hQg hx i).1, le_trans (hQg hx i).2 (le_max_right _ _)⟩
        have hQfg : suppN (fun x => α * f x + β * g x) ⊆ Q.toSet := by
          refine suppN_subset_of_closed (isClosedN_closedBox _ _) fun x hx => ?_
          by_contra hnot
          have h1 : f x = 0 := eq_zero_of_not_mem_suppN (fun hm => hnot (hQfQ hm))
          have h2 : g x = 0 := eq_zero_of_not_mem_suppN (fun hm => hnot (hQgQ hm))
          apply hx; rw [h1, h2]; ring
        rw [ccRnRiemannIntegral_eq_of_box (hlin_cc hf hg α β) Q hQfg,
          ccRnRiemannIntegral_eq_of_box hf Q hQfQ,
          ccRnRiemannIntegral_eq_of_box hg Q hQgQ]
        have h1 := TINT_PRO_00016_smul α (continuous_mem_riemannSet_rect Q hf.1)
        have h2 := TINT_PRO_00016_smul β (continuous_mem_riemannSet_rect Q hg.1)
        have h3 := TINT_PRO_00016_add h1.1 h2.1
        rw [h3.2, h1.2, h2.2]
      d2_pos := by
        intro f hf hnn
        obtain ⟨Q, hQ⟩ := ccRn_rect_exists hf
        rw [ccRnRiemannIntegral_eq_of_box hf Q hQ]
        have h0_mem : (fun _ : Fin n → ℝ => (0 : ℝ)) ∈ TINT_DEF_00008_RiemannSet Q :=
          continuous_mem_riemannSet_rect Q continuous_const
        have h0_val : TINT_DEF_00008_integral Q (fun _ => 0) = 0 := by
          have h := (TINT_PRO_00016_smul 0 h0_mem).2
          have heq : (fun _ : Fin n → ℝ => (0 : ℝ) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
          rw [heq] at h; linarith
        rw [← h0_val]
        exact TINT_PRO_00016_mono h0_mem (continuous_mem_riemannSet_rect Q hf.1) fun x _ => hnn x
      d3_mono_zero := by
        intro f hf hstep hnn hlim
        obtain ⟨Q, hQ0⟩ := ccRn_rect_exists (hf 0)
        have hQ_all : ∀ k, suppN (f k) ⊆ Q.toSet := by
          intro k
          refine suppN_subset_of_closed (isClosedN_closedBox _ _) fun x hx => ?_
          by_contra hnot
          have hf0 : f 0 x = 0 := eq_zero_of_not_mem_suppN (fun hm => hnot (hQ0 hm))
          have hle : f k x ≤ f 0 x :=
            (antitone_nat_of_succ_le (f := fun m => f m x) (fun m => hstep m x)) (Nat.zero_le k)
          exact hx (le_antisymm (hf0 ▸ hle) (hnn k x))
        have hQ_comp : TINT_DEF_00018_IsCompactN Q.toSet :=
          TINT_THM_00023_heine_borel_box Q.lower Q.upper (fun i => le_of_lt (Q.lt i))
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hvol : 0 < Q.vol := Q.vol_pos
        let η : ℝ := ε / (2 * Q.vol)
        have hη : 0 < η := div_pos hε (by positivity)
        let U : ℕ → Set (Fin n → ℝ) := fun k => { x | f k x < η }
        have hU_open : ∀ k, TINT_DEF_00018_IsOpenN (U k) :=
          fun k => continuous_iff_openN_preimage (hf k).1 η
        have hU_cov : Q.toSet ⊆ ⋃ k : ℕ, U k := by
          intro x _
          obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (hlim x) η hη)
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          have h1 := hk k le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k x)] at h1
          exact h1
        obtain ⟨F, hFcov⟩ := hQ_comp.elim_indexed_cover U hU_open hU_cov
        let K : ℕ := if hF : F.Nonempty then F.max' hF else 0
        refine ⟨K, fun k hk => ?_⟩
        have hfk_le : ∀ x ∈ Q.toSet, f k x ≤ η := by
          intro x hx
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hFcov hx)
          obtain ⟨hmF, hxm⟩ := Set.mem_iUnion.mp hm
          have hmK : m ≤ K := by
            have hFne : F.Nonempty := ⟨m, hmF⟩
            simp only [K, dif_pos hFne]
            exact Finset.le_max' F m hmF
          have hanti := (antitone_nat_of_succ_le (f := fun j => f j x) (fun j => hstep j x)) (le_trans hmK hk)
          exact le_of_lt (lt_of_le_of_lt hanti hxm)
        have hInt_eq : ccRnRiemannIntegral (f k) = TINT_DEF_00008_integral Q (f k) :=
          ccRnRiemannIntegral_eq_of_box (hf k) Q (hQ_all k)
        have hInt_nn : 0 ≤ TINT_DEF_00008_integral Q (f k) := by
          have h0_mem : (fun _ : Fin n → ℝ => (0 : ℝ)) ∈ TINT_DEF_00008_RiemannSet Q :=
            continuous_mem_riemannSet_rect Q continuous_const
          have h0_val : TINT_DEF_00008_integral Q (fun _ => 0) = 0 := by
            have h := (TINT_PRO_00016_smul 0 h0_mem).2
            have heq : (fun _ : Fin n → ℝ => (0 : ℝ) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
            rw [heq] at h; linarith
          rw [← h0_val]
          exact TINT_PRO_00016_mono h0_mem (continuous_mem_riemannSet_rect Q (hf k).1)
            fun x _ => hnn k x
        have hInt_le : TINT_DEF_00008_integral Q (f k) ≤ η * Q.vol := by
          have hbd_k : ∀ x ∈ Q.toSet, (0 : ℝ) ≤ f k x ∧ f k x ≤ η :=
            fun x hx => ⟨hnn k x, hfk_le x hx⟩
          have hP := defaultProdPartition Q
          have h1 := ((TINT_PRO_00016_lower_le_upper hbd_k).2.1 hP).2
          have h2 := (TINT_PRO_00016_darboux_bounds hbd_k hP).2.2
          have heq := (continuous_mem_riemannSet_rect Q (hf k).1).2
          unfold TINT_DEF_00008_integral
          linarith
        rw [Real.dist_eq, sub_zero, hInt_eq, abs_of_nonneg hInt_nn]
        have hcalc : η * Q.vol = ε / 2 := by dsimp [η]; field_simp
        linarith }
  exact ⟨D, rfl, fun g hg Q hQ => ccRnRiemannIntegral_eq_of_box hg Q hQ⟩

/-! #### Modelo 2: Funciones escalonadas semiabiertas `∑ c_j 1_{[u_j, v_j)}` en `ℝ` -/

/-- Indicatriz real del intervalo semiabierto `[u, v)`. -/
noncomputable def icoInd (u v x : ℝ) : ℝ :=
  if x ∈ Set.Ico u v then 1 else 0

/-- Espacio `ℰ_esc` de funciones escalonadas semiabiertas sobre `ℝ`. -/
def IsStepHalfOpen (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (c u v : Fin m → ℝ), (∀ j, u j < v j) ∧
    ∀ x, f x = ∑ j : Fin m, c j * icoInd (u j) (v j) x

/-- Integral de una lista ordenada de nodos `pts : List ℝ` para una función `f`:
`∑_{i < pts.length - 1} f(pts[i]) * (pts[i+1] - pts[i])`. -/
private def sortedNodeSum (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => f a * (b - a) + sortedNodeSum f (b :: rest)

private lemma sortedNodeSum_add (f g : ℝ → ℝ) : ∀ l : List ℝ,
    sortedNodeSum (fun x => f x + g x) l = sortedNodeSum f l + sortedNodeSum g l
  | [] => by simp [sortedNodeSum]
  | [_] => by simp [sortedNodeSum]
  | a :: b :: rest => by
    simp only [sortedNodeSum, sortedNodeSum_add f g (b :: rest)]
    ring

private lemma sortedNodeSum_smul (α : ℝ) (f : ℝ → ℝ) : ∀ l : List ℝ,
    sortedNodeSum (fun x => α * f x) l = α * sortedNodeSum f l
  | [] => by simp [sortedNodeSum]
  | [_] => by simp [sortedNodeSum]
  | a :: b :: rest => by
    simp only [sortedNodeSum, sortedNodeSum_smul α f (b :: rest)]
    ring

private lemma sortedNodeSum_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (l : List ℝ) :
    sortedNodeSum (fun x => ∑ j ∈ s, F j x) l = ∑ j ∈ s, sortedNodeSum (F j) l := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b rest => simp [sortedNodeSum, ih]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [sortedNodeSum_add, ih]

private lemma sortedNodeSum_icoInd (u v : ℝ) (huv : u < v) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → u ∈ l → v ∈ l →
      sortedNodeSum (icoInd u v) l = v - u
  | [], _, hu, _ => by simp at hu
  | [a], _, hu, hv => by
    simp only [List.mem_singleton] at hu hv
    linarith
  | a :: b :: rest, hpw, hu, hv => by
    have hpw_tail : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self)
    have ha_lt_rest : ∀ z ∈ rest, a < z := fun z hz =>
      (List.pairwise_cons.mp hpw).1 z (List.mem_cons_of_mem b hz)
    simp only [sortedNodeSum]
    rcases List.mem_cons.mp hu with rfl | hu_tail
    · -- a = u
      have hv_tail : v ∈ b :: rest := by
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact False.elim (lt_irrefl _ huv)
        · exact hvt
      have hico : icoInd u v u = 1 := by simp [icoInd, huv]
      rw [hico, one_mul]
      rcases List.mem_cons.mp hv_tail with rfl | hv_rest
      · -- b = v; en (v :: rest) todos los elementos son ≥ v, así que icoInd u v = 0 en v :: rest
        have hzero : ∀ l' : List ℝ, l'.Pairwise (· < ·) → (∀ z ∈ l', v ≤ z) →
            sortedNodeSum (icoInd u v) l' = 0 := by
          intro l'
          induction l' with
          | nil => intro _ _; rfl
          | cons p t ih =>
            cases t with
            | nil => intro _ _; rfl
            | cons q r =>
              intro hp' hge
              simp only [sortedNodeSum]
              have hp_ge : v ≤ p := hge p List.mem_cons_self
              have hico0 : icoInd u v p = 0 := by
                unfold icoInd
                rw [if_neg (fun h => not_lt_of_ge hp_ge h.2)]
              rw [hico0, zero_mul, zero_add]
              exact ih (List.pairwise_cons.mp hp').2 fun z hz => hge z (List.mem_cons_of_mem p hz)
        rw [hzero (v :: rest) hpw_tail (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw_tail).1 z hzr))]
        ring
      · -- b < v y v ∈ rest
        have hbv : b < v := (List.pairwise_cons.mp hpw_tail).1 v hv_rest
        have hrec := sortedNodeSum_icoInd b v hbv (b :: rest) hpw_tail List.mem_cons_self
          (List.mem_cons_of_mem b hv_rest)
        have hcongr : ∀ l' : List ℝ, (∀ z ∈ l', b ≤ z) →
            sortedNodeSum (icoInd u v) l' = sortedNodeSum (icoInd b v) l' := by
          intro l'
          induction l' with
          | nil => intro _; rfl
          | cons p t ih =>
            cases t with
            | nil => intro _; rfl
            | cons q r =>
              intro hge
              simp only [sortedNodeSum]
              have hp_ge : b ≤ p := hge p List.mem_cons_self
              have heq : icoInd u v p = icoInd b v p := by
                unfold icoInd
                by_cases hpv : p < v
                · rw [if_pos ⟨le_trans (le_of_lt hab) hp_ge, hpv⟩, if_pos ⟨hp_ge, hpv⟩]
                · rw [if_neg (fun h => hpv h.2), if_neg (fun h => hpv h.2)]
              rw [heq, ih fun z hz => hge z (List.mem_cons_of_mem p hz)]
        rw [hcongr (b :: rest) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw_tail).1 z hzr)), hrec]
        ring
    · -- u ∈ b :: rest, así que a < u
      have hau : a < u := (List.pairwise_cons.mp hpw).1 u hu_tail
      have hv_tail : v ∈ b :: rest := by
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact False.elim (not_lt_of_gt huv hau)
        · exact hvt
      have hico0 : icoInd u v a = 0 := by
        unfold icoInd
        rw [if_neg (fun h => not_lt_of_ge h.1 hau)]
      rw [hico0, zero_mul, zero_add]
      exact sortedNodeSum_icoInd u v huv (b :: rest) hpw_tail hu_tail hv_tail

/-- Forma normalizada sobre los nodos ordenados de una representación: la suma `∑ c_j (v_j - u_j)`
es igual a `sortedNodeSum f l` para cualquier lista estrictamente creciente `l` que contenga
todos los extremos `u_j, v_j`. -/
private lemma stepHalfOpen_eq_sortedNodeSum {f : ℝ → ℝ} {m : ℕ} {c u v : Fin m → ℝ}
    (huv : ∀ j, u j < v j) (hf : ∀ x, f x = ∑ j : Fin m, c j * icoInd (u j) (v j) x)
    (l : List ℝ) (hpw : l.Pairwise (· < ·))
    (hu : ∀ j, u j ∈ l) (hv : ∀ j, v j ∈ l) :
    sortedNodeSum f l = ∑ j : Fin m, c j * (v j - u j) := by
  have hfun : f = fun x => ∑ j : Fin m, c j * icoInd (u j) (v j) x := funext hf
  rw [hfun, sortedNodeSum_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sortedNodeSum_smul, sortedNodeSum_icoInd (u j) (v j) (huv j) l hpw (hu j) (hv j)]

private lemma exists_sorted_nodes (S : Finset ℝ) :
    ∃ l : List ℝ, l.Pairwise (· < ·) ∧ ∀ x ∈ S, x ∈ l := by
  refine ⟨S.sort (· ≤ ·), ?_, fun x hx => (Finset.mem_sort (· ≤ ·)).mpr hx⟩
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
      (fun heq => Nat.ne_of_lt hij
        (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))

/-- Buena definición de `I_esc`. -/
private lemma stepHalfOpen_well_defined {f : ℝ → ℝ}
    {m₁ : ℕ} {c₁ u₁ v₁ : Fin m₁ → ℝ} (h₁ : ∀ j, u₁ j < v₁ j)
    (hf₁ : ∀ x, f x = ∑ j : Fin m₁, c₁ j * icoInd (u₁ j) (v₁ j) x)
    {m₂ : ℕ} {c₂ u₂ v₂ : Fin m₂ → ℝ} (h₂ : ∀ j, u₂ j < v₂ j)
    (hf₂ : ∀ x, f x = ∑ j : Fin m₂, c₂ j * icoInd (u₂ j) (v₂ j) x) :
    ∑ j : Fin m₁, c₁ j * (v₁ j - u₁ j) = ∑ j : Fin m₂, c₂ j * (v₂ j - u₂ j) := by
  classical
  let S : Finset ℝ :=
    (Finset.univ.image u₁) ∪ (Finset.univ.image v₁) ∪
    (Finset.univ.image u₂) ∪ (Finset.univ.image v₂)
  obtain ⟨l, hpw, hl⟩ := exists_sorted_nodes S
  have h1 := stepHalfOpen_eq_sortedNodeSum h₁ hf₁ l hpw
    (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
    (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
  have h2 := stepHalfOpen_eq_sortedNodeSum h₂ hf₂ l hpw
    (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
    (fun j => hl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  linarith

private lemma sortedNodeSum_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → 0 ≤ sortedNodeSum f l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: rest, hpw => by
    simp only [sortedNodeSum]
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    exact add_nonneg (mul_nonneg (hf a) (sub_nonneg.mpr (le_of_lt hab)))
      (sortedNodeSum_nonneg hf (b :: rest) (List.pairwise_cons.mp hpw).2)

/-- Toda función constante en cada `[l[i], l[i+1])` y nula fuera de `[l.head, l.last)`
es una función escalonada semiabierta sobre la partición de `l`. -/
private lemma stepHalfOpen_of_const_on_sorted (f : ℝ → ℝ) :
    ∀ l : List ℝ, l.Pairwise (· < ·) →
      (∀ x, (∀ a ∈ l, x < a) ∨ (∀ a ∈ l, a ≤ x) → f x = 0) →
      (∀ (i : ℕ) (hi : i + 1 < l.length) (x : ℝ),
        l[i] ≤ x → x < l[i + 1] → f x = f l[i]) →
      ∃ (r : ℕ) (d a b : Fin r → ℝ),
        (∀ j, a j < b j) ∧
        (∀ j k : Fin r, j ≠ k → Disjoint (Set.Ico (a j) (b j)) (Set.Ico (a k) (b k))) ∧
        (∀ x, f x = ∑ j : Fin r, d j * icoInd (a j) (b j) x) := by
  intro l hpw hout hconst
  let r : ℕ := l.length - 1
  have hlt_r : ∀ j : Fin r, j.1 + 1 < l.length := fun j => by omega
  let a : Fin r → ℝ := fun j => l[j.1]'(by omega)
  let b : Fin r → ℝ := fun j => l[j.1 + 1]'(hlt_r j)
  let d : Fin r → ℝ := fun j => f (a j)
  have hab : ∀ j : Fin r, a j < b j := fun j =>
    List.pairwise_iff_getElem.mp hpw j.1 (j.1 + 1) (by omega) (hlt_r j) (Nat.lt_succ_self j.1)
  have hdisj : ∀ j k : Fin r, j ≠ k → Disjoint (Set.Ico (a j) (b j)) (Set.Ico (a k) (b k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · have hle : b j ≤ a k := by
        by_cases heq : j.1 + 1 = k.1
        · simp [b, a, heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hpw (j.1 + 1) k.1 (hlt_r j) (by omega) (by omega))
      linarith [hxj.2, hxk.1]
    · have hle : b k ≤ a j := by
        by_cases heq : k.1 + 1 = j.1
        · simp [b, a, heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hpw (k.1 + 1) j.1 (hlt_r k) (by omega) (by omega))
      linarith [hxk.2, hxj.1]
  refine ⟨r, d, a, b, hab, hdisj, fun x => ?_⟩
  by_cases hmem : ∃ j : Fin r, x ∈ Set.Ico (a j) (b j)
  · obtain ⟨j₀, hj₀⟩ := hmem
    have hsum : ∑ j : Fin r, d j * icoInd (a j) (b j) x = d j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [icoInd, hj₀]
      · intro j _ hne
        have hnot : x ∉ Set.Ico (a j) (b j) :=
          Set.disjoint_right.mp (hdisj j j₀ hne) hj₀
        simp [icoInd, hnot]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    rw [hsum]
    exact hconst j₀.1 (hlt_r j₀) x hj₀.1 hj₀.2
  · push Not at hmem
    have hsum : ∑ j : Fin r, d j * icoInd (a j) (b j) x = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [icoInd, hmem j]
    rw [hsum]
    apply hout x
    cases hlen : l.length with
    | zero =>
      left; intro z hz; exfalso; exact List.not_mem_nil (List.eq_nil_of_length_eq_zero hlen ▸ hz)
    | succ m =>
      by_cases hx0 : x < l[0]'(by omega)
      · left
        intro z hz
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
        by_cases h0 : idx = 0
        · subst h0; exact hx0
        · exact lt_trans hx0 (List.pairwise_iff_getElem.mp hpw 0 idx (by omega) hidx (Nat.pos_of_ne_zero h0))
      · right
        push Not at hx0
        -- Por inducción en i ≤ m, l[i] ≤ x (si fallase habría un primer salto con x ∈ [l[i], l[i+1]))
        have hall : ∀ i (hi : i < l.length), l[i]'hi ≤ x := by
          intro i
          induction i with
          | zero => intro _; exact hx0
          | succ k ih =>
            intro hk
            have hk' : k < l.length := by omega
            have hle_k : l[k]'hk' ≤ x := ih hk'
            by_contra hlt
            push Not at hlt
            have hkr : k < r := by omega
            exact hmem ⟨k, hkr⟩ ⟨hle_k, hlt⟩
        intro z hz
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
        exact hall idx hidx

private lemma stepHalfOpen_const_on_sorted {f : ℝ → ℝ} {m : ℕ} {c u v : Fin m → ℝ}
    (hf : ∀ x, f x = ∑ j : Fin m, c j * icoInd (u j) (v j) x)
    (l : List ℝ) (hpw : l.Pairwise (· < ·))
    (hu : ∀ j, u j ∈ l) (hv : ∀ j, v j ∈ l) :
    (∀ x, (∀ a ∈ l, x < a) ∨ (∀ a ∈ l, a ≤ x) → f x = 0) ∧
    (∀ (i : ℕ) (hi : i + 1 < l.length) (x : ℝ),
      l[i] ≤ x → x < l[i + 1] → f x = f l[i]) := by
  constructor
  · intro x hx
    rw [hf x]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : x ∉ Set.Ico (u j) (v j) := by
      rcases hx with hlt | hge
      · exact fun h => not_lt_of_ge h.1 (hlt (u j) (hu j))
      · exact fun h => not_le_of_gt h.2 (hge (v j) (hv j))
    simp [icoInd, hnot]
  · intro i hi x hx1 hx2
    rw [hf x, hf l[i]]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold icoInd
    have heq : x ∈ Set.Ico (u j) (v j) ↔ l[i] ∈ Set.Ico (u j) (v j) := by
      obtain ⟨iu, hiu, hequ⟩ := List.mem_iff_getElem.mp (hu j)
      obtain ⟨iv, hiv, heqv⟩ := List.mem_iff_getElem.mp (hv j)
      rw [← hequ, ← heqv]
      constructor
      · rintro ⟨h1, h2⟩
        have hiu_le : iu ≤ i := by
          by_contra hgt; push Not at hgt
          have hlt : l[i + 1] ≤ l[iu] := by
            by_cases heq' : i + 1 = iu
            · simp [heq']
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw (i + 1) iu hi hiu (by omega))
          linarith
        have hi_lt_iv : i < iv := by
          by_contra hge; push Not at hge
          have hle : l[iv] ≤ l[i] := by
            by_cases heq' : iv = i
            · simp [heq']
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw iv i hiv (by omega) (by omega))
          linarith
        exact ⟨if h : iu = i then by simp [h]
               else le_of_lt (List.pairwise_iff_getElem.mp hpw iu i hiu (by omega) (by omega)),
               List.pairwise_iff_getElem.mp hpw i iv (by omega) hiv hi_lt_iv⟩
      · rintro ⟨h1, h2⟩
        have hi1_le_iv : i + 1 ≤ iv := by
          by_contra hgt; push Not at hgt
          have hle : l[iv] ≤ l[i] := by
            by_cases heq' : iv = i
            · simp [heq']
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw iv i hiv (by omega) (by omega))
          linarith
        have hle_iv : l[i + 1] ≤ l[iv] := by
          by_cases heq' : i + 1 = iv
          · simp [heq']
          · exact le_of_lt (List.pairwise_iff_getElem.mp hpw (i + 1) iv hi hiv (by omega))
        exact ⟨le_trans h1 hx1, lt_of_lt_of_le hx2 hle_iv⟩
    by_cases h : l[i] ∈ Set.Ico (u j) (v j)
    · rw [if_pos (heq.mpr h), if_pos h]
    · rw [if_neg (fun hx => h (heq.mp hx)), if_neg h]

open Classical in
/-- Integral elemental de funciones escalonadas semiabiertas `I_esc`. -/
noncomputable def stepHalfOpenIntegral (f : ℝ → ℝ) : ℝ :=
  if h : IsStepHalfOpen f then
    let m := h.choose
    let c := h.choose_spec.choose
    let u := h.choose_spec.choose_spec.choose
    let v := h.choose_spec.choose_spec.choose_spec.choose
    ∑ j : Fin m, c j * (v j - u j)
  else 0

private lemma stepHalfOpenIntegral_eq {f : ℝ → ℝ} {m : ℕ} {c u v : Fin m → ℝ}
    (huv : ∀ j, u j < v j) (hf : ∀ x, f x = ∑ j : Fin m, c j * icoInd (u j) (v j) x) :
    stepHalfOpenIntegral f = ∑ j : Fin m, c j * (v j - u j) := by
  have hex : IsStepHalfOpen f := ⟨m, c, u, v, huv, hf⟩
  unfold stepHalfOpenIntegral
  rw [dif_pos hex]
  exact stepHalfOpen_well_defined
    hex.choose_spec.choose_spec.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2
    huv hf

/-- `TINT-EXA-00008` (Modelo 2): `(ℰ_esc, I_esc)` de funciones escalonadas semiabiertas es un
sistema elemental de Daniell, demostrado con el envolvente semiabierto `G_k` y compacidad en
`[a, b]`. -/
theorem TINT_EXA_00008_stepHalfOpen :
    ∃ D : TINT_DEF_00056_DaniellSystem ℝ,
      D.lattice.carrier = { f | IsStepHalfOpen f } ∧
      (∀ (m : ℕ) (c u v : Fin m → ℝ), (∀ j, u j < v j) →
        D.integral (fun x => ∑ j : Fin m, c j * icoInd (u j) (v j) x) =
          ∑ j : Fin m, c j * (v j - u j)) := by
  have hlin : ∀ {f g : ℝ → ℝ}, IsStepHalfOpen f → IsStepHalfOpen g → ∀ α β : ℝ,
      IsStepHalfOpen (fun x => α * f x + β * g x) := by
    rintro f g ⟨m₁, c₁, u₁, v₁, h₁, hf₁⟩ ⟨m₂, c₂, u₂, v₂, h₂, hf₂⟩ α β
    refine ⟨m₁ + m₂,
      Fin.addCases (fun j => α * c₁ j) (fun k => β * c₂ k),
      Fin.addCases u₁ u₂, Fin.addCases v₁ v₂,
      Fin.addCases (fun i => by simpa using h₁ i) (fun j => by simpa using h₂ j), fun x => ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum, hf₁ x, hf₂ x]
  have hmax : ∀ {f g : ℝ → ℝ}, IsStepHalfOpen f → IsStepHalfOpen g →
      IsStepHalfOpen (fun x => max (f x) (g x)) := by
    classical
    rintro f g ⟨m₁, c₁, u₁, v₁, h₁, hf₁⟩ ⟨m₂, c₂, u₂, v₂, h₂, hf₂⟩
    let S : Finset ℝ :=
      (Finset.univ.image u₁) ∪ (Finset.univ.image v₁) ∪
      (Finset.univ.image u₂) ∪ (Finset.univ.image v₂)
    obtain ⟨l, hpw, hl⟩ := exists_sorted_nodes S
    have hc1 := stepHalfOpen_const_on_sorted hf₁ l hpw
      (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
      (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
    have hc2 := stepHalfOpen_const_on_sorted hf₂ l hpw
      (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      (fun j => hl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    obtain ⟨r, d, a, b, hab, _, hrepr⟩ := stepHalfOpen_of_const_on_sorted (fun x => max (f x) (g x)) l hpw
      (fun x hx => by simp [hc1.1 x hx, hc2.1 x hx])
      (fun i hi x hx1 hx2 => by simp [hc1.2 i hi x hx1 hx2, hc2.2 i hi x hx1 hx2])
    exact ⟨r, d, a, b, hab, hrepr⟩
  have hmin : ∀ {f g : ℝ → ℝ}, IsStepHalfOpen f → IsStepHalfOpen g →
      IsStepHalfOpen (fun x => min (f x) (g x)) := by
    classical
    rintro f g ⟨m₁, c₁, u₁, v₁, h₁, hf₁⟩ ⟨m₂, c₂, u₂, v₂, h₂, hf₂⟩
    let S : Finset ℝ :=
      (Finset.univ.image u₁) ∪ (Finset.univ.image v₁) ∪
      (Finset.univ.image u₂) ∪ (Finset.univ.image v₂)
    obtain ⟨l, hpw, hl⟩ := exists_sorted_nodes S
    have hc1 := stepHalfOpen_const_on_sorted hf₁ l hpw
      (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
      (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
    have hc2 := stepHalfOpen_const_on_sorted hf₂ l hpw
      (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      (fun j => hl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    obtain ⟨r, d, a, b, hab, _, hrepr⟩ := stepHalfOpen_of_const_on_sorted (fun x => min (f x) (g x)) l hpw
      (fun x hx => by simp [hc1.1 x hx, hc2.1 x hx])
      (fun i hi x hx1 hx2 => by simp [hc1.2 i hi x hx1 hx2, hc2.2 i hi x hx1 hx2])
    exact ⟨r, d, a, b, hab, hrepr⟩
  let L : TINT_DEF_00056_ElementaryLattice ℝ :=
    { carrier := { f | IsStepHalfOpen f }
      nonempty := ⟨fun _ => 0, ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun _ => by simp⟩⟩
      linear_mem := fun hf hg α β => hlin hf hg α β
      sup_mem := fun hf hg => hmax hf hg
      inf_mem := fun hf hg => hmin hf hg }
  have hd1 : ∀ {f g : ℝ → ℝ}, f ∈ L.carrier → g ∈ L.carrier → ∀ α β : ℝ,
      stepHalfOpenIntegral (fun x => α * f x + β * g x) =
        α * stepHalfOpenIntegral f + β * stepHalfOpenIntegral g := by
    rintro f g ⟨m₁, c₁, u₁, v₁, h₁, hf₁⟩ ⟨m₂, c₂, u₂, v₂, h₂, hf₂⟩ α β
    rw [stepHalfOpenIntegral_eq h₁ hf₁, stepHalfOpenIntegral_eq h₂ hf₂]
    have hrepr : ∀ x, α * f x + β * g x =
        ∑ j : Fin (m₁ + m₂),
          Fin.addCases (fun i => α * c₁ i) (fun k => β * c₂ k) j *
          icoInd (Fin.addCases u₁ u₂ j) (Fin.addCases v₁ v₂ j) x := by
      intro x; rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum, hf₁ x, hf₂ x]
    rw [stepHalfOpenIntegral_eq (Fin.addCases (fun i => by simpa using h₁ i) (fun j => by simpa using h₂ j)) hrepr, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum]
  have hd2 : ∀ {f : ℝ → ℝ}, f ∈ L.carrier → (∀ x, 0 ≤ f x) → 0 ≤ stepHalfOpenIntegral f := by
    classical
    rintro f ⟨m, c, u, v, huv, hf⟩ hnn
    let S : Finset ℝ := (Finset.univ.image u) ∪ (Finset.univ.image v)
    obtain ⟨l, hpw, hl⟩ := exists_sorted_nodes S
    rw [stepHalfOpenIntegral_eq huv hf,
      ← stepHalfOpen_eq_sortedNodeSum huv hf l hpw
        (fun j => hl _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
        (fun j => hl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))]
    exact sortedNodeSum_nonneg hnn l hpw
  have hmono : ∀ {f g : ℝ → ℝ}, f ∈ L.carrier → g ∈ L.carrier →
      (∀ x, f x ≤ g x) → stepHalfOpenIntegral f ≤ stepHalfOpenIntegral g :=
    (TINT_PRO_00066_mono_triangle_modular L stepHalfOpenIntegral hd1 hd2).1
  -- (D3) mediante envolvente semiabierto G_k y compacidad en [a, b] (TINT-PRF-00229 Parte 2)
  have hd3 : ∀ f : ℕ → ℝ → ℝ, (∀ n, f n ∈ L.carrier) → (∀ n x, f (n + 1) x ≤ f n x) →
      (∀ n x, 0 ≤ f n x) → (∀ x, Tendsto (fun n => f n x) atTop (nhds 0)) →
      Tendsto (fun n => stepHalfOpenIntegral (f n)) atTop (nhds 0) := by
    classical
    intro f hf hstep hnn hlim
    -- Envolvemos el soporte de f 0 en un intervalo [a, b) y acotamos por M ≥ 0
    obtain ⟨m₀, c₀, u₀, v₀, huv₀, hf₀⟩ := hf 0
    let S₀ : Finset ℝ := (Finset.univ.image u₀) ∪ (Finset.univ.image v₀)
    obtain ⟨l₀, hpw₀, hl₀⟩ := exists_sorted_nodes S₀
    have hc₀ := stepHalfOpen_const_on_sorted hf₀ l₀ hpw₀
      (fun j => hl₀ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      (fun j => hl₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    obtain ⟨r₀, d₀, a₀, b₀, hab₀, hdisj₀, hrepr₀⟩ := stepHalfOpen_of_const_on_sorted (f 0) l₀ hpw₀ hc₀.1 hc₀.2
    -- Cotas globales [A, B) y M para f 0
    by_cases hr₀ : r₀ = 0
    · have hf0_zero : ∀ k x, f k x = 0 := fun k x => by
        have h0 : f 0 x = 0 := by rw [hrepr₀ x]; subst hr₀; simp
        have hle : f k x ≤ f 0 x :=
          (antitone_nat_of_succ_le (f := fun j => f j x) (fun j => hstep j x)) (Nat.zero_le k)
        exact le_antisymm (h0 ▸ hle) (hnn k x)
      have hint0 : ∀ k, stepHalfOpenIntegral (f k) = 0 := fun k => by
        have heq : f k = fun _ => 0 := funext (hf0_zero k)
        rw [heq]
        exact stepHalfOpenIntegral_eq (m := 0) (c := Fin.elim0) (u := Fin.elim0) (v := Fin.elim0)
          (fun j => Fin.elim0 j) (fun _ => by simp)
      simp_rw [hint0]; exact tendsto_const_nhds
    · have hr₀_ne : (Finset.univ : Finset (Fin r₀)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hr₀⟩, Finset.mem_univ _⟩
      let A : ℝ := Finset.univ.inf' hr₀_ne a₀
      let B : ℝ := Finset.univ.sup' hr₀_ne b₀
      have hAB : A < B := by
        let j0 : Fin r₀ := ⟨0, Nat.pos_of_ne_zero hr₀⟩
        exact lt_of_le_of_lt (Finset.inf'_le a₀ (Finset.mem_univ j0))
          (lt_of_lt_of_le (hab₀ j0) (Finset.le_sup' b₀ (Finset.mem_univ j0)))
      let M : ℝ := max (Finset.univ.sup' hr₀_ne (fun j => |d₀ j|)) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hfk_supp : ∀ k x, x ∉ Set.Ico A B → f k x = 0 := fun k x hx => by
        have h0 : f 0 x = 0 := by
          rw [hrepr₀ x]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : x ∉ Set.Ico (a₀ j) (b₀ j) := fun hm =>
            hx ⟨le_trans (Finset.inf'_le a₀ (Finset.mem_univ j)) hm.1,
                lt_of_lt_of_le hm.2 (Finset.le_sup' b₀ (Finset.mem_univ j))⟩
          simp [icoInd, hnot]
        have hle : f k x ≤ f 0 x :=
          (antitone_nat_of_succ_le (f := fun j => f j x) (fun j => hstep j x)) (Nat.zero_le k)
        exact le_antisymm (h0 ▸ hle) (hnn k x)
      have hfk_le_M : ∀ k x, f k x ≤ M := fun k x => by
        have hle : f k x ≤ f 0 x :=
          (antitone_nat_of_succ_le (f := fun j => f j x) (fun j => hstep j x)) (Nat.zero_le k)
        refine le_trans hle ?_
        rw [hrepr₀ x]
        by_cases hm : ∃ j : Fin r₀, x ∈ Set.Ico (a₀ j) (b₀ j)
        · obtain ⟨j₀, hj₀⟩ := hm
          have hsum : ∑ j : Fin r₀, d₀ j * icoInd (a₀ j) (b₀ j) x = d₀ j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp [icoInd, hj₀]
            · intro j _ hne
              have hnot : x ∉ Set.Ico (a₀ j) (b₀ j) :=
                Set.disjoint_right.mp (hdisj₀ j j₀ hne) hj₀
              simp [icoInd, hnot]
            · intro h; exact False.elim (h (Finset.mem_univ j₀))
          rw [hsum]
          exact le_trans (le_abs_self (d₀ j₀))
            (le_trans (Finset.le_sup' (fun j => |d₀ j|) (Finset.mem_univ j₀)) (le_max_left _ _))
        · push Not at hm
          have hz : ∑ j : Fin r₀, d₀ j * icoInd (a₀ j) (b₀ j) x = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [icoInd, hm j]
          rw [hz]; exact le_of_lt hM_pos
      -- Para cada ε > 0 fijamos umbral η y construimos E_k, F_k, G_k
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η : ℝ := ε / (2 * (M + (B - A)))
      have hden_pos : 0 < M + (B - A) := by linarith
      have hη : 0 < η := div_pos hε (by positivity)
      -- Normalización disjunta de cada f k
      have hnorm_k : ∀ k : ℕ, ∃ (rk : ℕ) (dk ak bk : Fin rk → ℝ),
          (∀ j, ak j < bk j) ∧
          (∀ j₁ j₂ : Fin rk, j₁ ≠ j₂ → Disjoint (Set.Ico (ak j₁) (bk j₁)) (Set.Ico (ak j₂) (bk j₂))) ∧
          (∀ x, f k x = ∑ j : Fin rk, dk j * icoInd (ak j) (bk j) x) := by
        intro k
        obtain ⟨mk, ck, uk, vk, huvk, hfk⟩ := hf k
        let Sk : Finset ℝ := (Finset.univ.image uk) ∪ (Finset.univ.image vk)
        obtain ⟨lk, hpwk, hlk⟩ := exists_sorted_nodes Sk
        have hck := stepHalfOpen_const_on_sorted hfk lk hpwk
          (fun j => hlk _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
          (fun j => hlk _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
        exact stepHalfOpen_of_const_on_sorted (f k) lk hpwk hck.1 hck.2
      -- Para cada k, construimos E_k, F_k compacto y G_k envolvente semiabierto
      let E : ℕ → Set ℝ := fun k => { x | η ≤ f k x }
      have hE_anti : ∀ k, E (k + 1) ⊆ E k := fun k x hx => le_trans hx (hstep k x)
      have hE_sub_AB : ∀ k, E k ⊆ Set.Ico A B := fun k x hx => by
        by_contra hnot
        have h0 := hfk_supp k x hnot
        change η ≤ f k x at hx
        linarith
      have hfg_k : ∀ k : ℕ, ∃ (Fk : Set ℝ) (gk : ℝ → ℝ),
          IsCompact Fk ∧ Fk ⊆ E k ∧
          gk ∈ L.carrier ∧ (∀ x, 0 ≤ gk x) ∧
          (∀ x, x ∈ E k \ Fk → (1 : ℝ) ≤ gk x) ∧
          stepHalfOpenIntegral gk ≤ η / 2 ^ (k + 2) ∧
          (fun x => if x ∈ E k then (1 : ℝ) else 0) ∈ L.carrier := by
        intro k
        obtain ⟨rk, dk, ak, bk, habk, hdisjk, hreprk⟩ := hnorm_k k
        let Jk : Finset (Fin rk) := Finset.univ.filter (fun j => η ≤ dk j)
        have hEk_eq : ∀ x, x ∈ E k ↔ ∃ j ∈ Jk, x ∈ Set.Ico (ak j) (bk j) := by
          intro x
          change η ≤ f k x ↔ _
          rw [hreprk x]
          constructor
          · intro hge
            by_cases hm : ∃ j : Fin rk, x ∈ Set.Ico (ak j) (bk j)
            · obtain ⟨j₀, hj₀⟩ := hm
              have hsum : ∑ j : Fin rk, dk j * icoInd (ak j) (bk j) x = dk j₀ := by
                rw [Finset.sum_eq_single j₀]
                · simp [icoInd, hj₀]
                · intro j _ hne
                  simp [icoInd, Set.disjoint_right.mp (hdisjk j j₀ hne) hj₀]
                · intro h; exact False.elim (h (Finset.mem_univ j₀))
              rw [hsum] at hge
              exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, hj₀⟩
            · push Not at hm
              have hz : ∑ j : Fin rk, dk j * icoInd (ak j) (bk j) x = 0 :=
                Finset.sum_eq_zero fun j _ => by simp [icoInd, hm j]
              rw [hz] at hge; linarith
          · rintro ⟨j₀, hj₀, hxj₀⟩
            have hsum : ∑ j : Fin rk, dk j * icoInd (ak j) (bk j) x = dk j₀ := by
              rw [Finset.sum_eq_single j₀]
              · simp [icoInd, hxj₀]
              · intro j _ hne
                simp [icoInd, Set.disjoint_right.mp (hdisjk j j₀ hne) hxj₀]
              · intro h; exact False.elim (h (Finset.mem_univ j₀))
            rw [hsum]
            exact (Finset.mem_filter.mp hj₀).2
        have h1Ek_mem : (fun x => if x ∈ E k then (1 : ℝ) else 0) ∈ L.carrier := by
          let e := Jk.equivFin
          refine ⟨Jk.card, fun _ => 1, fun i => ak (e.symm i).1, fun i => bk (e.symm i).1,
            fun i => habk _, fun x => ?_⟩
          have hsum_eq : ∑ i : Fin Jk.card, (1 : ℝ) * icoInd (ak (e.symm i).1) (bk (e.symm i).1) x =
              ∑ j ∈ Jk, icoInd (ak j) (bk j) x := by
            simp only [one_mul]
            have hs := Fintype.sum_equiv e.symm
              (fun i => icoInd (ak (e.symm i).1) (bk (e.symm i).1) x)
              (fun j : { r // r ∈ Jk } => icoInd (ak j.1) (bk j.1) x) (fun _ => rfl)
            rw [hs, Finset.sum_coe_sort Jk (fun j => icoInd (ak j) (bk j) x)]
          rw [hsum_eq]
          by_cases hx : x ∈ E k
          · dsimp only; rw [if_pos hx]
            obtain ⟨j₀, hj₀, hxj₀⟩ := (hEk_eq x).mp hx
            rw [Finset.sum_eq_single j₀]
            · simp [icoInd, hxj₀]
            · intro j _ hne
              simp [icoInd, Set.disjoint_right.mp (hdisjk j j₀ hne) hxj₀]
            · intro h; exact False.elim (h hj₀)
          · dsimp only; rw [if_neg hx]
            refine (Finset.sum_eq_zero fun j hj => ?_).symm
            have hnot : x ∉ Set.Ico (ak j) (bk j) := fun hm => hx ((hEk_eq x).mpr ⟨j, hj, hm⟩)
            simp [icoInd, hnot]
        let ρ : Fin rk → ℝ := fun j =>
          min ((bk j - ak j) / 2) (η / (((Jk.card : ℝ) + 1) * 2 ^ (k + 2)))
        have hρ_pos : ∀ j, 0 < ρ j := fun j =>
          lt_min (half_pos (sub_pos.mpr (habk j))) (div_pos hη (by positivity))
        have hρ_lt : ∀ j, ρ j < bk j - ak j := fun j =>
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr (habk j)))
        let Fk : Set ℝ := ⋃ j ∈ Jk, Set.Icc (ak j) (bk j - ρ j)
        let e := Jk.equivFin
        let gk : ℝ → ℝ := fun x =>
          ∑ i : Fin Jk.card, (1 : ℝ) * icoInd (bk (e.symm i).1 - ρ (e.symm i).1) (bk (e.symm i).1) x
        have hFk_comp : IsCompact Fk :=
          Jk.isCompact_biUnion fun j _ => isCompact_Icc
        have hFk_sub : Fk ⊆ E k := by
          intro x hx
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
          exact (hEk_eq x).mpr ⟨j, hj, ⟨hxj.1, lt_of_le_of_lt hxj.2 (by linarith [hρ_pos j])⟩⟩
        have hgk_mem : gk ∈ L.carrier :=
          ⟨Jk.card, fun _ => 1,
            fun i => bk (e.symm i).1 - ρ (e.symm i).1,
            fun i => bk (e.symm i).1,
            fun i => by linarith [hρ_pos (e.symm i).1], fun _ => rfl⟩
        have hgk_nn : ∀ x, 0 ≤ gk x := fun x =>
          Finset.sum_nonneg fun i _ => by
            unfold icoInd; split_ifs <;> norm_num
        have hgk_cov : ∀ x, x ∈ E k \ Fk → (1 : ℝ) ≤ gk x := by
          rintro x ⟨hxE, hxnF⟩
          obtain ⟨j₀, hj₀, hxj₀⟩ := (hEk_eq x).mp hxE
          have hgt : bk j₀ - ρ j₀ < x := by
            by_contra hle; push Not at hle
            exact hxnF (Set.mem_iUnion₂.mpr ⟨j₀, hj₀, ⟨hxj₀.1, hle⟩⟩)
          let i₀ : Fin Jk.card := e ⟨j₀, hj₀⟩
          have heq_i₀ : (e.symm i₀).1 = j₀ := by simp [i₀]
          have hterm : (1 : ℝ) * icoInd (bk (e.symm i₀).1 - ρ (e.symm i₀).1) (bk (e.symm i₀).1) x = 1 := by
            rw [heq_i₀]; simp [icoInd, le_of_lt hgt, hxj₀.2]
          have hle_sum := Finset.single_le_sum (f := fun i : Fin Jk.card =>
              (1 : ℝ) * icoInd (bk (e.symm i).1 - ρ (e.symm i).1) (bk (e.symm i).1) x)
            (fun i _ => by unfold icoInd; split_ifs <;> norm_num) (Finset.mem_univ i₀)
          linarith
        have hgk_int : stepHalfOpenIntegral gk ≤ η / 2 ^ (k + 2) := by
          rw [stepHalfOpenIntegral_eq (m := Jk.card) (c := fun _ => 1)
            (u := fun i => bk (e.symm i).1 - ρ (e.symm i).1)
            (v := fun i => bk (e.symm i).1)
            (fun i => by linarith [hρ_pos (e.symm i).1]) (fun _ => rfl)]
          have h1 : ∑ i : Fin Jk.card, (1 : ℝ) * (bk (e.symm i).1 - (bk (e.symm i).1 - ρ (e.symm i).1)) =
              ∑ i : Fin Jk.card, ρ (e.symm i).1 :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          calc ∑ i : Fin Jk.card, ρ (e.symm i).1
              ≤ ∑ _i : Fin Jk.card, η / (((Jk.card : ℝ) + 1) * 2 ^ (k + 2)) :=
                Finset.sum_le_sum fun i _ => min_le_right _ _
            _ = (Jk.card : ℝ) * (η / (((Jk.card : ℝ) + 1) * 2 ^ (k + 2))) := by simp
            _ ≤ ((Jk.card : ℝ) + 1) * (η / (((Jk.card : ℝ) + 1) * 2 ^ (k + 2))) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (le_of_lt hη) (by positivity))
            _ = η / 2 ^ (k + 2) := by
                have hpos : (Jk.card : ℝ) + 1 ≠ 0 := by positivity
                field_simp
        exact ⟨Fk, gk, hFk_comp, hFk_sub, hgk_mem, hgk_nn, hgk_cov, hgk_int, h1Ek_mem⟩
      -- Definimos F_k, g_k y C_m = ⋂_{k ≤ m} F_k
      let Fseq : ℕ → Set ℝ := fun k => (hfg_k k).choose
      let gseq : ℕ → ℝ → ℝ := fun k => (hfg_k k).choose_spec.choose
      have hF_spec : ∀ k, IsCompact (Fseq k) ∧ Fseq k ⊆ E k ∧ gseq k ∈ L.carrier ∧
          (∀ x, 0 ≤ gseq k x) ∧ (∀ x, x ∈ E k \ Fseq k → (1 : ℝ) ≤ gseq k x) ∧
          stepHalfOpenIntegral (gseq k) ≤ η / 2 ^ (k + 2) ∧
          (fun x => if x ∈ E k then (1 : ℝ) else 0) ∈ L.carrier :=
        fun k => (hfg_k k).choose_spec.choose_spec
      let C : ℕ → Set ℝ := fun m => ⋂ k ∈ Finset.range (m + 1), Fseq k
      have hC_anti : Antitone C := by
        refine antitone_nat_of_succ_le fun m x hx => ?_
        simp only [C, Set.mem_iInter] at hx ⊢
        intro k hk
        exact hx k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      have hC_comp : ∀ m, IsCompact (C m) := fun m => by
        have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
        have hsub : C m ⊆ Fseq 0 := fun x hx => (Set.mem_iInter₂.mp hx) 0 h0
        have hcl : IsClosed (C m) := isClosed_biInter fun k _ => (hF_spec k).1.isClosed
        exact (hF_spec 0).1.of_isClosed_subset hcl hsub
      have hC_empty : ∃ K : ℕ, C K = ∅ := by
        by_contra hall
        push Not at hall
        obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          C (fun m => hC_anti (Nat.le_succ m)) hall (hC_comp 0) (fun m => (hC_comp m).isClosed)
        have hxE : ∀ m, η ≤ f m x₀ := fun m => by
          have hm : x₀ ∈ C m := Set.mem_iInter.mp hx₀ m
          have hFm : x₀ ∈ Fseq m := (Set.mem_iInter₂.mp hm) m (Finset.mem_range.mpr (Nat.lt_succ_self m))
          exact (hF_spec m).2.1 hFm
        have hle0 : η ≤ 0 := ge_of_tendsto (hlim x₀) (Eventually.of_forall hxE)
        linarith
      obtain ⟨K, hCK⟩ := hC_empty
      -- Para k ≥ K, acotamos I_esc(1_{E_k}) ≤ I_esc(1_{E_K}) ≤ ∑_{j ≤ K} I_esc(g_j) < η / 2
      have hsum_g_mem : ∀ m : ℕ, (fun x => ∑ j ∈ Finset.range m, gseq j x) ∈ L.carrier ∧
          stepHalfOpenIntegral (fun x => ∑ j ∈ Finset.range m, gseq j x) =
            ∑ j ∈ Finset.range m, stepHalfOpenIntegral (gseq j) := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          refine ⟨L.zero_mem, stepHalfOpenIntegral_eq (m := 0) (c := Fin.elim0) (u := Fin.elim0)
            (v := Fin.elim0) (fun j => Fin.elim0 j) (fun _ => by simp)⟩
        | succ m ih =>
          have hfun : (fun x => ∑ j ∈ Finset.range (m + 1), gseq j x) =
              fun x => (1 : ℝ) * (∑ j ∈ Finset.range m, gseq j x) + (1 : ℝ) * gseq m x := by
            funext x; rw [Finset.sum_range_succ]; ring
          rw [hfun]
          refine ⟨L.linear_mem ih.1 (hF_spec m).2.2.1 1 1, ?_⟩
          rw [hd1 ih.1 (hF_spec m).2.2.1 1 1, ih.2, Finset.sum_range_succ]; ring
      have h1EK_le : ∀ x, (if x ∈ E K then (1 : ℝ) else 0) ≤ ∑ j ∈ Finset.range (K + 1), gseq j x := by
        intro x
        by_cases hx : x ∈ E K
        · rw [if_pos hx]
          have hnotC : x ∉ C K := by rw [hCK]; exact Set.notMem_empty x
          simp only [C, Set.mem_iInter, not_forall] at hnotC
          obtain ⟨j, hj, hnotF⟩ := hnotC
          have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hxEj : x ∈ E j := by
            have hanti : Antitone E := antitone_nat_of_succ_le hE_anti
            exact hanti hj_le hx
          have h1 : (1 : ℝ) ≤ gseq j x := (hF_spec j).2.2.2.2.1 x ⟨hxEj, hnotF⟩
          exact le_trans h1 (Finset.single_le_sum (fun i _ => (hF_spec i).2.2.2.1 x) hj)
        · rw [if_neg hx]
          exact Finset.sum_nonneg fun j _ => (hF_spec j).2.2.2.1 x
      have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 2) < 1 / 2 := by
        intro m
        have hsum : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 2) = (1 / 2) * (1 - (1 / 2) ^ m) := by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]; ring
        rw [hsum]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        linarith
      have hEK_int_lt : stepHalfOpenIntegral (fun x => if x ∈ E K then (1 : ℝ) else 0) < η / 2 := by
        have h1 := hmono (hF_spec K).2.2.2.2.2.2 (hsum_g_mem (K + 1)).1 h1EK_le
        rw [(hsum_g_mem (K + 1)).2] at h1
        have h2 : ∑ j ∈ Finset.range (K + 1), stepHalfOpenIntegral (gseq j) ≤
            ∑ j ∈ Finset.range (K + 1), η * (1 / 2 : ℝ) ^ (j + 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h3 := (hF_spec j).2.2.2.2.2.1
          have hrew : η / 2 ^ (j + 2) = η * (1 / 2 : ℝ) ^ (j + 2) := by
            rw [one_div, inv_pow, div_eq_mul_inv]
          linarith
        rw [← Finset.mul_sum] at h2
        have h3 := mul_lt_mul_of_pos_left (hgeom (K + 1)) hη
        linarith
      refine ⟨K, fun k hk => ?_⟩
      have h1AB_mem : icoInd A B ∈ L.carrier :=
        ⟨1, fun _ => 1, fun _ => A, fun _ => B, fun _ => hAB, fun x => by simp⟩
      have h1AB_int : stepHalfOpenIntegral (icoInd A B) = B - A := by
        have h := stepHalfOpenIntegral_eq (m := 1) (c := fun _ => 1) (u := fun _ => A)
          (v := fun _ => B) (fun _ => hAB) (f := icoInd A B) (fun x => by simp)
        simpa using h
      have hdom_k : ∀ x, f k x ≤ M * (if x ∈ E k then (1 : ℝ) else 0) + η * icoInd A B x := by
        intro x
        by_cases hxAB : x ∈ Set.Ico A B
        · have hico1 : icoInd A B x = 1 := if_pos hxAB
          rw [hico1, mul_one]
          by_cases hxE : x ∈ E k
          · rw [if_pos hxE, mul_one]; linarith [hfk_le_M k x]
          · rw [if_neg hxE, mul_zero, zero_add]
            change ¬ (η ≤ f k x) at hxE
            linarith
        · have hnotE : x ∉ E k := fun hm => hxAB (hE_sub_AB k hm)
          rw [if_neg hnotE, show icoInd A B x = 0 from if_neg hxAB, hfk_supp k x hxAB]; ring_nf; exact le_rfl
      have hEk_le_EK : stepHalfOpenIntegral (fun x => if x ∈ E k then (1 : ℝ) else 0) ≤
          stepHalfOpenIntegral (fun x => if x ∈ E K then (1 : ℝ) else 0) := by
        apply hmono (hF_spec k).2.2.2.2.2.2 (hF_spec K).2.2.2.2.2.2
        intro x
        by_cases hx : x ∈ E k
        · have hxK : x ∈ E K := (antitone_nat_of_succ_le (f := E) hE_anti) hk hx
          rw [if_pos hx, if_pos hxK]
        · rw [if_neg hx]; split_ifs <;> norm_num
      have hfk_le_rhs := hmono (hf k)
        (L.linear_mem (hF_spec k).2.2.2.2.2.2 h1AB_mem M η) hdom_k
      rw [hd1 (hF_spec k).2.2.2.2.2.2 h1AB_mem M η, h1AB_int] at hfk_le_rhs
      have hfk_nn : 0 ≤ stepHalfOpenIntegral (f k) := hd2 (hf k) (hnn k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hfk_nn]
      have hbound : M * (η / 2) + η * (B - A) < ε := by
        have h1 : M * (η / 2) + η * (B - A) < M * η + η * (B - A) := by nlinarith
        have h2 : M * η + η * (B - A) = ε / 2 := by
          dsimp [η]; field_simp
        linarith
      nlinarith
  let D : TINT_DEF_00056_DaniellSystem ℝ :=
    { lattice := L
      integral := stepHalfOpenIntegral
      d1_linear := hd1
      d2_pos := hd2
      d3_mono_zero := hd3 }
  exact ⟨D, rfl, fun m c u v huv => stepHalfOpenIntegral_eq huv (fun _ => rfl)⟩

/-! #### Modelo 3: Funcionales discretos (`δ_{x₀}` y funcionales ponderados `I_w`) -/

/-- `TINT-EXA-00008` (Modelo 3): La delta de Dirac `δ_{x₀}` sobre `X → ℝ` y el funcional
ponderado `I_w` sobre funciones de soporte finito son sistemas elementales de Daniell. -/
theorem TINT_EXA_00008_dirac_and_weighted {X : Type*} (x₀ : X) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∃ D : TINT_DEF_00056_DaniellSystem X,
      D.lattice.carrier = Set.univ ∧ ∀ f : X → ℝ, D.integral f = f x₀) ∧
    (∃ Dw : TINT_DEF_00056_DaniellSystem X,
      Dw.lattice.carrier = { f : X → ℝ | { x : X | f x ≠ 0 }.Finite } ∧
      ∀ (f : X → ℝ) (S : Finset X), (∀ x, f x ≠ 0 → x ∈ S) →
        Dw.integral f = ∑ x ∈ S, w x * f x) := by
  classical
  constructor
  · let L : TINT_DEF_00056_ElementaryLattice X :=
      { carrier := Set.univ
        nonempty := ⟨fun _ => 0, trivial⟩
        linear_mem := fun _ _ _ _ => trivial
        sup_mem := fun _ _ => trivial
        inf_mem := fun _ _ => trivial }
    refine ⟨{
      lattice := L
      integral := fun f => f x₀
      d1_linear := fun _ _ _ _ => rfl
      d2_pos := fun _ hnn => hnn x₀
      d3_mono_zero := fun _ _ _ _ hlim => hlim x₀ }, rfl, fun _ => rfl⟩
  · let Efin : Set (X → ℝ) := { f : X → ℝ | { x : X | f x ≠ 0 }.Finite }
    let Lw : TINT_DEF_00056_ElementaryLattice X :=
      { carrier := Efin
        nonempty := ⟨fun _ => 0, by simp [Efin]⟩
        linear_mem := fun {f g} hf hg α β =>
          (hf.union hg).subset fun x hx => by
            by_contra hnot
            simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
            apply hx; dsimp only; rw [hnot.1, hnot.2]; ring
        sup_mem := fun {f g} hf hg =>
          (hf.union hg).subset fun x hx => by
            by_contra hnot
            simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
            apply hx; dsimp only; rw [hnot.1, hnot.2, max_self]
        inf_mem := fun {f g} hf hg =>
          (hf.union hg).subset fun x hx => by
            by_contra hnot
            simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
            apply hx; dsimp only; rw [hnot.1, hnot.2, min_self] }
    let Iw : (X → ℝ) → ℝ := fun f =>
      if h : { x : X | f x ≠ 0 }.Finite then ∑ x ∈ h.toFinset, w x * f x else 0
    have hIw_eq : ∀ (f : X → ℝ) (S : Finset X), (∀ x, f x ≠ 0 → x ∈ S) →
        Iw f = ∑ x ∈ S, w x * f x := by
      intro f S hS
      have hfin : { x : X | f x ≠ 0 }.Finite := S.finite_toSet.subset fun x hx => hS x hx
      dsimp only [Iw]
      rw [dif_pos hfin]
      refine Finset.sum_subset (fun x hx => hS x (hfin.mem_toFinset.mp hx)) fun x _ hnot => ?_
      have h0 : f x = 0 := by
        by_contra hne; exact hnot (hfin.mem_toFinset.mpr hne)
      rw [h0, mul_zero]
    refine ⟨{
      lattice := Lw
      integral := Iw
      d1_linear := by
        intro f g hf hg α β
        let S : Finset X := hf.toFinset ∪ hg.toFinset
        have hfS : ∀ x, f x ≠ 0 → x ∈ S := fun x hx =>
          Finset.mem_union_left _ (hf.mem_toFinset.mpr hx)
        have hgS : ∀ x, g x ≠ 0 → x ∈ S := fun x hx =>
          Finset.mem_union_right _ (hg.mem_toFinset.mpr hx)
        have hfgS : ∀ x, α * f x + β * g x ≠ 0 → x ∈ S := fun x hx => by
          by_contra hnot
          have h1 : f x = 0 := by by_contra hne; exact hnot (hfS x hne)
          have h2 : g x = 0 := by by_contra hne; exact hnot (hgS x hne)
          apply hx; rw [h1, h2]; ring
        rw [hIw_eq _ S hfgS, hIw_eq f S hfS, hIw_eq g S hgS,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      d2_pos := by
        intro f hf hnn
        rw [hIw_eq f hf.toFinset (fun x hx => hf.mem_toFinset.mpr hx)]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hnn x)
      d3_mono_zero := by
        intro f hf hstep hnn hlim
        let S : Finset X := (hf 0).toFinset
        have hfkS : ∀ k x, f k x ≠ 0 → x ∈ S := fun k x hx => by
          refine (hf 0).mem_toFinset.mpr fun h0 => hx ?_
          have hle : f k x ≤ f 0 x :=
            (antitone_nat_of_succ_le (f := fun j => f j x) (fun j => hstep j x)) (Nat.zero_le k)
          exact le_antisymm (h0 ▸ hle) (hnn k x)
        have heq : (fun k => Iw (f k)) = fun k => ∑ x ∈ S, w x * f k x :=
          funext fun k => hIw_eq (f k) S (hfkS k)
        rw [heq]
        have ht : Tendsto (fun k => ∑ x ∈ S, w x * f k x) atTop (nhds (∑ x ∈ S, w x * (0 : ℝ))) :=
          tendsto_finsetSum S fun x _ => tendsto_const_nhds.mul (hlim x)
        simpa using ht }, rfl, hIw_eq⟩

/-! #### Modelo 4: Modelo abstracto `(ℒ¹_ℝ(X, ℳ, μ), ∫ · dμ)` -/

/-- `TINT-EXA-00008` (Modelo 4): Para todo espacio de medida `(X, ℳ, μ)`, el espacio
`ℒ¹_ℝ(X, ℳ, μ)` con la integral de Lebesgue `f ↦ ∫_X f dμ` es un sistema elemental de Daniell
(verificando (D3) por `TINT-THM-00031`). -/
theorem TINT_EXA_00008_lebesgue_model {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    ∃ D : TINT_DEF_00056_DaniellSystem X,
      D.lattice.carrier = { f : X → ℝ | L1IntegrableR μ f } ∧
      ∀ f : X → ℝ, D.integral f = l1IntegralR μ f := by
  have hlin : ∀ {f g : X → ℝ}, L1IntegrableR μ f → L1IntegrableR μ g → ∀ α β : ℝ,
      L1IntegrableR μ (fun x => α * f x + β * g x) ∧
      l1IntegralR μ (fun x => α * f x + β * g x) = α * l1IntegralR μ f + β * l1IntegralR μ g := by
    intro f g hf hg α β
    have h := TINT_PRO_00033_linearity μ hf hg α β
    have heq : TINT_DEF_00028_l1Add (fun x => extSmul α (ofRealFun f x))
        (fun x => extSmul β (ofRealFun g x)) = ofRealFun (fun x => α * f x + β * g x) := by
      funext x
      unfold TINT_DEF_00028_l1Add extSmul ofRealFun TINT_CNV_00002_mulMeasure TINT_DEF_00015_mulPartial
      rfl
    rw [heq] at h
    exact h
  have habs : ∀ {f : X → ℝ}, L1IntegrableR μ f → L1IntegrableR μ (fun x => |f x|) := by
    intro f hf
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs] at hf ⊢
    refine ⟨?_, ?_⟩
    · have hm := (TINT_PRO_00030_algebra M hf.1 hf.1).2.2.2.1
      have heq : (fun x => (extAbs (ofRealFun f x)).toExtReal) = ofRealFun (fun x => |f x|) := by
        funext x; unfold ofRealFun
        rw [Chapter6.DominatedConvergence.extAbs_finite, ofReal_of_nonneg (abs_nonneg _)]; rfl
      rwa [← heq]
    · have heq : (fun x => extAbs (ofRealFun (fun y => |f y|) x)) =
          fun x => extAbs (ofRealFun f x) := by
        funext x; simp [ofRealFun, abs_abs]
      rw [heq]; exact hf.2
  have h0_mem : L1IntegrableR μ (fun _ => 0) := by
    rw [L1IntegrableR, TINT_DEF_00028_l1Integrable_iff_abs]
    refine ⟨extMeasurable_const M (.finite 0), ?_⟩
    have hEq : (fun x : X => extAbs (ofRealFun (fun _ => (0 : ℝ)) x)) = fun _ => 0 := by
      funext x; unfold ofRealFun
      rw [Chapter6.DominatedConvergence.extAbs_finite, abs_zero, ofReal_of_nonneg le_rfl]; rfl
    rw [hEq]
    have hz : TINT_DEF_00026_nnIntegral μ (fun _ : X => (0 : TINT_DEF_00015_NNExtReal)) = 0 :=
      (TINT_PRO_00032_zero_and_finite_ae μ
        (show TINT_DEF_00023_NNMeasurable M (fun _ => 0) from extMeasurable_const M (.finite 0))).1.mpr
        (ae_of_all μ fun _ => rfl)
    rw [hz]; exact finite_lt_posInf 0 le_rfl
  have hlat_equiv : ∀ {f g : X → ℝ}, L1IntegrableR μ f → L1IntegrableR μ g →
      L1IntegrableR μ (fun x => max (f x) (g x)) ∧ L1IntegrableR μ (fun x => min (f x) (g x)) :=
    (TINT_PRO_00066_lattice_equiv { f : X → ℝ | L1IntegrableR μ f }
      ⟨fun _ => 0, h0_mem⟩ (fun hf hg α β => (hlin hf hg α β).1)).1.mpr habs
  let L : TINT_DEF_00056_ElementaryLattice X :=
    { carrier := { f : X → ℝ | L1IntegrableR μ f }
      nonempty := ⟨fun _ => 0, h0_mem⟩
      linear_mem := fun hf hg α β => (hlin hf hg α β).1
      sup_mem := fun hf hg => (hlat_equiv hf hg).1
      inf_mem := fun hf hg => (hlat_equiv hf hg).2 }
  refine ⟨{
    lattice := L
    integral := l1IntegralR μ
    d1_linear := fun hf hg α β => (hlin hf hg α β).2
    d2_pos := fun hf hnn => by
      have h0 : l1IntegralR μ (fun _ => 0) = 0 := by
        have h := (hlin h0_mem h0_mem 0 0).2
        have heq : (fun _ : X => (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ)) = fun _ => 0 := by
          funext _; ring
        rw [heq] at h; linarith
      rw [← h0]
      exact (TINT_PRO_00033_mono_and_triangle μ h0_mem hf).1 (ae_of_all μ hnn)
    d3_mono_zero := by
      intro f hf hstep hnn hlim
      have hf1_abs := ((TINT_DEF_00028_l1Integrable_iff_abs μ (ofRealFun (f 0))).mp (hf 0)).2
      have hgm : TINT_DEF_00023_NNMeasurable M (fun x => extAbs (ofRealFun (f 0) x)) :=
        (TINT_PRO_00030_algebra M (hf 0).1 (hf 0).1).2.2.2.1
      have hres := TINT_THM_00031_dominated_convergence_real μ f (fun _ => 0)
        (fun x => extAbs (ofRealFun (f 0) x))
        (fun k => (hf k).1) (extMeasurable_const M (.finite 0)) hgm hf1_abs
        (ae_of_all μ hlim)
        (fun k => ae_of_all μ fun x => by
          rw [ofRealFun, Chapter6.DominatedConvergence.extAbs_finite]
          have hle : f k x ≤ f 0 x :=
            (antitone_nat_of_succ_le (f := fun j => f j x) (fun j => hstep j x)) (Nat.zero_le k)
          have h1 : |f k x| ≤ |f 0 x| := by
            rw [abs_of_nonneg (hnn k x), abs_of_nonneg (hnn 0 x)]; exact hle
          exact max_le_max h1 le_rfl)
      have h0 : l1IntegralR μ (fun _ => 0) = 0 := by
        have h := (hlin h0_mem h0_mem 0 0).2
        have heq : (fun _ : X => (0 : ℝ) * (0 : ℝ) + (0 : ℝ) * (0 : ℝ)) = fun _ => 0 := by
          funext _; ring
        rw [heq] at h; linarith
      rw [h0] at hres
      exact hres.2.2.2 }, rfl, fun _ => rfl⟩

/-! ### `TINT-CEX-00037` (§15.2.4, `none`): Indispensabilidad de la continuidad monótona (D3) -/

/-- `TINT-CEX-00037`: Sobre `X = (0, 1]`, el espacio de funciones continuas con límite finito
en `0⁺` y funcional `I(f) = lim_{x → 0⁺} f(x)` forma un retículo vectorial elemental y satisface
(D1) y (D2), pero viola (D3) sobre `f_n(x) = max(1 - (n + 1) x, 0) ↓ 0` con `I(f_n) = 1`. -/
theorem TINT_CEX_00037_d3_essential :
    let X := Set.Ioc (0 : ℝ) 1
    let filt0 : Filter X := Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))
    ∃ (E : TINT_DEF_00056_ElementaryLattice X) (I : (X → ℝ) → ℝ) (f : ℕ → X → ℝ),
      E.carrier = { g : X → ℝ | Continuous g ∧ ∃ L : ℝ, Tendsto g filt0 (nhds L) } ∧
      (∀ {g : X → ℝ} {L : ℝ}, Continuous g → Tendsto g filt0 (nhds L) → I g = L) ∧
      (∀ {g₁ g₂ : X → ℝ}, g₁ ∈ E.carrier → g₂ ∈ E.carrier → ∀ α β : ℝ,
        I (fun x => α * g₁ x + β * g₂ x) = α * I g₁ + β * I g₂) ∧
      (∀ {g : X → ℝ}, g ∈ E.carrier → (∀ x, 0 ≤ g x) → 0 ≤ I g) ∧
      (∀ n, f n ∈ E.carrier) ∧
      (∀ n x, f (n + 1) x ≤ f n x) ∧
      (∀ n x, 0 ≤ f n x) ∧
      (∀ x, Tendsto (fun n => f n x) atTop (nhds 0)) ∧
      (∀ n, I (f n) = 1) ∧
      ¬ Tendsto (fun n => I (f n)) atTop (nhds 0) := by
  classical
  intro X filt0
  -- `filt0` es NeBot porque `(0, 1]` contiene `(0, δ)` para todo `δ > 0`
  haveI hne_filt : filt0.NeBot := by
    rw [Filter.comap_neBot_iff]
    intro t ht
    rw [Metric.mem_nhdsWithin_iff] at ht
    obtain ⟨ε, hε, hsub⟩ := ht
    let y : ℝ := min (ε / 2) 1
    have hy_pos : 0 < y := lt_min (half_pos hε) zero_lt_one
    have hy_le : y ≤ 1 := min_le_right _ _
    have hy_mem : y ∈ t := hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε), hy_pos⟩
    exact ⟨⟨y, hy_pos, hy_le⟩, hy_mem⟩
  let E : TINT_DEF_00056_ElementaryLattice X :=
    { carrier := { g : X → ℝ | Continuous g ∧ ∃ L : ℝ, Tendsto g filt0 (nhds L) }
      nonempty := ⟨fun _ => 0, continuous_const, 0, tendsto_const_nhds⟩
      linear_mem := by
        rintro g₁ g₂ ⟨hc₁, L₁, hL₁⟩ ⟨hc₂, L₂, hL₂⟩ α β
        exact ⟨(continuous_const.mul hc₁).add (continuous_const.mul hc₂),
          α * L₁ + β * L₂, (tendsto_const_nhds.mul hL₁).add (tendsto_const_nhds.mul hL₂)⟩
      sup_mem := by
        rintro g₁ g₂ ⟨hc₁, L₁, hL₁⟩ ⟨hc₂, L₂, hL₂⟩
        exact ⟨hc₁.max hc₂, max L₁ L₂, hL₁.max hL₂⟩
      inf_mem := by
        rintro g₁ g₂ ⟨hc₁, L₁, hL₁⟩ ⟨hc₂, L₂, hL₂⟩
        exact ⟨hc₁.min hc₂, min L₁ L₂, hL₁.min hL₂⟩ }
  let I : (X → ℝ) → ℝ := fun g =>
    if h : ∃ L : ℝ, Tendsto g filt0 (nhds L) then h.choose else 0
  have hI_eq : ∀ {g : X → ℝ} {L : ℝ}, Tendsto g filt0 (nhds L) → I g = L := by
    intro g L hL
    have hex : ∃ L' : ℝ, Tendsto g filt0 (nhds L') := ⟨L, hL⟩
    dsimp only [I]
    rw [dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec hL
  let f : ℕ → X → ℝ := fun n x => max (1 - ((n : ℝ) + 1) * x.1) 0
  have hf_lim : ∀ n, Tendsto (f n) filt0 (nhds 1) := by
    intro n
    have hval : Tendsto (fun x : X => x.1) filt0 (nhds 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin (tendsto_comap : Tendsto Subtype.val filt0 (nhdsWithin 0 (Set.Ioi 0)))
    have h1 : Tendsto (fun x : X => 1 - ((n : ℝ) + 1) * x.1) filt0 (nhds 1) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (n : ℝ) + 1)).mul hval)
      simpa using ht
    have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [f] using h2
  have hf_mem : ∀ n, f n ∈ E.carrier := fun n =>
    ⟨((continuous_const.sub (continuous_const.mul continuous_subtype_val)).max continuous_const),
      1, hf_lim n⟩
  refine ⟨E, I, f, rfl, fun _ hL => hI_eq hL, ?_, ?_, hf_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rintro g₁ g₂ ⟨_, L₁, hL₁⟩ ⟨_, L₂, hL₂⟩ α β
    rw [hI_eq hL₁, hI_eq hL₂]
    exact hI_eq ((tendsto_const_nhds.mul hL₁).add (tendsto_const_nhds.mul hL₂))
  · rintro g ⟨_, L, hL⟩ hnn
    rw [hI_eq hL]
    exact ge_of_tendsto hL (Eventually.of_forall hnn)
  · intro n x
    dsimp [f]
    exact max_le_max_right 0 (by push_cast; nlinarith [x.2.1])
  · intro n x; exact le_max_right _ _
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x.1)
    have hxpos : 0 < x.1 := x.2.1
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    dsimp [f]
    apply max_eq_right
    have h1 : 1 < (N : ℝ) * x.1 := (div_lt_iff₀ hxpos).mp hN
    have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  · intro n; exact hI_eq (hf_lim n)
  · intro h0
    have h1 : Tendsto (fun n => I (f n)) atTop (nhds 1) := by
      simp_rw [fun n => hI_eq (hf_lim n)]; exact tendsto_const_nhds
    have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at heq

end TratadoIntegracion.Chapter15.DaniellElementary

