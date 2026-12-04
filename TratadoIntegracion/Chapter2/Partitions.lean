import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter1.Exhaustion

/-!
# Capítulo 2 (§2.2) — Particiones, refinamientos y el teorema de Cauchy

Certificación formal de nivel `lean-structural` sobre `ℝ` para los tres
resultados de la Sección 2.2 del *Tratado de integración* (`TINT-C02 v1.0.0`):

- `TINT-DEF-00003` (`Definición 2.2.1`): partición de `[a, b]`, malla `‖P‖`,
  refinamiento `P ≼ P'`, partición etiquetada `(P, ξ)` y suma de
  Cauchy–Riemann `R(f, P, ξ)`;
- `TINT-LEM-00003` (`Lema 2.2.2`): suma telescópica de anchuras `= b - a`,
  particiones equidistantes `E_n` de malla arbitrariamente pequeña y
  refinamiento común único `P*` con `‖P*‖ ≤ min(‖P₁‖, ‖P₂‖)`;
- `TINT-THM-00005` (`Teorema 2.2.3`): teorema de Cauchy (existencia y unicidad
  del límite de sumas de Cauchy–Riemann para toda `f ∈ C([a, b])`, más
  realización del funcional de área admisible y aditivo `𝒜_C` sobre `C([a, b])`).
-/

namespace TratadoIntegracion.Chapter2.Partitions

open Filter Topology
open TratadoIntegracion.Chapter1.Exhaustion

/-! ## `TINT-DEF-00003` — Definición 2.2.1: Partición, malla, refinamiento y suma de Cauchy–Riemann -/

/-- `TINT-DEF-00003` (Definición 2.2.1 — Partición de un intervalo cerrado `[a, b]` con `a < b`).
Una partición queda unívocamente determinada por el conjunto finito `nodes` de sus nodos
ordenados estrictamente entre `a` y `b`. -/
@[ext]
structure TINT_DEF_00003_Partition (a b : ℝ) (hab : a < b) where
  nodes : Finset ℝ
  left_mem : a ∈ nodes
  right_mem : b ∈ nodes
  subset_Icc : ∀ x ∈ nodes, a ≤ x ∧ x ≤ b

namespace TINT_DEF_00003_Partition

variable {a b : ℝ} {hab : a < b}

/-- Toda partición de `[a, b]` (con `a < b`) tiene al menos 2 nodos (`a` y `b`). -/
lemma two_le_card (P : TINT_DEF_00003_Partition a b hab) : 2 ≤ P.nodes.card := by
  have hsub : ({a, b} : Finset ℝ) ⊆ P.nodes := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact P.left_mem
    · exact P.right_mem
  have hcard : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
  calc
    2 = ({a, b} : Finset ℝ).card := hcard.symm
    _ ≤ P.nodes.card := Finset.card_le_card hsub

/-- Número `n ≥ 1` de subintervalos de la partición `P`. -/
def n (P : TINT_DEF_00003_Partition a b hab) : ℕ :=
  P.nodes.card - 1

lemma one_le_n (P : TINT_DEF_00003_Partition a b hab) : 1 ≤ P.n := by
  have h2 := P.two_le_card
  dsimp only [n]
  omega

lemma n_pos (P : TINT_DEF_00003_Partition a b hab) : 0 < P.n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le_n

lemma card_eq (P : TINT_DEF_00003_Partition a b hab) : P.nodes.card = P.n + 1 := by
  have h2 := P.two_le_card
  dsimp only [n]
  omega

/-- Lista estrictamente creciente `(x_0, x_1, ..., x_n)` de los nodos de `P`. -/
noncomputable def pts (P : TINT_DEF_00003_Partition a b hab) : Fin (P.n + 1) ↪o ℝ :=
  P.nodes.orderEmbOfFin P.card_eq

lemma pts_strictMono (P : TINT_DEF_00003_Partition a b hab) : StrictMono P.pts :=
  P.pts.strictMono

lemma pts_mem (P : TINT_DEF_00003_Partition a b hab) (i : Fin (P.n + 1)) : P.pts i ∈ P.nodes :=
  Finset.orderEmbOfFin_mem P.nodes P.card_eq i

lemma range_pts (P : TINT_DEF_00003_Partition a b hab) : Set.range P.pts = (P.nodes : Set ℝ) :=
  Finset.range_orderEmbOfFin P.nodes P.card_eq

lemma exists_pts_eq (P : TINT_DEF_00003_Partition a b hab) {x : ℝ} (hx : x ∈ P.nodes) :
    ∃ i : Fin (P.n + 1), P.pts i = x := by
  have h : x ∈ Set.range P.pts := by
    rw [P.range_pts]
    exact hx
  exact h

lemma pts_zero (P : TINT_DEF_00003_Partition a b hab) : P.pts 0 = a := by
  have h1 : a ≤ P.pts 0 := (P.subset_Icc (P.pts 0) (P.pts_mem 0)).1
  obtain ⟨i, hi⟩ := P.exists_pts_eq P.left_mem
  have h2 : P.pts 0 ≤ a :=
    le_trans (P.pts_strictMono.monotone (Fin.zero_le i)) (le_of_eq hi)
  exact le_antisymm h2 h1

lemma pts_last (P : TINT_DEF_00003_Partition a b hab) : P.pts (Fin.last P.n) = b := by
  have h1 : P.pts (Fin.last P.n) ≤ b := (P.subset_Icc (P.pts (Fin.last P.n)) (P.pts_mem _)).2
  obtain ⟨i, hi⟩ := P.exists_pts_eq P.right_mem
  have h2 : b ≤ P.pts (Fin.last P.n) :=
    le_trans (le_of_eq hi.symm) (P.pts_strictMono.monotone (Fin.le_last i))
  exact le_antisymm h1 h2

/-- Extremo izquierdo `x_{k-1}` del `k`-ésimo subintervalo (`k : Fin P.n`). -/
noncomputable def leftPt (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) : ℝ :=
  P.pts k.castSucc

/-- Extremo derecho `x_k` del `k`-ésimo subintervalo (`k : Fin P.n`). -/
noncomputable def rightPt (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) : ℝ :=
  P.pts k.succ

/-- Anchura `Δx_k = x_k - x_{k-1}` del `k`-ésimo subintervalo. -/
noncomputable def width (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) : ℝ :=
  P.rightPt k - P.leftPt k

lemma leftPt_lt_rightPt (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    P.leftPt k < P.rightPt k :=
  P.pts_strictMono (Fin.castSucc_lt_succ (i := k))

lemma width_pos (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) : 0 < P.width k :=
  sub_pos.mpr (P.leftPt_lt_rightPt k)

lemma subinterval_subset_Icc (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    Set.Icc (P.leftPt k) (P.rightPt k) ⊆ Set.Icc a b := by
  intro x hx
  have hL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
  have hR : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
  exact ⟨le_trans hL hx.1, le_trans hx.2 hR⟩

lemma no_node_strictly_between (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n)
    {x : ℝ} (hx : x ∈ P.nodes) : ¬ (P.leftPt k < x ∧ x < P.rightPt k) := by
  rintro ⟨h1, h2⟩
  obtain ⟨m, rfl⟩ := P.exists_pts_eq hx
  have hm1 : k.castSucc < m := P.pts_strictMono.lt_iff_lt.mp h1
  have hm2 : m < k.succ := P.pts_strictMono.lt_iff_lt.mp h2
  have hv1 : k.val < m.val := hm1
  have hv2 : m.val < k.val + 1 := hm2
  omega

/-- Malla (o norma) `‖P‖ := max_k Δx_k` de la partición `P`. -/
noncomputable def mesh (P : TINT_DEF_00003_Partition a b hab) : ℝ :=
  (Finset.univ : Finset (Fin P.n)).sup' (by
    exact ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩) (fun k => P.width k)

lemma width_le_mesh (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    P.width k ≤ P.mesh :=
  Finset.le_sup' (fun j => P.width j) (Finset.mem_univ k)

lemma mesh_le_iff (P : TINT_DEF_00003_Partition a b hab) {δ : ℝ} :
    P.mesh ≤ δ ↔ ∀ k : Fin P.n, P.width k ≤ δ := by
  unfold mesh
  constructor
  · intro h k
    exact le_trans (P.width_le_mesh k) h
  · intro h
    exact Finset.sup'_le _ _ (fun k _ => h k)

lemma mesh_pos (P : TINT_DEF_00003_Partition a b hab) : 0 < P.mesh :=
  lt_of_lt_of_le (P.width_pos ⟨0, P.n_pos⟩) (P.width_le_mesh ⟨0, P.n_pos⟩)

/-- Relación de refinamiento `P ≼ P'` (`nod(P) ⊆ nod(P')`). -/
def Refines (P P' : TINT_DEF_00003_Partition a b hab) : Prop :=
  P.nodes ⊆ P'.nodes

end TINT_DEF_00003_Partition

/-- `TINT-DEF-00003` (Definición 2.2.1 — Lista de etiquetas `ξ` sobre una partición `P`). -/
structure TINT_DEF_00003_Tag {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) where
  ξ : Fin P.n → ℝ
  mem_sub : ∀ k : Fin P.n, P.leftPt k ≤ ξ k ∧ ξ k ≤ P.rightPt k

/-- Etiquetas izquierdas canónicas `ξ_k = x_{k-1}` sobre cualquier partición `P`. -/
noncomputable def TINT_DEF_00003_leftTag {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) : TINT_DEF_00003_Tag P where
  ξ k := P.leftPt k
  mem_sub k := ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩

/-- `TINT-DEF-00003` (Definición 2.2.1 — Suma de Cauchy–Riemann `R(f, P, ξ)`). -/
noncomputable def TINT_DEF_00003_riemannSum {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) : ℝ :=
  ∑ k : Fin P.n, f (tag.ξ k) * P.width k

/-! ## `TINT-LEM-00003` — Lema 2.2.2: Propiedades estructurales de particiones y refinamientos -/

/-- Lema auxiliar telescópico sobre `Finset.Ico`. -/
private lemma sum_Ico_sub (g : ℕ → ℝ) :
    ∀ p q : ℕ, p ≤ q → ∑ m ∈ Finset.Ico p q, (g (m + 1) - g m) = g q - g p := by
  intro p q hpq
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · simp
    · have hle : p ≤ q := by omega
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      ring

/-- `TINT-LEM-00003` Parte (1) — Suma telescópica de anchuras `∑ Δx_k = b - a`. -/
theorem TINT_LEM_00003_sum_widths {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) :
    ∑ k : Fin P.n, P.width k = b - a := by
  let g : ℕ → ℝ := fun m => if h : m < P.n + 1 then P.pts ⟨m, h⟩ else b
  have hsum : (∑ k : Fin P.n, P.width k) = ∑ m ∈ Finset.Ico 0 P.n, (g (m + 1) - g m) := by
    refine Finset.sum_nbij (fun k : Fin P.n => k.val) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_Ico]; exact ⟨Nat.zero_le _, k.isLt⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro k _
      dsimp only [TINT_DEF_00003_Partition.width, TINT_DEF_00003_Partition.rightPt,
        TINT_DEF_00003_Partition.leftPt, g]
      rw [dif_pos (by omega : k.val + 1 < P.n + 1), dif_pos (by omega : k.val < P.n + 1)]
      rfl
  rw [hsum, sum_Ico_sub g 0 P.n (Nat.zero_le _)]
  dsimp only [g]
  rw [dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.succ_pos P.n)]
  have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
  have hzero : (⟨0, Nat.succ_pos P.n⟩ : Fin (P.n + 1)) = 0 := rfl
  rw [hlast, hzero, P.pts_last, P.pts_zero]

/-- Partición equidistante `E_n` de `[a, b]` en `n ≥ 1` subintervalos iguales. -/
noncomputable def TINT_LEM_00003_equidistant {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    TINT_DEF_00003_Partition a b hab where
  nodes := (Finset.range (n + 1)).image (fun k : ℕ => a + (k : ℝ) * (b - a) / (n : ℝ))
  left_mem := by
    rw [Finset.mem_image]
    refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    simp
  right_mem := by
    rw [Finset.mem_image]
    refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    field_simp [ne_of_gt hn_pos]
    ring
  subset_Icc := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ hk)
    have hba : 0 < b - a := sub_pos.mpr hab
    constructor
    · have : 0 ≤ (k : ℝ) * (b - a) / (n : ℝ) := by positivity
      linarith
    · have : (k : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hn_pos]
        nlinarith
      linarith

/-- Anchura y malla exactas de la partición equidistante `E_n`. -/
lemma TINT_LEM_00003_equidistant_mesh {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    (TINT_LEM_00003_equidistant hab n hn).n = n ∧
    (∀ k : Fin (TINT_LEM_00003_equidistant hab n hn).n,
      (TINT_LEM_00003_equidistant hab n hn).width k = (b - a) / (n : ℝ)) ∧
    (TINT_LEM_00003_equidistant hab n hn).mesh = (b - a) / (n : ℝ) := by
  let E := TINT_LEM_00003_equidistant hab n hn
  let f : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hf_strict : StrictMono f := by
    intro i j hij
    dsimp only [f]
    have hij_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hdiv : (i : ℝ) * (b - a) / (n : ℝ) < (j : ℝ) * (b - a) / (n : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij_r hba) hn_pos
    linarith
  have hcard : E.nodes.card = n + 1 := by
    change ((Finset.range (n + 1)).image f).card = n + 1
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_range]
  have hEn : E.n = n := by
    dsimp only [TINT_DEF_00003_Partition.n]
    rw [hcard]
    omega
  -- Identificar el embedding ordenado `E.pts` con `f`
  have hpts : ∀ i : Fin (E.n + 1), E.pts i = f i.val := by
    let g : Fin (E.n + 1) ↪o ℝ :=
      OrderEmbedding.ofStrictMono (fun i : Fin (E.n + 1) => f i.val)
        (fun i j hij => hf_strict hij)
    have hrange : Set.range g = (E.nodes : Set ℝ) := by
      ext x
      have hEnodes : E.nodes = (Finset.range (n + 1)).image f := rfl
      rw [hEnodes]
      simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_range, g]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, by omega⟩, rfl⟩
    have hbij : ∀ i : Fin (E.n + 1), E.pts i = g i := by
      intro i
      have hind : ∀ m : ℕ, ∀ hm : m < E.n + 1, E.pts ⟨m, hm⟩ = g ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm
          have hmem1 : E.pts ⟨m, hm⟩ ∈ Set.range g := by
            rw [hrange]; exact E.pts_mem ⟨m, hm⟩
          obtain ⟨j, hj⟩ := hmem1
          have hmem2 : g ⟨m, hm⟩ ∈ Set.range E.pts := by
            rw [E.range_pts, ← hrange]; exact ⟨⟨m, hm⟩, rfl⟩
          obtain ⟨r, hr⟩ := hmem2
          have hjm : m ≤ j.val := by
            by_contra hlt
            push Not at hlt
            have hprev := ih j.val hlt (lt_trans hlt hm)
            have heq : E.pts ⟨j.val, lt_trans hlt hm⟩ = E.pts ⟨m, hm⟩ := by
              rw [hprev, hj]
            have := E.pts_strictMono.injective heq
            have : j.val = m := congrArg Fin.val this
            omega
          have hrm : m ≤ r.val := by
            by_contra hlt
            push Not at hlt
            have hprev := ih r.val hlt (lt_trans hlt hm)
            have heq : g ⟨r.val, lt_trans hlt hm⟩ = g ⟨m, hm⟩ := by
              rw [← hprev, hr]
            have := g.strictMono.injective heq
            have : r.val = m := congrArg Fin.val this
            omega
          have hle1 : g ⟨m, hm⟩ ≤ E.pts ⟨m, hm⟩ := by
            rw [← hj]
            exact g.monotone hjm
          have hle2 : E.pts ⟨m, hm⟩ ≤ g ⟨m, hm⟩ := by
            rw [← hr]
            exact E.pts.monotone hrm
          exact le_antisymm hle2 hle1
      exact hind i.val i.isLt
    intro i
    exact hbij i
  have hwidth : ∀ k : Fin E.n, E.width k = (b - a) / (n : ℝ) := by
    intro k
    dsimp only [TINT_DEF_00003_Partition.width, TINT_DEF_00003_Partition.rightPt,
      TINT_DEF_00003_Partition.leftPt]
    rw [hpts k.succ, hpts k.castSucc]
    dsimp only [f]
    change (a + ((k.val + 1 : ℕ) : ℝ) * (b - a) / (n : ℝ)) -
      (a + (k.val : ℝ) * (b - a) / (n : ℝ)) = (b - a) / (n : ℝ)
    push_cast
    ring
  have hmesh : E.mesh = (b - a) / (n : ℝ) := by
    apply le_antisymm
    · exact E.mesh_le_iff.mpr (fun k => le_of_eq (hwidth k))
    · have h0 := E.width_le_mesh ⟨0, E.n_pos⟩
      rw [hwidth] at h0
      exact h0
  exact ⟨hEn, hwidth, hmesh⟩

/-- `TINT-LEM-00003` Parte (2) — Para todo `δ > 0` existe `n ≥ 1` tal que `‖E_n‖ = (b - a)/n < δ`. -/
theorem TINT_LEM_00003_exists_equidistant_mesh_lt {a b : ℝ} (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (hn : 1 ≤ n),
      (TINT_LEM_00003_equidistant hab n hn).mesh = (b - a) / (n : ℝ) ∧
      (TINT_LEM_00003_equidistant hab n hn).mesh < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let n : ℕ := max N 1
  have hn : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N 1)
  have hmesh := (TINT_LEM_00003_equidistant_mesh hab n hn).2.2
  refine ⟨n, hn, hmesh, ?_⟩
  rw [hmesh, div_lt_iff₀ hn_pos]
  have h1 : (b - a) / δ < (n : ℝ) := lt_of_lt_of_le hN hNn
  have h2 := (div_lt_iff₀ hδ).mp h1
  linarith

/-- Refinamiento común canónico `P₁ ∪ P₂` de dos particiones. -/
noncomputable def TINT_LEM_00003_commonRefinement {a b : ℝ} {hab : a < b}
    (P₁ P₂ : TINT_DEF_00003_Partition a b hab) : TINT_DEF_00003_Partition a b hab where
  nodes := P₁.nodes ∪ P₂.nodes
  left_mem := Finset.mem_union_left _ P₁.left_mem
  right_mem := Finset.mem_union_left _ P₁.right_mem
  subset_Icc := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact P₁.subset_Icc x h1
    · exact P₂.subset_Icc x h2

/-- Índice único `k(j) : Fin P.n` tal que el `j`-ésimo subintervalo de `P'` está contenido
en el `k(j)`-ésimo subintervalo de `P` cuando `P ≼ P'`. -/
noncomputable def TINT_LEM_00003_coverIdx {a b : ℝ} {hab : a < b}
    {P P' : TINT_DEF_00003_Partition a b hab} (_hRef : P.Refines P') (j : Fin P'.n) : Fin P.n :=
  let S : Finset (Fin (P.n + 1)) :=
    Finset.univ.filter (fun i => P'.rightPt j ≤ P.pts i)
  have hS_ne : S.Nonempty := by
    refine ⟨Fin.last P.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [P.pts_last]
    exact (P'.subset_Icc _ (P'.pts_mem j.succ)).2
  let r : Fin (P.n + 1) := S.min' hS_ne
  have hr_pos : 1 ≤ r.val := by
    by_contra h0
    have hr0 : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hmem : r ∈ S := Finset.min'_mem S hS_ne
    have hle : P'.rightPt j ≤ P.pts 0 := by
      rw [← hr0]
      exact (Finset.mem_filter.mp hmem).2
    rw [P.pts_zero] at hle
    have hL : a ≤ P'.leftPt j := (P'.subset_Icc _ (P'.pts_mem j.castSucc)).1
    linarith [P'.leftPt_lt_rightPt j]
  ⟨r.val - 1, by omega⟩

lemma TINT_LEM_00003_coverIdx_spec {a b : ℝ} {hab : a < b}
    {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P') (j : Fin P'.n) :
    P.leftPt (TINT_LEM_00003_coverIdx hRef j) ≤ P'.leftPt j ∧
    P'.rightPt j ≤ P.rightPt (TINT_LEM_00003_coverIdx hRef j) := by
  dsimp only [TINT_LEM_00003_coverIdx]
  set S : Finset (Fin (P.n + 1)) :=
    Finset.univ.filter (fun i => P'.rightPt j ≤ P.pts i)
  have hS_ne : S.Nonempty := by
    refine ⟨Fin.last P.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [P.pts_last]
    exact (P'.subset_Icc _ (P'.pts_mem j.succ)).2
  set r : Fin (P.n + 1) := S.min' hS_ne
  have hr_mem : r ∈ S := Finset.min'_mem S hS_ne
  have hr_ge : P'.rightPt j ≤ P.pts r := (Finset.mem_filter.mp hr_mem).2
  have hr_pos : 1 ≤ r.val := by
    by_contra h0
    have hr0 : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hr0, P.pts_zero] at hr_ge
    have hL : a ≤ P'.leftPt j := (P'.subset_Icc _ (P'.pts_mem j.castSucc)).1
    linarith [P'.leftPt_lt_rightPt j]
  let k : Fin P.n := ⟨r.val - 1, by omega⟩
  have hk_succ : k.succ = r := Fin.ext (by simp only [Fin.val_succ, k]; omega)
  have hright : P'.rightPt j ≤ P.rightPt k := by
    dsimp only [TINT_DEF_00003_Partition.rightPt]
    rw [hk_succ]
    exact hr_ge
  have hk_lt_r : k.castSucc < r := by
    change k.val < r.val
    dsimp only [k]
    omega
  have hk_not_mem : k.castSucc ∉ S := by
    intro hmem
    have hle := Finset.min'_le S k.castSucc hmem
    exact not_lt_of_ge hle hk_lt_r
  have hleft_lt_right : P.leftPt k < P'.rightPt j := by
    by_contra hge
    push Not at hge
    exact hk_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  have hleft : P.leftPt k ≤ P'.leftPt j := by
    by_contra hgt
    push Not at hgt
    have hmemP' : P.leftPt k ∈ P'.nodes := hRef (P.pts_mem k.castSucc)
    exact P'.no_node_strictly_between j hmemP' ⟨hgt, hleft_lt_right⟩
  exact ⟨hleft, hright⟩

lemma TINT_LEM_00003_coverIdx_unique {a b : ℝ} {hab : a < b}
    {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P')
    (j : Fin P'.n) (i : Fin P.n)
    (h1 : P.leftPt i ≤ P'.leftPt j) (h2 : P'.rightPt j ≤ P.rightPt i) :
    TINT_LEM_00003_coverIdx hRef j = i := by
  have hspec := TINT_LEM_00003_coverIdx_spec hRef j
  set k := TINT_LEM_00003_coverIdx hRef j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k.succ ≤ i.castSucc := by
      change k.val + 1 ≤ i.val
      have : k.val < i.val := hlt
      omega
    have hpts : P.rightPt k ≤ P.leftPt i := P.pts_strictMono.monotone hle
    linarith [P'.leftPt_lt_rightPt j, hspec.2, h1]
  · have hle : i.succ ≤ k.castSucc := by
      change i.val + 1 ≤ k.val
      have : i.val < k.val := hgt
      omega
    have hpts : P.rightPt i ≤ P.leftPt k := P.pts_strictMono.monotone hle
    linarith [P'.leftPt_lt_rightPt j, hspec.1, h2]

/-- Si `P ≼ P'`, la malla no aumenta: `‖P'‖ ≤ ‖P‖`. -/
lemma TINT_LEM_00003_mesh_le_of_refines {a b : ℝ} {hab : a < b}
    {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P') :
    P'.mesh ≤ P.mesh := by
  rw [P'.mesh_le_iff]
  intro j
  have hspec := TINT_LEM_00003_coverIdx_spec hRef j
  have hw : P'.width j ≤ P.width (TINT_LEM_00003_coverIdx hRef j) := by
    dsimp only [TINT_DEF_00003_Partition.width]
    linarith
  exact le_trans hw (P.width_le_mesh _)

/-- Reagrupación de sumas sobre un refinamiento `P ≼ P'`:
`∑ i, c i * Δx_i = ∑ j, c (coverIdx j) * Δz_j`. -/
lemma TINT_LEM_00003_sum_regroup {a b : ℝ} {hab : a < b}
    {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P')
    (c : Fin P.n → ℝ) :
    (∑ i : Fin P.n, c i * P.width i) =
      ∑ j : Fin P'.n, c (TINT_LEM_00003_coverIdx hRef j) * P'.width j := by
  have hfiber : ∀ i : Fin P.n,
      ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRef j = i), P'.width j =
        P.width i := by
    intro i
    obtain ⟨j₁, hj₁⟩ := P'.exists_pts_eq (hRef (P.pts_mem i.castSucc))
    obtain ⟨j₂, hj₂⟩ := P'.exists_pts_eq (hRef (P.pts_mem i.succ))
    have hj_lt : j₁ < j₂ := by
      have : P'.pts j₁ < P'.pts j₂ := by
        rw [hj₁, hj₂]
        exact P.leftPt_lt_rightPt i
      exact P'.pts_strictMono.lt_iff_lt.mp this
    let g : ℕ → ℝ := fun m => if h : m < P'.n + 1 then P'.pts ⟨m, h⟩ else b
    have hsum :
        (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRef j = i), P'.width j) =
          ∑ m ∈ Finset.Ico j₁.val j₂.val, (g (m + 1) - g m) := by
      refine Finset.sum_nbij (fun j : Fin P'.n => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        have hspec := TINT_LEM_00003_coverIdx_spec hRef j
        rw [hj.2] at hspec
        have h1 : P'.pts j₁ ≤ P'.pts j.castSucc := by rw [hj₁]; exact hspec.1
        have h2 : P'.pts j.succ ≤ P'.pts j₂ := by rw [hj₂]; exact hspec.2
        have hv1 : j₁ ≤ j.castSucc := P'.pts_strictMono.le_iff_le.mp h1
        have hv2 : j.succ ≤ j₂ := P'.pts_strictMono.le_iff_le.mp h2
        rw [Finset.mem_Ico]
        exact ⟨hv1, hv2⟩
      · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        have hm_lt : m < P'.n := by omega
        let j : Fin P'.n := ⟨m, hm_lt⟩
        refine ⟨j, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        refine TINT_LEM_00003_coverIdx_unique hRef j i ?_ ?_
        · dsimp only [TINT_DEF_00003_Partition.leftPt]
          rw [← hj₁]
          exact P'.pts_strictMono.monotone (show j₁ ≤ j.castSucc from hm.1)
        · dsimp only [TINT_DEF_00003_Partition.rightPt]
          rw [← hj₂]
          exact P'.pts_strictMono.monotone (show j.succ ≤ j₂ from hm.2)
      · intro j _
        dsimp only [TINT_DEF_00003_Partition.width, TINT_DEF_00003_Partition.rightPt,
          TINT_DEF_00003_Partition.leftPt, g]
        rw [dif_pos (by omega : j.val + 1 < P'.n + 1), dif_pos (by omega : j.val < P'.n + 1)]
        rfl
    rw [hsum, sum_Ico_sub g j₁.val j₂.val (le_of_lt hj_lt)]
    dsimp only [g]
    rw [dif_pos j₂.isLt, dif_pos j₁.isLt, Fin.eta, Fin.eta, hj₂, hj₁]
    rfl
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRef)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hcongr :
      (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRef j = i),
          c (TINT_LEM_00003_coverIdx hRef j) * P'.width j) =
        ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRef j = i),
          c i * P'.width j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, ← Finset.mul_sum, hfiber i]

/-- `TINT-LEM-00003` Parte (3) — Existencia y unicidad del refinamiento común `P*`
con `nod(P*) = nod(P₁) ∪ nod(P₂)`, `P₁ ≼ P*`, `P₂ ≼ P*` y `‖P*‖ ≤ min(‖P₁‖, ‖P₂‖)`. -/
theorem TINT_LEM_00003_commonRefinement_unique {a b : ℝ} {hab : a < b}
    (P₁ P₂ : TINT_DEF_00003_Partition a b hab) :
    ∃! Pstar : TINT_DEF_00003_Partition a b hab,
      Pstar.nodes = P₁.nodes ∪ P₂.nodes ∧
      P₁.Refines Pstar ∧ P₂.Refines Pstar ∧
      Pstar.mesh ≤ min P₁.mesh P₂.mesh := by
  let Pstar := TINT_LEM_00003_commonRefinement P₁ P₂
  have h1 : P₁.Refines Pstar := Finset.subset_union_left
  have h2 : P₂.Refines Pstar := Finset.subset_union_right
  refine ⟨Pstar, ⟨rfl, h1, h2, le_min (TINT_LEM_00003_mesh_le_of_refines h1)
    (TINT_LEM_00003_mesh_le_of_refines h2)⟩, ?_⟩
  intro Q hQ
  exact TINT_DEF_00003_Partition.ext hQ.1

/-! ## `TINT-THM-00005` — Teorema 2.2.3: Teorema de Cauchy para funciones continuas -/

/-- Estimación clave de Cauchy entre dos particiones etiquetadas suficientemente finas. -/
private lemma cauchy_riemannSum_close
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (P Q : TINT_DEF_00003_Partition a b hab)
      (ξ : TINT_DEF_00003_Tag P) (ζ : TINT_DEF_00003_Tag Q),
      P.mesh < δ → Q.mesh < δ →
      |TINT_DEF_00003_riemannSum f P ξ - TINT_DEF_00003_riemannSum f Q ζ| < η := by
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmargin : 0 < η / (2 * (b - a)) := by positivity
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * (b - a))) hmargin
  refine ⟨δ, hδ, fun P Q ξ ζ hP hQ => ?_⟩
  let Pstar := TINT_LEM_00003_commonRefinement P Q
  have hRefP : P.Refines Pstar := Finset.subset_union_left
  have hRefQ : Q.Refines Pstar := Finset.subset_union_right
  have hRP : TINT_DEF_00003_riemannSum f P ξ =
      ∑ j : Fin Pstar.n, f (ξ.ξ (TINT_LEM_00003_coverIdx hRefP j)) * Pstar.width j :=
    TINT_LEM_00003_sum_regroup hRefP (fun k => f (ξ.ξ k))
  have hRQ : TINT_DEF_00003_riemannSum f Q ζ =
      ∑ j : Fin Pstar.n, f (ζ.ξ (TINT_LEM_00003_coverIdx hRefQ j)) * Pstar.width j :=
    TINT_LEM_00003_sum_regroup hRefQ (fun r => f (ζ.ξ r))
  rw [hRP, hRQ, ← Finset.sum_sub_distrib]
  have hterm_lt : ∀ j : Fin Pstar.n,
      |f (ξ.ξ (TINT_LEM_00003_coverIdx hRefP j)) * Pstar.width j -
        f (ζ.ξ (TINT_LEM_00003_coverIdx hRefQ j)) * Pstar.width j| <
        (η / (b - a)) * Pstar.width j := by
    intro j
    set k := TINT_LEM_00003_coverIdx hRefP j
    set r := TINT_LEM_00003_coverIdx hRefQ j
    have hspecP := TINT_LEM_00003_coverIdx_spec hRefP j
    have hspecQ := TINT_LEM_00003_coverIdx_spec hRefQ j
    have hz_Icc : Pstar.rightPt j ∈ Set.Icc a b :=
      Pstar.subinterval_subset_Icc j ⟨le_of_lt (Pstar.leftPt_lt_rightPt j), le_rfl⟩
    have hξ_Icc : ξ.ξ k ∈ Set.Icc a b := P.subinterval_subset_Icc k (ξ.mem_sub k)
    have hζ_Icc : ζ.ξ r ∈ Set.Icc a b := Q.subinterval_subset_Icc r (ζ.mem_sub r)
    have hd1 : dist (ξ.ξ k) (Pstar.rightPt j) < δ := by
      rw [Real.dist_eq, abs_lt]
      have hξm := ξ.mem_sub k
      have hw : P.width k < δ := lt_of_le_of_lt (P.width_le_mesh k) hP
      dsimp only [TINT_DEF_00003_Partition.width] at hw
      have h1 : P.leftPt k ≤ Pstar.rightPt j :=
        le_trans hspecP.1 (le_of_lt (Pstar.leftPt_lt_rightPt j))
      constructor <;> linarith
    have hd2 : dist (Pstar.rightPt j) (ζ.ξ r) < δ := by
      rw [Real.dist_eq, abs_lt]
      have hζm := ζ.mem_sub r
      have hw : Q.width r < δ := lt_of_le_of_lt (Q.width_le_mesh r) hQ
      dsimp only [TINT_DEF_00003_Partition.width] at hw
      have h1 : Q.leftPt r ≤ Pstar.rightPt j :=
        le_trans hspecQ.1 (le_of_lt (Pstar.leftPt_lt_rightPt j))
      constructor <;> linarith
    have hf1 := hδ_prop (ξ.ξ k) hξ_Icc (Pstar.rightPt j) hz_Icc hd1
    have hf2 := hδ_prop (Pstar.rightPt j) hz_Icc (ζ.ξ r) hζ_Icc hd2
    rw [Real.dist_eq] at hf1 hf2
    have hdiff : |f (ξ.ξ k) - f (ζ.ξ r)| < η / (b - a) := by
      have htri : |f (ξ.ξ k) - f (ζ.ξ r)| ≤
          |f (ξ.ξ k) - f (Pstar.rightPt j)| + |f (Pstar.rightPt j) - f (ζ.ξ r)| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (f (ξ.ξ k) - f (Pstar.rightPt j)) (f (Pstar.rightPt j) - f (ζ.ξ r))
      have hhalf : η / (2 * (b - a)) + η / (2 * (b - a)) = η / (b - a) := by
        field_simp [ne_of_gt hba]
        ring
      linarith
    have hfac : f (ξ.ξ k) * Pstar.width j - f (ζ.ξ r) * Pstar.width j =
        (f (ξ.ξ k) - f (ζ.ξ r)) * Pstar.width j := by ring
    rw [hfac, abs_mul, abs_of_pos (Pstar.width_pos j)]
    exact mul_lt_mul_of_pos_right hdiff (Pstar.width_pos j)
  have hne : (Finset.univ : Finset (Fin Pstar.n)).Nonempty :=
    ⟨⟨0, Pstar.n_pos⟩, Finset.mem_univ _⟩
  calc
    |∑ j : Fin Pstar.n, (f (ξ.ξ (TINT_LEM_00003_coverIdx hRefP j)) * Pstar.width j -
        f (ζ.ξ (TINT_LEM_00003_coverIdx hRefQ j)) * Pstar.width j)|
      ≤ ∑ j : Fin Pstar.n, |f (ξ.ξ (TINT_LEM_00003_coverIdx hRefP j)) * Pstar.width j -
          f (ζ.ξ (TINT_LEM_00003_coverIdx hRefQ j)) * Pstar.width j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ j : Fin Pstar.n, (η / (b - a)) * Pstar.width j :=
        Finset.sum_lt_sum_of_nonempty hne (fun j _ => hterm_lt j)
    _ = (η / (b - a)) * ∑ j : Fin Pstar.n, Pstar.width j := by rw [← Finset.mul_sum]
    _ = (η / (b - a)) * (b - a) := by rw [TINT_LEM_00003_sum_widths Pstar]
    _ = η := by field_simp [ne_of_gt hba]

/-- `TINT-THM-00005` Parte (1) — Teorema de Cauchy: existencia y unicidad del límite
de sumas de Cauchy–Riemann para toda función continua `f` sobre `[a, b]`. -/
theorem TINT_THM_00005_cauchy_exists_unique
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃! I : ℝ, ∀ ε > 0, ∃ δ > 0,
      ∀ (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P),
        P.mesh < δ → |TINT_DEF_00003_riemannSum f P ξ - I| < ε := by
  let s : ℕ → ℝ := fun n =>
    let E := TINT_LEM_00003_equidistant hab (n + 1) (Nat.succ_pos n)
    TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E)
  have hCauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := cauchy_riemannSum_close hab hf hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun m hm p hp => ?_⟩
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hp_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hEm : (TINT_LEM_00003_equidistant hab (m + 1) (Nat.succ_pos m)).mesh < δ := by
      rw [(TINT_LEM_00003_equidistant_mesh hab (m + 1) (Nat.succ_pos m)).2.2, div_lt_iff₀ hm_pos]
      have hNm : (N : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        have : N < m + 1 := by omega
        exact_mod_cast this
      have hlt : (b - a) / δ < ((m + 1 : ℕ) : ℝ) := lt_trans hN hNm
      have := (div_lt_iff₀ hδ).mp hlt
      linarith
    have hEp : (TINT_LEM_00003_equidistant hab (p + 1) (Nat.succ_pos p)).mesh < δ := by
      rw [(TINT_LEM_00003_equidistant_mesh hab (p + 1) (Nat.succ_pos p)).2.2, div_lt_iff₀ hp_pos]
      have hNp : (N : ℝ) < ((p + 1 : ℕ) : ℝ) := by
        have : N < p + 1 := by omega
        exact_mod_cast this
      have hlt : (b - a) / δ < ((p + 1 : ℕ) : ℝ) := lt_trans hN hNp
      have := (div_lt_iff₀ hδ).mp hlt
      linarith
    rw [Real.dist_eq]
    exact hclose _ _ _ _ hEm hEp
  obtain ⟨I, hI_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨I, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := cauchy_riemannSum_close hab hf (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hI_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((b - a) / δ)
    let n₁ : ℕ := max N₁ N₂
    have hn₁_pos : (0 : ℝ) < ((n₁ + 1 : ℕ) : ℝ) := by positivity
    have hEn₁ : (TINT_LEM_00003_equidistant hab (n₁ + 1) (Nat.succ_pos n₁)).mesh < δ := by
      rw [(TINT_LEM_00003_equidistant_mesh hab (n₁ + 1) (Nat.succ_pos n₁)).2.2,
        div_lt_iff₀ hn₁_pos]
      have hlt : (b - a) / δ < ((n₁ + 1 : ℕ) : ℝ) := by
        have h1 : N₂ < n₁ + 1 := by omega
        exact lt_trans hN₂ (by exact_mod_cast h1)
      have := (div_lt_iff₀ hδ).mp hlt
      linarith
    have hs_close : |s n₁ - I| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ n₁ (le_max_left N₁ N₂)
    refine ⟨δ, hδ, fun P ξ hP => ?_⟩
    have hRP_s : |TINT_DEF_00003_riemannSum f P ξ - s n₁| < ε / 2 :=
      hclose P (TINT_LEM_00003_equidistant hab (n₁ + 1) (Nat.succ_pos n₁)) ξ
        (TINT_DEF_00003_leftTag _) hP hEn₁
    have htri : |TINT_DEF_00003_riemannSum f P ξ - I| ≤
        |TINT_DEF_00003_riemannSum f P ξ - s n₁| + |s n₁ - I| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (TINT_DEF_00003_riemannSum f P ξ - s n₁) (s n₁ - I)
    linarith
  · intro J hJ
    by_contra hne
    have hpos : 0 < |J - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₁, hδ₁, h1⟩ := hJ (|J - I| / 2) (half_pos hpos)
    obtain ⟨δ₂, hδ₂, h2⟩ := by
      -- reutilizar la propiedad ya probada para I
      have hI_prop : ∀ ε > 0, ∃ δ > 0,
          ∀ (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P),
            P.mesh < δ → |TINT_DEF_00003_riemannSum f P ξ - I| < ε := by
        intro ε hε
        obtain ⟨δ, hδ, hclose⟩ := cauchy_riemannSum_close hab hf (half_pos hε)
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hI_lim (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((b - a) / δ)
        let n₁ : ℕ := max N₁ N₂
        have hn₁_pos : (0 : ℝ) < ((n₁ + 1 : ℕ) : ℝ) := by positivity
        have hEn₁ : (TINT_LEM_00003_equidistant hab (n₁ + 1) (Nat.succ_pos n₁)).mesh < δ := by
          rw [(TINT_LEM_00003_equidistant_mesh hab (n₁ + 1) (Nat.succ_pos n₁)).2.2,
            div_lt_iff₀ hn₁_pos]
          have hlt : (b - a) / δ < ((n₁ + 1 : ℕ) : ℝ) := by
            have h1 : N₂ < n₁ + 1 := by omega
            exact lt_trans hN₂ (by exact_mod_cast h1)
          have := (div_lt_iff₀ hδ).mp hlt
          linarith
        have hs_close : |s n₁ - I| < ε / 2 := by
          simpa [Real.dist_eq] using hN₁ n₁ (le_max_left N₁ N₂)
        refine ⟨δ, hδ, fun P ξ hP => ?_⟩
        have hRP_s := hclose P (TINT_LEM_00003_equidistant hab (n₁ + 1) (Nat.succ_pos n₁)) ξ
          (TINT_DEF_00003_leftTag _) hP hEn₁
        have htri : |TINT_DEF_00003_riemannSum f P ξ - I| ≤
            |TINT_DEF_00003_riemannSum f P ξ - s n₁| + |s n₁ - I| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (TINT_DEF_00003_riemannSum f P ξ - s n₁) (s n₁ - I)
        linarith
      exact hI_prop (|J - I| / 2) (half_pos hpos)
    obtain ⟨n, hn, _, hmesh⟩ :=
      TINT_LEM_00003_exists_equidistant_mesh_lt hab (lt_min hδ₁ hδ₂)
    let E := TINT_LEM_00003_equidistant hab n hn
    have hE1 := h1 E (TINT_DEF_00003_leftTag E) (lt_of_lt_of_le hmesh (min_le_left _ _))
    have hE2 := h2 E (TINT_DEF_00003_leftTag E) (lt_of_lt_of_le hmesh (min_le_right _ _))
    have htri : |J - I| ≤
        |TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E) - J| +
        |TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E) - I| := by
      have h1' : |J - TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E)| =
          |TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E) - J| := abs_sub_comm _ _
      rw [← h1']
      simpa [sub_add_sub_cancel] using
        abs_add_le (J - TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E))
          (TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E) - I)
    linarith

/-- Valor canónico de la integral de Cauchy `I_C(f; a, b)` para `f` continua en `[a, b]`. -/
noncomputable def TINT_THM_00005_cauchyIntegral {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) : ℝ :=
  (TINT_THM_00005_cauchy_exists_unique hab hf).choose

lemma TINT_THM_00005_cauchyIntegral_spec {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P),
        P.mesh < δ →
          |TINT_DEF_00003_riemannSum f P ξ - TINT_THM_00005_cauchyIntegral hab f hf| < ε :=
  (TINT_THM_00005_cauchy_exists_unique hab hf).choose_spec.1

/-- Inserción de un nodo `v ∈ (u, w)` en una partición `P` de `[u, w]`. -/
noncomputable def TINT_LEM_00003_insertNode {u w : ℝ} {huw : u < w}
    (P : TINT_DEF_00003_Partition u w huw) {v : ℝ} (huv : u < v) (hvw : v < w) :
    TINT_DEF_00003_Partition u w huw where
  nodes := insert v P.nodes
  left_mem := Finset.mem_insert_of_mem P.left_mem
  right_mem := Finset.mem_insert_of_mem P.right_mem
  subset_Icc := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hP
    · exact ⟨le_of_lt huv, le_of_lt hvw⟩
    · exact P.subset_Icc x hP

/-- Restricción izquierda de una partición `P` de `[u, w]` que contiene el nodo `v ∈ (u, w)`. -/
noncomputable def TINT_LEM_00003_restrictLeft {u v w : ℝ} {huw : u < w} (huv : u < v)
    (P : TINT_DEF_00003_Partition u w huw) (hv : v ∈ P.nodes) :
    TINT_DEF_00003_Partition u v huv where
  nodes := P.nodes.filter (· ≤ v)
  left_mem := Finset.mem_filter.mpr ⟨P.left_mem, le_of_lt huv⟩
  right_mem := Finset.mem_filter.mpr ⟨hv, le_rfl⟩
  subset_Icc := fun x hx =>
    ⟨(P.subset_Icc x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩

/-- Restricción derecha de una partición `P` de `[u, w]` que contiene el nodo `v ∈ (u, w)`. -/
noncomputable def TINT_LEM_00003_restrictRight {u v w : ℝ} {huw : u < w} (hvw : v < w)
    (P : TINT_DEF_00003_Partition u w huw) (hv : v ∈ P.nodes) :
    TINT_DEF_00003_Partition v w hvw where
  nodes := P.nodes.filter (v ≤ ·)
  left_mem := Finset.mem_filter.mpr ⟨hv, le_rfl⟩
  right_mem := Finset.mem_filter.mpr ⟨P.right_mem, le_of_lt hvw⟩
  subset_Icc := fun x hx =>
    ⟨(Finset.mem_filter.mp hx).2, (P.subset_Icc x (Finset.mem_filter.mp hx).1).2⟩

/-- Descomposición exacta de cualquier suma sobre los subintervalos de `P` en un nodo interior `v`. -/
lemma TINT_LEM_00003_sum_split_at_node {u v w : ℝ} {huw : u < w}
    (huv : u < v) (hvw : v < w)
    (P : TINT_DEF_00003_Partition u w huw) (hv : v ∈ P.nodes) (F : ℝ → ℝ → ℝ) :
    let PL := TINT_LEM_00003_restrictLeft huv P hv
    let PR := TINT_LEM_00003_restrictRight hvw P hv
    PL.mesh ≤ P.mesh ∧ PR.mesh ≤ P.mesh ∧
    (∑ k : Fin P.n, F (P.leftPt k) (P.rightPt k)) =
      (∑ k : Fin PL.n, F (PL.leftPt k) (PL.rightPt k)) +
      (∑ k : Fin PR.n, F (PR.leftPt k) (PR.rightPt k)) := by
  intro PL PR
  obtain ⟨m, hm⟩ := P.exists_pts_eq hv
  have hm_pos : 0 < m.val := by
    by_contra h0
    have hm0 : m = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hm0, P.pts_zero] at hm
    linarith
  have hm_lt : m.val < P.n := by
    by_contra hge
    have hmlast : m = Fin.last P.n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hmlast, P.pts_last] at hm
    linarith
  -- Identificar los nodos ordenados de PL con `P.pts ⟨i, _⟩` para `i ≤ m`
  have hPL_card : PL.nodes.card = m.val + 1 := by
    have heq : PL.nodes = (Finset.range (m.val + 1)).image
        (fun i => if h : i < P.n + 1 then P.pts ⟨i, h⟩ else w) := by
      ext x
      simp only [PL, TINT_LEM_00003_restrictLeft, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hxv⟩
        obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
        have hrm : r ≤ m := P.pts_strictMono.le_iff_le.mp (by rw [hm]; exact hxv)
        refine ⟨r.val, by omega, ?_⟩
        rw [dif_pos r.isLt]
      · rintro ⟨i, hi, rfl⟩
        have hiP : i < P.n + 1 := by omega
        rw [dif_pos hiP]
        refine ⟨P.pts_mem ⟨i, hiP⟩, ?_⟩
        exact le_trans (P.pts_strictMono.monotone (show (⟨i, hiP⟩ : Fin (P.n + 1)) ≤ m by
          change i ≤ m.val; omega)) (le_of_eq hm)
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiP : i < P.n + 1 := by omega
    have hjP : j < P.n + 1 := by omega
    dsimp only at hij
    rw [dif_pos hiP, dif_pos hjP] at hij
    exact congrArg Fin.val (P.pts_strictMono.injective hij)
  have hPL_n : PL.n = m.val := by
    change PL.nodes.card - 1 = m.val; rw [hPL_card]; omega
  have hPL_pts : ∀ i : Fin (PL.n + 1), PL.pts i = P.pts ⟨i.val, by omega⟩ := by
    intro i
    have hind : ∀ k : ℕ, ∀ hk : k < PL.n + 1,
        PL.pts ⟨k, hk⟩ = P.pts ⟨k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have hmem1 : PL.pts ⟨k, hk⟩ ∈ P.nodes := (Finset.mem_filter.mp (PL.pts_mem ⟨k, hk⟩)).1
        obtain ⟨r, hr⟩ := P.exists_pts_eq hmem1
        have hmem2 : P.pts ⟨k, by omega⟩ ∈ PL.nodes := by
          refine Finset.mem_filter.mpr ⟨P.pts_mem ⟨k, by omega⟩, ?_⟩
          exact le_trans (P.pts_strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤ m by
            change k ≤ m.val; omega)) (le_of_eq hm)
        obtain ⟨j, hj⟩ := PL.exists_pts_eq hmem2
        have hkr : k ≤ r.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih r.val hlt (lt_trans hlt hk)
          have heq1 : PL.pts ⟨r.val, lt_trans hlt hk⟩ = PL.pts ⟨k, hk⟩ := by rw [hprev, hr]
          have hv := congrArg Fin.val (PL.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have hkj : k ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih j.val hlt (lt_trans hlt hk)
          have heq1 : P.pts ⟨j.val, by omega⟩ = P.pts ⟨k, by omega⟩ := by rw [← hprev, hj]
          have hv := congrArg Fin.val (P.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have h1 : P.pts ⟨k, by omega⟩ ≤ PL.pts ⟨k, hk⟩ :=
          le_trans (P.pts_strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤ r from hkr))
            (le_of_eq hr)
        have h2 : PL.pts ⟨k, hk⟩ ≤ P.pts ⟨k, by omega⟩ :=
          le_trans (PL.pts_strictMono.monotone (show (⟨k, hk⟩ : Fin (PL.n + 1)) ≤ j from hkj))
            (le_of_eq hj)
        exact le_antisymm h2 h1
    exact hind i.val i.isLt
  -- Identificar los nodos ordenados de PR con `P.pts ⟨m + i, _⟩` para `i ≤ P.n - m`
  have hPR_card : PR.nodes.card = P.n - m.val + 1 := by
    have heq : PR.nodes = (Finset.range (P.n - m.val + 1)).image
        (fun i => if h : m.val + i < P.n + 1 then P.pts ⟨m.val + i, h⟩ else w) := by
      ext x
      simp only [PR, TINT_LEM_00003_restrictRight, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hvx⟩
        obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
        have hmr : m ≤ r := P.pts_strictMono.le_iff_le.mp (by rw [hm]; exact hvx)
        have hmr_v : m.val ≤ r.val := hmr
        refine ⟨r.val - m.val, by omega, ?_⟩
        have hadd : m.val + (r.val - m.val) = r.val := by omega
        rw [dif_pos (by omega : m.val + (r.val - m.val) < P.n + 1)]
        congr 1; exact Fin.ext hadd
      · rintro ⟨i, hi, rfl⟩
        have hiP : m.val + i < P.n + 1 := by omega
        rw [dif_pos hiP]
        refine ⟨P.pts_mem ⟨m.val + i, hiP⟩, ?_⟩
        exact le_trans (le_of_eq hm.symm)
          (P.pts_strictMono.monotone (show m ≤ (⟨m.val + i, hiP⟩ : Fin (P.n + 1)) by
            change m.val ≤ m.val + i; omega))
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiP : m.val + i < P.n + 1 := by omega
    have hjP : m.val + j < P.n + 1 := by omega
    dsimp only at hij
    rw [dif_pos hiP, dif_pos hjP] at hij
    have := congrArg Fin.val (P.pts_strictMono.injective hij)
    dsimp only at this; omega
  have hPR_n : PR.n = P.n - m.val := by
    change PR.nodes.card - 1 = P.n - m.val; rw [hPR_card]; omega
  have hPR_pts : ∀ i : Fin (PR.n + 1), PR.pts i = P.pts ⟨m.val + i.val, by omega⟩ := by
    intro i
    have hind : ∀ k : ℕ, ∀ hk : k < PR.n + 1,
        PR.pts ⟨k, hk⟩ = P.pts ⟨m.val + k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have hmem1 := Finset.mem_filter.mp (PR.pts_mem ⟨k, hk⟩)
        obtain ⟨r, hr⟩ := P.exists_pts_eq hmem1.1
        have hmr : m.val ≤ r.val := P.pts_strictMono.le_iff_le.mp (by rw [hm, hr]; exact hmem1.2)
        have hmem2 : P.pts ⟨m.val + k, by omega⟩ ∈ PR.nodes := by
          refine Finset.mem_filter.mpr ⟨P.pts_mem ⟨m.val + k, by omega⟩, ?_⟩
          exact le_trans (le_of_eq hm.symm)
            (P.pts_strictMono.monotone (show m ≤ (⟨m.val + k, by omega⟩ : Fin (P.n + 1)) by
              change m.val ≤ m.val + k; omega))
        obtain ⟨j, hj⟩ := PR.exists_pts_eq hmem2
        have hkr : m.val + k ≤ r.val := by
          by_contra hlt; push Not at hlt
          have hsub_lt : r.val - m.val < k := by omega
          have hprev := ih (r.val - m.val) hsub_lt (lt_trans hsub_lt hk)
          have hidx : (⟨m.val + (r.val - m.val), by omega⟩ : Fin (P.n + 1)) = r :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at hprev
          have heq1 : PR.pts ⟨r.val - m.val, lt_trans hsub_lt hk⟩ = PR.pts ⟨k, hk⟩ := by
            rw [hprev, hr]
          have hv := congrArg Fin.val (PR.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have hkj : k ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih j.val hlt (lt_trans hlt hk)
          have heq1 : P.pts ⟨m.val + j.val, by omega⟩ = P.pts ⟨m.val + k, by omega⟩ := by
            rw [← hprev, hj]
          have hv := congrArg Fin.val (P.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have h1 : P.pts ⟨m.val + k, by omega⟩ ≤ PR.pts ⟨k, hk⟩ :=
          le_trans (P.pts_strictMono.monotone (show (⟨m.val + k, by omega⟩ : Fin (P.n + 1)) ≤ r from hkr))
            (le_of_eq hr)
        have h2 : PR.pts ⟨k, hk⟩ ≤ P.pts ⟨m.val + k, by omega⟩ :=
          le_trans (PR.pts_strictMono.monotone (show (⟨k, hk⟩ : Fin (PR.n + 1)) ≤ j from hkj))
            (le_of_eq hj)
        exact le_antisymm h2 h1
    exact hind i.val i.isLt
  have hPL_mesh : PL.mesh ≤ P.mesh := by
    rw [PL.mesh_le_iff]
    intro k
    have hw : PL.width k = P.width ⟨k.val, by omega⟩ := by
      dsimp only [TINT_DEF_00003_Partition.width, TINT_DEF_00003_Partition.rightPt,
        TINT_DEF_00003_Partition.leftPt]
      rw [hPL_pts k.succ, hPL_pts k.castSucc]
      rfl
    rw [hw]
    exact P.width_le_mesh ⟨k.val, by omega⟩
  have hPR_mesh : PR.mesh ≤ P.mesh := by
    rw [PR.mesh_le_iff]
    intro k
    have hw : PR.width k = P.width ⟨m.val + k.val, by omega⟩ := by
      dsimp only [TINT_DEF_00003_Partition.width, TINT_DEF_00003_Partition.rightPt,
        TINT_DEF_00003_Partition.leftPt]
      rw [hPR_pts k.succ, hPR_pts k.castSucc]
      have h1 : (⟨m.val + k.succ.val, by simp only [Fin.val_succ]; omega⟩ : Fin (P.n + 1)) =
          (⟨m.val + k.val, by omega⟩ : Fin P.n).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      have h0 : (⟨m.val + k.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (P.n + 1)) =
          (⟨m.val + k.val, by omega⟩ : Fin P.n).castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc])
      rw [h1, h0]
    rw [hw]
    exact P.width_le_mesh ⟨m.val + k.val, by omega⟩
  have hsum_split :
      (∑ k : Fin P.n, F (P.leftPt k) (P.rightPt k)) =
        (∑ k : Fin PL.n, F (PL.leftPt k) (PL.rightPt k)) +
        (∑ k : Fin PR.n, F (PR.leftPt k) (PR.rightPt k)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin P.n => k.val < m.val)]
    congr 1
    · symm
      refine Finset.sum_nbij (fun k : Fin PL.n => (⟨k.val, by omega⟩ : Fin P.n)) ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro k₁ _ k₂ _ h; dsimp only at h
        have hv : k₁.val = k₂.val := congrArg (fun x : Fin P.n => x.val) h
        exact Fin.ext hv
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro k _
        dsimp only [TINT_DEF_00003_Partition.rightPt, TINT_DEF_00003_Partition.leftPt]
        rw [hPL_pts k.castSucc, hPL_pts k.succ]
        rfl
    · symm
      refine Finset.sum_nbij (fun k : Fin PR.n => (⟨m.val + k.val, by omega⟩ : Fin P.n))
        ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro k₁ _ k₂ _ h; dsimp only at h
        have hv : m.val + k₁.val = m.val + k₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - m.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        exact Fin.ext (by dsimp only; omega)
      · intro k _
        dsimp only [TINT_DEF_00003_Partition.rightPt, TINT_DEF_00003_Partition.leftPt]
        rw [hPR_pts k.castSucc, hPR_pts k.succ]
        have h1 : (⟨m.val + k.succ.val, by simp only [Fin.val_succ]; omega⟩ : Fin (P.n + 1)) =
            (⟨m.val + k.val, by omega⟩ : Fin P.n).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have h0 : (⟨m.val + k.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (P.n + 1)) =
            (⟨m.val + k.val, by omega⟩ : Fin P.n).castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc])
        rw [h1, h0]
  exact ⟨hPL_mesh, hPR_mesh, hsum_split⟩

/-- Descomposición exacta de una suma de Riemann con etiquetas izquierdas en un nodo interior `v`. -/
private lemma riemannSum_split_at_node {u v w : ℝ} {huw : u < w}
    (huv : u < v) (hvw : v < w)
    (P : TINT_DEF_00003_Partition u w huw) (hv : v ∈ P.nodes) (f : ℝ → ℝ) :
    let PL := TINT_LEM_00003_restrictLeft huv P hv
    let PR := TINT_LEM_00003_restrictRight hvw P hv
    PL.mesh ≤ P.mesh ∧ PR.mesh ≤ P.mesh ∧
    TINT_DEF_00003_riemannSum f P (TINT_DEF_00003_leftTag P) =
      TINT_DEF_00003_riemannSum f PL (TINT_DEF_00003_leftTag PL) +
      TINT_DEF_00003_riemannSum f PR (TINT_DEF_00003_leftTag PR) :=
  TINT_LEM_00003_sum_split_at_node huv hvw P hv (fun x y => f x * (y - x))

open Classical in
/-- `TINT-THM-00005` Parte (2) — Funcional de área de Cauchy `𝒜_C` sobre `C([a, b])`,
realizando los cuatro axiomas (A1)–(A4) de `TINT-DEF-00001`. -/
noncomputable def TINT_THM_00005_cauchyAreaFamily {a b : ℝ} (hab : a < b) :
    TINT_DEF_00001_AdditiveAreaFamily a b hab {f : ℝ → ℝ | ContinuousOn f (Set.Icc a b)} where
  area f u v :=
    if huv : u < v then
      if hf : ContinuousOn f (Set.Icc u v) then
        TINT_THM_00005_cauchyIntegral huv f hf
      else 0
    else 0
  A1_zero f _ u _ _ := by
    simp
  A2_add f hf u v w hau huv hvw hwb := by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    · rcases eq_or_lt_of_le hvw with rfl | hvw_lt
      · simp
      · have huw_lt : u < w := lt_trans huv_lt hvw_lt
        have hfuw : ContinuousOn f (Set.Icc u w) :=
          hf.mono (Set.Icc_subset_Icc hau hwb)
        have hfuv : ContinuousOn f (Set.Icc u v) :=
          hf.mono (Set.Icc_subset_Icc hau (le_trans (le_of_lt hvw_lt) hwb))
        have hfvw : ContinuousOn f (Set.Icc v w) :=
          hf.mono (Set.Icc_subset_Icc (le_trans hau (le_of_lt huv_lt)) hwb)
        rw [dif_pos huw_lt, dif_pos hfuw, dif_pos huv_lt, dif_pos hfuv, dif_pos hvw_lt, dif_pos hfvw]
        set Iuw := TINT_THM_00005_cauchyIntegral huw_lt f hfuw
        set Iuv := TINT_THM_00005_cauchyIntegral huv_lt f hfuv
        set Ivw := TINT_THM_00005_cauchyIntegral hvw_lt f hfvw
        by_contra hne
        have hpos : 0 < |Iuw - (Iuv + Ivw)| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hε3 : 0 < |Iuw - (Iuv + Ivw)| / 3 := by positivity
        obtain ⟨δuw, hδuw, hspec_uw⟩ := TINT_THM_00005_cauchyIntegral_spec huw_lt hfuw _ hε3
        obtain ⟨δuv, hδuv, hspec_uv⟩ := TINT_THM_00005_cauchyIntegral_spec huv_lt hfuv _ hε3
        obtain ⟨δvw, hδvw, hspec_vw⟩ := TINT_THM_00005_cauchyIntegral_spec hvw_lt hfvw _ hε3
        let δ := min δuw (min δuv δvw)
        have hδ : 0 < δ := lt_min hδuw (lt_min hδuv hδvw)
        obtain ⟨n, hn, _, hEmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt huw_lt hδ
        let P₀ := TINT_LEM_00003_equidistant huw_lt n hn
        let P := TINT_LEM_00003_insertNode P₀ huv_lt hvw_lt
        have hRef : P₀.Refines P := Finset.subset_insert v P₀.nodes
        have hPmesh : P.mesh < δ :=
          lt_of_le_of_lt (TINT_LEM_00003_mesh_le_of_refines hRef) hEmesh
        have hv_mem : v ∈ P.nodes := Finset.mem_insert_self v P₀.nodes
        have hsplit := riemannSum_split_at_node huv_lt hvw_lt P hv_mem f
        let PL := TINT_LEM_00003_restrictLeft huv_lt P hv_mem
        let PR := TINT_LEM_00003_restrictRight hvw_lt P hv_mem
        have h1 := hspec_uw P (TINT_DEF_00003_leftTag P) (lt_of_lt_of_le hPmesh (min_le_left _ _))
        have h2 := hspec_uv PL (TINT_DEF_00003_leftTag PL)
          (lt_of_le_of_lt hsplit.1 (lt_of_lt_of_le hPmesh (le_trans (min_le_right _ _) (min_le_left _ _))))
        have h3 := hspec_vw PR (TINT_DEF_00003_leftTag PR)
          (lt_of_le_of_lt hsplit.2.1 (lt_of_lt_of_le hPmesh (le_trans (min_le_right _ _) (min_le_right _ _))))
        have hRsplit : TINT_DEF_00003_riemannSum f P (TINT_DEF_00003_leftTag P) =
            TINT_DEF_00003_riemannSum f PL (TINT_DEF_00003_leftTag PL) +
            TINT_DEF_00003_riemannSum f PR (TINT_DEF_00003_leftTag PR) := hsplit.2.2
        rw [abs_lt] at h1 h2 h3
        have hbound : |Iuw - (Iuv + Ivw)| < |Iuw - (Iuv + Ivw)| := by
          rw [abs_lt]
          constructor <;> linarith
        exact lt_irrefl _ hbound
  A3_bounds f hf u v m M hau huv hvb hbounds := by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    · have hfuv : ContinuousOn f (Set.Icc u v) := hf.mono (Set.Icc_subset_Icc hau hvb)
      rw [dif_pos huv_lt, dif_pos hfuv]
      set I := TINT_THM_00005_cauchyIntegral huv_lt f hfuv
      have hR_bounds : ∀ (P : TINT_DEF_00003_Partition u v huv_lt),
          m * (v - u) ≤ TINT_DEF_00003_riemannSum f P (TINT_DEF_00003_leftTag P) ∧
          TINT_DEF_00003_riemannSum f P (TINT_DEF_00003_leftTag P) ≤ M * (v - u) := by
        intro P
        have hlo : ∑ k : Fin P.n, m * P.width k ≤
            ∑ k : Fin P.n, f (P.leftPt k) * P.width k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hsub := P.subinterval_subset_Icc k ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩
          exact mul_le_mul_of_nonneg_right (hbounds (P.leftPt k) hsub.1 hsub.2).1
            (le_of_lt (P.width_pos k))
        have hhi : ∑ k : Fin P.n, f (P.leftPt k) * P.width k ≤
            ∑ k : Fin P.n, M * P.width k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hsub := P.subinterval_subset_Icc k ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩
          exact mul_le_mul_of_nonneg_right (hbounds (P.leftPt k) hsub.1 hsub.2).2
            (le_of_lt (P.width_pos k))
        rw [← Finset.mul_sum, TINT_LEM_00003_sum_widths P] at hlo hhi
        exact ⟨hlo, hhi⟩
      constructor
      · by_contra hlt; push Not at hlt
        have hε : 0 < m * (v - u) - I := sub_pos.mpr hlt
        obtain ⟨δ, hδ, hspec⟩ := TINT_THM_00005_cauchyIntegral_spec huv_lt hfuv _ hε
        obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt huv_lt hδ
        let E := TINT_LEM_00003_equidistant huv_lt n hn
        have h1 := hspec E (TINT_DEF_00003_leftTag E) hmesh
        have h2 := (hR_bounds E).1
        rw [abs_lt] at h1
        linarith
      · by_contra hgt; push Not at hgt
        have hε : 0 < I - M * (v - u) := sub_pos.mpr hgt
        obtain ⟨δ, hδ, hspec⟩ := TINT_THM_00005_cauchyIntegral_spec huv_lt hfuv _ hε
        obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt huv_lt hδ
        let E := TINT_LEM_00003_equidistant huv_lt n hn
        have h1 := hspec E (TINT_DEF_00003_leftTag E) hmesh
        have h2 := (hR_bounds E).2
        rw [abs_lt] at h1
        linarith
  A4_add_fun f g hf hg hfg u v hau huv hvb := by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    · have hfuv : ContinuousOn f (Set.Icc u v) := hf.mono (Set.Icc_subset_Icc hau hvb)
      have hguv : ContinuousOn g (Set.Icc u v) := hg.mono (Set.Icc_subset_Icc hau hvb)
      have hfguv : ContinuousOn (fun t => f t + g t) (Set.Icc u v) :=
        hfg.mono (Set.Icc_subset_Icc hau hvb)
      simp only [dif_pos huv_lt, dif_pos hfguv, dif_pos hfuv, dif_pos hguv]
      set Ifg := TINT_THM_00005_cauchyIntegral huv_lt (fun t => f t + g t) hfguv
      set If := TINT_THM_00005_cauchyIntegral huv_lt f hfuv
      set Ig := TINT_THM_00005_cauchyIntegral huv_lt g hguv
      by_contra hne
      have hpos : 0 < |Ifg - (If + Ig)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hε3 : 0 < |Ifg - (If + Ig)| / 3 := by positivity
      obtain ⟨δfg, hδfg, hspec_fg⟩ := TINT_THM_00005_cauchyIntegral_spec huv_lt hfguv _ hε3
      obtain ⟨δf, hδf, hspec_f⟩ := TINT_THM_00005_cauchyIntegral_spec huv_lt hfuv _ hε3
      obtain ⟨δg, hδg, hspec_g⟩ := TINT_THM_00005_cauchyIntegral_spec huv_lt hguv _ hε3
      let δ := min δfg (min δf δg)
      have hδ : 0 < δ := lt_min hδfg (lt_min hδf hδg)
      obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt huv_lt hδ
      let E := TINT_LEM_00003_equidistant huv_lt n hn
      have h1 := hspec_fg E (TINT_DEF_00003_leftTag E) (lt_of_lt_of_le hmesh (min_le_left _ _))
      have h2 := hspec_f E (TINT_DEF_00003_leftTag E)
        (lt_of_lt_of_le hmesh (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h3 := hspec_g E (TINT_DEF_00003_leftTag E)
        (lt_of_lt_of_le hmesh (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hRadd : TINT_DEF_00003_riemannSum (fun t => f t + g t) E (TINT_DEF_00003_leftTag E) =
          TINT_DEF_00003_riemannSum f E (TINT_DEF_00003_leftTag E) +
          TINT_DEF_00003_riemannSum g E (TINT_DEF_00003_leftTag E) := by
        dsimp only [TINT_DEF_00003_riemannSum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [abs_lt] at h1 h2 h3
      have hbound : |Ifg - (If + Ig)| < |Ifg - (If + Ig)| := by
        rw [abs_lt]
        constructor <;> linarith
      exact lt_irrefl _ hbound

end TratadoIntegracion.Chapter2.Partitions
