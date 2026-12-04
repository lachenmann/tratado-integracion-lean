import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Rat.Denumerable

/-!
# Capítulo 3, Sección 3.4 — Integral múltiple de Riemann, teorema de Fubini y contenido de Peano–Jordan

Certificación en nivel `lean-structural` de los seis resultados de §3.4 de `TINT-C03 v1.0.0`
(`choice-use: none` en todos los nodos):

- `TINT-DEF-00008`: Rectángulos en `ℝⁿ`, particiones producto e integral múltiple de Darboux.
- `TINT-PRO-00016`: Propiedades estructurales y criterio de Darboux en `ℛ(Q)`.
- `TINT-THM-00014`: Teorema de Fubini para la integral de Riemann.
- `TINT-DEF-00009`: Frontera, contenido nulo en `ℝⁿ` y contenido de Peano–Jordan.
- `TINT-THM-00015`: Independencia del rectángulo envolvente y caracterización por la frontera.
- `TINT-CEX-00008`: Un conjunto acotado numerable no Jordan-medible en `ℝ²`.

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter3.MultipleRiemann

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux

/-! ### `TINT-DEF-00008` (§3.4.1): Rectángulos, particiones producto e integral múltiple de Darboux -/

/-- Rectángulo no degenerado en `ℝⁿ` (`Fin n → ℝ`), dado por extremos `lower i < upper i`. -/
structure TINT_DEF_00008_Rect (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  lt : ∀ i : Fin n, lower i < upper i

namespace TINT_DEF_00008_Rect

/-- Rectángulo cerrado `∏_{i=1}^n [a_i, b_i] ⊆ ℝⁿ`. -/
def toSet {n : ℕ} (Q : TINT_DEF_00008_Rect n) : Set (Fin n → ℝ) :=
  { x | ∀ i : Fin n, x i ∈ Set.Icc (Q.lower i) (Q.upper i) }

/-- Rectángulo abierto `∏_{i=1}^n (a_i, b_i) ⊆ ℝⁿ`. -/
def toOpenSet {n : ℕ} (Q : TINT_DEF_00008_Rect n) : Set (Fin n → ℝ) :=
  { x | ∀ i : Fin n, x i ∈ Set.Ioo (Q.lower i) (Q.upper i) }

/-- Volumen elemental `vol(Q) := ∏_{i=1}^n (b_i - a_i) > 0`. -/
def vol {n : ℕ} (Q : TINT_DEF_00008_Rect n) : ℝ :=
  ∏ i : Fin n, (Q.upper i - Q.lower i)

lemma vol_pos {n : ℕ} (Q : TINT_DEF_00008_Rect n) : 0 < Q.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (Q.lt i)

lemma toSet_nonempty {n : ℕ} (Q : TINT_DEF_00008_Rect n) : Q.toSet.Nonempty :=
  ⟨Q.lower, fun i => ⟨le_rfl, le_of_lt (Q.lt i)⟩⟩

lemma toOpenSet_subset_toSet {n : ℕ} (Q : TINT_DEF_00008_Rect n) : Q.toOpenSet ⊆ Q.toSet :=
  fun _ hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩

end TINT_DEF_00008_Rect

/-- Bola cúbica abierta `B_r^∞(x) := { z ∈ ℝⁿ : ∀ i, |z_i - x_i| < r }`. -/
def TINT_DEF_00008_ballInf {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  { z | ∀ i : Fin n, |z i - x i| < r }

/-- Partición producto `P = (P_1, ..., P_n)` de un rectángulo `Q ⊂ ℝⁿ`. -/
abbrev TINT_DEF_00008_ProdPartition {n : ℕ} (Q : TINT_DEF_00008_Rect n) :=
  ∀ i : Fin n, TINT_DEF_00003_Partition (Q.lower i) (Q.upper i) (Q.lt i)

/-- Índices de los subrectángulos `𝒮(P)` de una partición producto `P`. -/
abbrev TINT_DEF_00008_SubIdx {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P : TINT_DEF_00008_ProdPartition Q) :=
  ∀ i : Fin n, Fin (P i).n

/-- Subrectángulo `R_k = ∏_i [x_{k_i - 1}^{(i)}, x_{k_i}^{(i)}]` asociado al multi-índice `k`. -/
noncomputable def TINT_DEF_00008_subRect {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P : TINT_DEF_00008_ProdPartition Q) (k : TINT_DEF_00008_SubIdx P) : TINT_DEF_00008_Rect n where
  lower i := (P i).leftPt (k i)
  upper i := (P i).rightPt (k i)
  lt i := (P i).leftPt_lt_rightPt (k i)

lemma subRect_subset {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P : TINT_DEF_00008_ProdPartition Q) (k : TINT_DEF_00008_SubIdx P) :
    (TINT_DEF_00008_subRect P k).toSet ⊆ Q.toSet :=
  fun _ hx i => (P i).subinterval_subset_Icc (k i) (hx i)

lemma subRect_vol_eq {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P : TINT_DEF_00008_ProdPartition Q) (k : TINT_DEF_00008_SubIdx P) :
    (TINT_DEF_00008_subRect P k).vol = ∏ i : Fin n, (P i).width (k i) := rfl

/-- Relación de refinamiento `P ⪯ P'` entre particiones producto. -/
def TINT_DEF_00008_Refines {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P P' : TINT_DEF_00008_ProdPartition Q) : Prop :=
  ∀ i : Fin n, (P i).Refines (P' i)

/-- Ínfimo y supremo de `f` sobre el subrectángulo `R_k`. -/
noncomputable def TINT_DEF_00008_subInf {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (f : (Fin n → ℝ) → ℝ) (P : TINT_DEF_00008_ProdPartition Q) (k : TINT_DEF_00008_SubIdx P) : ℝ :=
  sInf (f '' (TINT_DEF_00008_subRect P k).toSet)

noncomputable def TINT_DEF_00008_subSup {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (f : (Fin n → ℝ) → ℝ) (P : TINT_DEF_00008_ProdPartition Q) (k : TINT_DEF_00008_SubIdx P) : ℝ :=
  sSup (f '' (TINT_DEF_00008_subRect P k).toSet)

/-- Sumas inferior y superior de Darboux en `ℝⁿ`. -/
noncomputable def TINT_DEF_00008_lowerSum {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (f : (Fin n → ℝ) → ℝ) (P : TINT_DEF_00008_ProdPartition Q) : ℝ :=
  ∑ k : TINT_DEF_00008_SubIdx P, TINT_DEF_00008_subInf f P k * (TINT_DEF_00008_subRect P k).vol

noncomputable def TINT_DEF_00008_upperSum {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (f : (Fin n → ℝ) → ℝ) (P : TINT_DEF_00008_ProdPartition Q) : ℝ :=
  ∑ k : TINT_DEF_00008_SubIdx P, TINT_DEF_00008_subSup f P k * (TINT_DEF_00008_subRect P k).vol

/-- Integrales inferior y superior de Darboux sobre `Q ⊂ ℝⁿ`. -/
noncomputable def TINT_DEF_00008_lowerIntegral {n : ℕ} (Q : TINT_DEF_00008_Rect n)
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  sSup (Set.range (TINT_DEF_00008_lowerSum (Q := Q) f))

noncomputable def TINT_DEF_00008_upperIntegral {n : ℕ} (Q : TINT_DEF_00008_Rect n)
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  sInf (Set.range (TINT_DEF_00008_upperSum (Q := Q) f))

/-- Espacio `ℛ(Q)` de funciones acotadas Riemann–Darboux integrables sobre `Q ⊂ ℝⁿ`. -/
def TINT_DEF_00008_RiemannSet {n : ℕ} (Q : TINT_DEF_00008_Rect n) : Set ((Fin n → ℝ) → ℝ) :=
  { f | (∃ m M : ℝ, ∀ x ∈ Q.toSet, m ≤ f x ∧ f x ≤ M) ∧
        TINT_DEF_00008_lowerIntegral Q f = TINT_DEF_00008_upperIntegral Q f }

/-- Integral múltiple `∫_Q f`. -/
noncomputable def TINT_DEF_00008_integral {n : ℕ} (Q : TINT_DEF_00008_Rect n)
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  TINT_DEF_00008_lowerIntegral Q f

/-! ### `TINT-PRO-00016` (§3.4.2): Propiedades estructurales y criterio de Darboux en `ℛ(Q)` -/

/-- Partición producto equidistante por defecto en `Q`. -/
noncomputable def defaultProdPartition {n : ℕ} (Q : TINT_DEF_00008_Rect n) :
    TINT_DEF_00008_ProdPartition Q :=
  fun i => TINT_LEM_00003_equidistant (Q.lt i) 1 Nat.one_pos

/-- Refinamiento común de dos particiones producto. -/
noncomputable def prodCommonRefinement {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P₁ P₂ : TINT_DEF_00008_ProdPartition Q) : TINT_DEF_00008_ProdPartition Q :=
  fun i => TINT_LEM_00003_commonRefinement (P₁ i) (P₂ i)

/-- `TINT-PRO-00016` (Parte 1): Descomposición del volumen y cotas `m·vol(Q) ≤ s ≤ S ≤ M·vol(Q)`. -/
theorem TINT_PRO_00016_vol_decomp {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    (P : TINT_DEF_00008_ProdPartition Q) :
    ∑ k : TINT_DEF_00008_SubIdx P, (TINT_DEF_00008_subRect P k).vol = Q.vol := by
  simp_rw [subRect_vol_eq]
  rw [← Fintype.prod_sum (fun i j => (P i).width j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact TINT_LEM_00003_sum_widths (P i)

theorem TINT_PRO_00016_darboux_bounds {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    {f : (Fin n → ℝ) → ℝ} {m M : ℝ} (hbd : ∀ x ∈ Q.toSet, m ≤ f x ∧ f x ≤ M)
    (P : TINT_DEF_00008_ProdPartition Q) :
    m * Q.vol ≤ TINT_DEF_00008_lowerSum f P ∧
    TINT_DEF_00008_lowerSum f P ≤ TINT_DEF_00008_upperSum f P ∧
    TINT_DEF_00008_upperSum f P ≤ M * Q.vol := by
  have hsub : ∀ k : TINT_DEF_00008_SubIdx P,
      m ≤ TINT_DEF_00008_subInf f P k ∧
      TINT_DEF_00008_subInf f P k ≤ TINT_DEF_00008_subSup f P k ∧
      TINT_DEF_00008_subSup f P k ≤ M := by
    intro k
    have hne : (f '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
      (TINT_DEF_00008_subRect P k).toSet_nonempty.image f
    have hba : BddAbove (f '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).2⟩
    have hbb : BddBelow (f '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).1⟩
    obtain ⟨x₀, hx₀⟩ := (TINT_DEF_00008_subRect P k).toSet_nonempty
    refine ⟨le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).1), ?_,
      csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).2)⟩
    exact le_trans (csInf_le hbb ⟨x₀, hx₀, rfl⟩) (le_csSup hba ⟨x₀, hx₀, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [← TINT_PRO_00016_vol_decomp P, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hsub k).1 (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
  · exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hsub k).2.1 (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
  · rw [← TINT_PRO_00016_vol_decomp P, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hsub k).2.2 (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)

/-- `TINT-PRO-00016` (Parte 2): Monotonía bajo refinamiento, separación global y existencia de
las integrales inferior y superior. -/
theorem TINT_PRO_00016_refinement_mono {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    {f : (Fin n → ℝ) → ℝ} {m M : ℝ} (hbd : ∀ x ∈ Q.toSet, m ≤ f x ∧ f x ≤ M)
    {P P' : TINT_DEF_00008_ProdPartition Q} (hRef : TINT_DEF_00008_Refines P P') :
    TINT_DEF_00008_lowerSum f P ≤ TINT_DEF_00008_lowerSum f P' ∧
    TINT_DEF_00008_lowerSum f P' ≤ TINT_DEF_00008_upperSum f P' ∧
    TINT_DEF_00008_upperSum f P' ≤ TINT_DEF_00008_upperSum f P := by
  classical
  let cov : TINT_DEF_00008_SubIdx P' → TINT_DEF_00008_SubIdx P :=
    fun k' i => TINT_LEM_00003_coverIdx (hRef i) (k' i)
  have hcov_sub : ∀ k' : TINT_DEF_00008_SubIdx P',
      (TINT_DEF_00008_subRect P' k').toSet ⊆ (TINT_DEF_00008_subRect P (cov k')).toSet := by
    intro k' x hx i
    have hspec := TINT_LEM_00003_coverIdx_spec (hRef i) (k' i)
    exact ⟨le_trans hspec.1 (hx i).1, le_trans (hx i).2 hspec.2⟩
  have hfiber_vol : ∀ k : TINT_DEF_00008_SubIdx P,
      ∑ k' ∈ Finset.univ.filter (fun k' => cov k' = k), (TINT_DEF_00008_subRect P' k').vol =
      (TINT_DEF_00008_subRect P k).vol := by
    intro k
    let S : ∀ i : Fin n, Finset (Fin (P' i).n) :=
      fun i => Finset.univ.filter (fun j' => TINT_LEM_00003_coverIdx (hRef i) j' = k i)
    have hfilt_eq : Finset.univ.filter (fun k' : TINT_DEF_00008_SubIdx P' => cov k' = k) =
        Fintype.piFinset S := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, cov,
        funext_iff]
    rw [hfilt_eq]
    simp_rw [subRect_vol_eq]
    rw [← Finset.prod_univ_sum (t := S) (f := fun i j' => (P' i).width j')]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hreg := TINT_LEM_00003_sum_regroup (hRef i) (fun r => if r = k i then (1 : ℝ) else 0)
    have hL : ∑ r : Fin (P i).n, (if r = k i then (1 : ℝ) else 0) * (P i).width r = (P i).width (k i) := by
      simp
    have hR : ∑ j' : Fin (P' i).n, (if TINT_LEM_00003_coverIdx (hRef i) j' = k i then (1 : ℝ) else 0) * (P' i).width j' =
        ∑ j' ∈ S i, (P' i).width j' := by
      have hrew : ∀ j' : Fin (P' i).n,
          (if TINT_LEM_00003_coverIdx (hRef i) j' = k i then (1 : ℝ) else 0) * (P' i).width j' =
          if TINT_LEM_00003_coverIdx (hRef i) j' = k i then (P' i).width j' else 0 := fun j' => by
        split_ifs <;> ring
      simp_rw [hrew]
      rw [← Finset.sum_filter]
    linarith
  have hlow : TINT_DEF_00008_lowerSum f P ≤ TINT_DEF_00008_lowerSum f P' := by
    unfold TINT_DEF_00008_lowerSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := cov) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← hfiber_vol k, Finset.mul_sum]
    refine Finset.sum_le_sum fun k' hk' => ?_
    have hck : cov k' = k := (Finset.mem_filter.mp hk').2
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P' k').vol_pos)
    have hbb : BddBelow (f '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).1⟩
    have hne' : (f '' (TINT_DEF_00008_subRect P' k').toSet).Nonempty :=
      (TINT_DEF_00008_subRect P' k').toSet_nonempty.image f
    exact csInf_le_csInf hbb hne' (Set.image_mono (hck ▸ hcov_sub k'))
  have hup : TINT_DEF_00008_upperSum f P' ≤ TINT_DEF_00008_upperSum f P := by
    unfold TINT_DEF_00008_upperSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := cov) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← hfiber_vol k, Finset.mul_sum]
    refine Finset.sum_le_sum fun k' hk' => ?_
    have hck : cov k' = k := (Finset.mem_filter.mp hk').2
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P' k').vol_pos)
    have hba : BddAbove (f '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).2⟩
    have hne' : (f '' (TINT_DEF_00008_subRect P' k').toSet).Nonempty :=
      (TINT_DEF_00008_subRect P' k').toSet_nonempty.image f
    exact csSup_le_csSup hba hne' (Set.image_mono (hck ▸ hcov_sub k'))
  exact ⟨hlow, (TINT_PRO_00016_darboux_bounds hbd P').2.1, hup⟩

theorem TINT_PRO_00016_lower_le_upper {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    {f : (Fin n → ℝ) → ℝ} {m M : ℝ} (hbd : ∀ x ∈ Q.toSet, m ≤ f x ∧ f x ≤ M) :
    (∀ P₁ P₂ : TINT_DEF_00008_ProdPartition Q,
      TINT_DEF_00008_lowerSum f P₁ ≤ TINT_DEF_00008_upperSum f P₂) ∧
    (∀ P : TINT_DEF_00008_ProdPartition Q,
      TINT_DEF_00008_lowerSum f P ≤ TINT_DEF_00008_lowerIntegral Q f ∧
      TINT_DEF_00008_upperIntegral Q f ≤ TINT_DEF_00008_upperSum f P) ∧
    TINT_DEF_00008_lowerIntegral Q f ≤ TINT_DEF_00008_upperIntegral Q f := by
  have hsep : ∀ P₁ P₂ : TINT_DEF_00008_ProdPartition Q,
      TINT_DEF_00008_lowerSum f P₁ ≤ TINT_DEF_00008_upperSum f P₂ := by
    intro P₁ P₂
    let Pstar := prodCommonRefinement P₁ P₂
    have h1 := TINT_PRO_00016_refinement_mono hbd (P := P₁) (P' := Pstar) (fun _ => Finset.subset_union_left)
    have h2 := TINT_PRO_00016_refinement_mono hbd (P := P₂) (P' := Pstar) (fun _ => Finset.subset_union_right)
    linarith [h1.1, h1.2.1, h2.2.2]
  have hba : BddAbove (Set.range (TINT_DEF_00008_lowerSum (Q := Q) f)) :=
    ⟨M * Q.vol, by rintro _ ⟨P, rfl⟩; exact le_trans (TINT_PRO_00016_darboux_bounds hbd P).2.1 (TINT_PRO_00016_darboux_bounds hbd P).2.2⟩
  have hbb : BddBelow (Set.range (TINT_DEF_00008_upperSum (Q := Q) f)) :=
    ⟨m * Q.vol, by rintro _ ⟨P, rfl⟩; exact le_trans (TINT_PRO_00016_darboux_bounds hbd P).1 (TINT_PRO_00016_darboux_bounds hbd P).2.1⟩
  have hneL : (Set.range (TINT_DEF_00008_lowerSum (Q := Q) f)).Nonempty := ⟨_, defaultProdPartition Q, rfl⟩
  have hneU : (Set.range (TINT_DEF_00008_upperSum (Q := Q) f)).Nonempty := ⟨_, defaultProdPartition Q, rfl⟩
  refine ⟨hsep, fun P => ⟨le_csSup hba ⟨P, rfl⟩, csInf_le hbb ⟨P, rfl⟩⟩, ?_⟩
  refine le_csInf hneU ?_
  rintro _ ⟨P₂, rfl⟩
  refine csSup_le hneL ?_
  rintro _ ⟨P₁, rfl⟩
  exact hsep P₁ P₂

/-- `TINT-PRO-00016` (Parte 3a): Criterio de Darboux en `ℝⁿ`. -/
theorem TINT_PRO_00016_darboux_criterion {n : ℕ} {Q : TINT_DEF_00008_Rect n}
    {f : (Fin n → ℝ) → ℝ} {m M : ℝ} (hbd : ∀ x ∈ Q.toSet, m ≤ f x ∧ f x ≤ M) :
    f ∈ TINT_DEF_00008_RiemannSet Q ↔
      ∀ ε > 0, ∃ P : TINT_DEF_00008_ProdPartition Q,
        TINT_DEF_00008_upperSum f P - TINT_DEF_00008_lowerSum f P < ε := by
  have hord := TINT_PRO_00016_lower_le_upper hbd
  constructor
  · intro hf ε hε
    have heq : TINT_DEF_00008_lowerIntegral Q f = TINT_DEF_00008_upperIntegral Q f := hf.2
    have hneL : (Set.range (TINT_DEF_00008_lowerSum (Q := Q) f)).Nonempty := ⟨_, defaultProdPartition Q, rfl⟩
    have hneU : (Set.range (TINT_DEF_00008_upperSum (Q := Q) f)).Nonempty := ⟨_, defaultProdPartition Q, rfl⟩
    obtain ⟨_, ⟨P₁, rfl⟩, hP₁⟩ := exists_lt_of_lt_csSup hneL
      (by linarith : TINT_DEF_00008_lowerIntegral Q f - ε / 2 < TINT_DEF_00008_lowerIntegral Q f)
    obtain ⟨_, ⟨P₂, rfl⟩, hP₂⟩ := exists_lt_of_csInf_lt hneU
      (by rw [← heq]; linarith : TINT_DEF_00008_upperIntegral Q f < TINT_DEF_00008_lowerIntegral Q f + ε / 2)
    let Pstar := prodCommonRefinement P₁ P₂
    have h1 := TINT_PRO_00016_refinement_mono hbd (P := P₁) (P' := Pstar) (fun _ => Finset.subset_union_left)
    have h2 := TINT_PRO_00016_refinement_mono hbd (P := P₂) (P' := Pstar) (fun _ => Finset.subset_union_right)
    exact ⟨Pstar, by linarith [hP₁, hP₂, h1.1, h2.2.2]⟩
  · intro hcrit
    refine ⟨⟨m, M, hbd⟩, ?_⟩
    by_contra hne
    have hlt : TINT_DEF_00008_lowerIntegral Q f < TINT_DEF_00008_upperIntegral Q f :=
      lt_of_le_of_ne hord.2.2 hne
    obtain ⟨P, hP⟩ := hcrit _ (sub_pos.mpr hlt)
    have h1 := (hord.2.1 P).1
    have h2 := (hord.2.1 P).2
    linarith

/-- `TINT-PRO-00016` (Parte 3b): Linealidad y monotonía de la integral múltiple. -/
theorem TINT_PRO_00016_add {n : ℕ} {Q : TINT_DEF_00008_Rect n} {f g : (Fin n → ℝ) → ℝ}
    (hf : f ∈ TINT_DEF_00008_RiemannSet Q) (hg : g ∈ TINT_DEF_00008_RiemannSet Q) :
    (fun x => f x + g x) ∈ TINT_DEF_00008_RiemannSet Q ∧
    TINT_DEF_00008_integral Q (fun x => f x + g x) =
      TINT_DEF_00008_integral Q f + TINT_DEF_00008_integral Q g := by
  have ⟨⟨mf, Mf, hbdf⟩, heqf⟩ := hf
  have ⟨⟨mg, Mg, hbdg⟩, heqg⟩ := hg
  have hbdfg : ∀ x ∈ Q.toSet, mf + mg ≤ f x + g x ∧ f x + g x ≤ Mf + Mg :=
    fun x hx => ⟨by linarith [(hbdf x hx).1, (hbdg x hx).1], by linarith [(hbdf x hx).2, (hbdg x hx).2]⟩
  have hsum_ineq : ∀ P : TINT_DEF_00008_ProdPartition Q,
      TINT_DEF_00008_lowerSum f P + TINT_DEF_00008_lowerSum g P ≤
        TINT_DEF_00008_lowerSum (fun x => f x + g x) P ∧
      TINT_DEF_00008_upperSum (fun x => f x + g x) P ≤
        TINT_DEF_00008_upperSum f P + TINT_DEF_00008_upperSum g P := by
    intro P
    unfold TINT_DEF_00008_lowerSum TINT_DEF_00008_upperSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    constructor
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
      have hne : ((fun x => f x + g x) '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
        (TINT_DEF_00008_subRect P k).toSet_nonempty.image _
      refine le_csInf hne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hbbf : BddBelow (f '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨mf, by rintro _ ⟨t, ht, rfl⟩; exact (hbdf t (subRect_subset P k ht)).1⟩
      have hbbg : BddBelow (g '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨mg, by rintro _ ⟨t, ht, rfl⟩; exact (hbdg t (subRect_subset P k ht)).1⟩
      exact add_le_add (csInf_le hbbf ⟨x, hx, rfl⟩) (csInf_le hbbg ⟨x, hx, rfl⟩)
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
      have hne : ((fun x => f x + g x) '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
        (TINT_DEF_00008_subRect P k).toSet_nonempty.image _
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hbaf : BddAbove (f '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨Mf, by rintro _ ⟨t, ht, rfl⟩; exact (hbdf t (subRect_subset P k ht)).2⟩
      have hbag : BddAbove (g '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨Mg, by rintro _ ⟨t, ht, rfl⟩; exact (hbdg t (subRect_subset P k ht)).2⟩
      exact add_le_add (le_csSup hbaf ⟨x, hx, rfl⟩) (le_csSup hbag ⟨x, hx, rfl⟩)
  have hint : (fun x => f x + g x) ∈ TINT_DEF_00008_RiemannSet Q := by
    rw [TINT_PRO_00016_darboux_criterion hbdfg]
    intro ε hε
    obtain ⟨P₁, hP₁⟩ := (TINT_PRO_00016_darboux_criterion hbdf).mp hf (ε / 2) (by linarith)
    obtain ⟨P₂, hP₂⟩ := (TINT_PRO_00016_darboux_criterion hbdg).mp hg (ε / 2) (by linarith)
    let Pstar := prodCommonRefinement P₁ P₂
    have h1 := TINT_PRO_00016_refinement_mono hbdf (P := P₁) (P' := Pstar) (fun _ => Finset.subset_union_left)
    have h2 := TINT_PRO_00016_refinement_mono hbdg (P := P₂) (P' := Pstar) (fun _ => Finset.subset_union_right)
    have h3 := hsum_ineq Pstar
    exact ⟨Pstar, by linarith [hP₁, hP₂, h1.1, h1.2.2, h2.1, h2.2.2, h3.1, h3.2]⟩
  refine ⟨hint, ?_⟩
  have hval : ∀ ε > 0, |TINT_DEF_00008_integral Q (fun x => f x + g x) -
      (TINT_DEF_00008_integral Q f + TINT_DEF_00008_integral Q g)| < ε := by
    intro ε hε
    obtain ⟨P₁, hP₁⟩ := (TINT_PRO_00016_darboux_criterion hbdf).mp hf (ε / 2) (by linarith)
    obtain ⟨P₂, hP₂⟩ := (TINT_PRO_00016_darboux_criterion hbdg).mp hg (ε / 2) (by linarith)
    let Pstar := prodCommonRefinement P₁ P₂
    have h1 := TINT_PRO_00016_refinement_mono hbdf (P := P₁) (P' := Pstar) (fun _ => Finset.subset_union_left)
    have h2 := TINT_PRO_00016_refinement_mono hbdg (P := P₂) (P' := Pstar) (fun _ => Finset.subset_union_right)
    have h3 := hsum_ineq Pstar
    have hof := (TINT_PRO_00016_lower_le_upper hbdf).2.1 Pstar
    have hog := (TINT_PRO_00016_lower_le_upper hbdg).2.1 Pstar
    have hofg := (TINT_PRO_00016_lower_le_upper hbdfg).2.1 Pstar
    have heqfg : TINT_DEF_00008_lowerIntegral Q (fun x => f x + g x) =
        TINT_DEF_00008_upperIntegral Q (fun x => f x + g x) := hint.2
    unfold TINT_DEF_00008_integral
    rw [abs_lt]
    constructor <;> linarith [hof.1, hof.2, hog.1, hog.2, hofg.1, hofg.2, heqf, heqg, heqfg,
      hP₁, hP₂, h1.1, h1.2.2, h2.1, h2.2.2, h3.1, h3.2]
  by_contra hne
  have hpos : 0 < |TINT_DEF_00008_integral Q (fun x => f x + g x) -
      (TINT_DEF_00008_integral Q f + TINT_DEF_00008_integral Q g)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [hval _ hpos]

theorem TINT_PRO_00016_smul {n : ℕ} {Q : TINT_DEF_00008_Rect n} {f : (Fin n → ℝ) → ℝ} (c : ℝ)
    (hf : f ∈ TINT_DEF_00008_RiemannSet Q) :
    (fun x => c * f x) ∈ TINT_DEF_00008_RiemannSet Q ∧
    TINT_DEF_00008_integral Q (fun x => c * f x) = c * TINT_DEF_00008_integral Q f := by
  have ⟨⟨m, M, hbd⟩, heqf⟩ := hf
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hbd' : ∀ x ∈ Q.toSet, c * M ≤ c * f x ∧ c * f x ≤ c * m := fun x hx =>
      ⟨mul_le_mul_of_nonpos_left (hbd x hx).2 (le_of_lt hc),
       mul_le_mul_of_nonpos_left (hbd x hx).1 (le_of_lt hc)⟩
    have hswap : ∀ P : TINT_DEF_00008_ProdPartition Q,
        TINT_DEF_00008_lowerSum (fun x => c * f x) P = c * TINT_DEF_00008_upperSum f P ∧
        TINT_DEF_00008_upperSum (fun x => c * f x) P = c * TINT_DEF_00008_lowerSum f P := by
      intro P
      unfold TINT_DEF_00008_lowerSum TINT_DEF_00008_upperSum
      rw [Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hinf : TINT_DEF_00008_subInf (fun x => c * f x) P k = c * TINT_DEF_00008_subSup f P k := by
          unfold TINT_DEF_00008_subInf TINT_DEF_00008_subSup
          have hne : (f '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
            (TINT_DEF_00008_subRect P k).toSet_nonempty.image f
          have hba : BddAbove (f '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).2⟩
          have hbb' : BddBelow ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨c * M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd' x (subRect_subset P k hx)).1⟩
          apply le_antisymm
          · by_contra hlt; push Not at hlt
            have hneg : 0 < -c := neg_pos.mpr hc
            have hc_ne : c ≠ 0 := ne_of_lt hc
            have hlt_eps : 0 < (sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) - c * sSup (f '' (TINT_DEF_00008_subRect P k).toSet)) / (-c) :=
              div_pos (sub_pos.mpr hlt) hneg
            obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_lt_csSup hne
              (by linarith : sSup (f '' (TINT_DEF_00008_subRect P k).toSet) - (sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) - c * sSup (f '' (TINT_DEF_00008_subRect P k).toSet)) / (-c) < sSup (f '' (TINT_DEF_00008_subRect P k).toSet))
            have hle := csInf_le hbb' ⟨x, hx, rfl⟩
            have h1 := mul_lt_mul_of_neg_left hfx hc
            have hsimp : c * (sSup (f '' (TINT_DEF_00008_subRect P k).toSet) - (sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) - c * sSup (f '' (TINT_DEF_00008_subRect P k).toSet)) / (-c)) = sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) := by
              field_simp; ring
            linarith
          · refine le_csInf ((TINT_DEF_00008_subRect P k).toSet_nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            exact mul_le_mul_of_nonpos_left (le_csSup hba ⟨x, hx, rfl⟩) (le_of_lt hc)
        rw [hinf, mul_assoc]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hsup : TINT_DEF_00008_subSup (fun x => c * f x) P k = c * TINT_DEF_00008_subInf f P k := by
          unfold TINT_DEF_00008_subInf TINT_DEF_00008_subSup
          have hne : (f '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
            (TINT_DEF_00008_subRect P k).toSet_nonempty.image f
          have hbb : BddBelow (f '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).1⟩
          have hba' : BddAbove ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd' x (subRect_subset P k hx)).2⟩
          apply le_antisymm
          · refine csSup_le ((TINT_DEF_00008_subRect P k).toSet_nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            exact mul_le_mul_of_nonpos_left (csInf_le hbb ⟨x, hx, rfl⟩) (le_of_lt hc)
          · by_contra hlt; push Not at hlt
            have hneg : 0 < -c := neg_pos.mpr hc
            have hc_ne : c ≠ 0 := ne_of_lt hc
            have hlt_eps : 0 < (c * sInf (f '' (TINT_DEF_00008_subRect P k).toSet) - sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet)) / (-c) :=
              div_pos (sub_pos.mpr hlt) hneg
            obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_csInf_lt hne
              (by linarith : sInf (f '' (TINT_DEF_00008_subRect P k).toSet) < sInf (f '' (TINT_DEF_00008_subRect P k).toSet) + (c * sInf (f '' (TINT_DEF_00008_subRect P k).toSet) - sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet)) / (-c))
            have hle := le_csSup hba' ⟨x, hx, rfl⟩
            have h1 := mul_lt_mul_of_neg_left hfx hc
            have hsimp : c * (sInf (f '' (TINT_DEF_00008_subRect P k).toSet) + (c * sInf (f '' (TINT_DEF_00008_subRect P k).toSet) - sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet)) / (-c)) = sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) := by
              field_simp; ring
            linarith
        rw [hsup, mul_assoc]
    have hint : (fun x => c * f x) ∈ TINT_DEF_00008_RiemannSet Q := by
      rw [TINT_PRO_00016_darboux_criterion hbd']
      intro ε hε
      obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf (ε / (-c)) (div_pos hε (neg_pos.mpr hc))
      refine ⟨P, ?_⟩
      rw [(hswap P).1, (hswap P).2]
      have hc_ne : c ≠ 0 := ne_of_lt hc
      have h1 : (-c) * (TINT_DEF_00008_upperSum f P - TINT_DEF_00008_lowerSum f P) < (-c) * (ε / (-c)) :=
        mul_lt_mul_of_pos_left hP (neg_pos.mpr hc)
      have h2 : (-c) * (ε / (-c)) = ε := by field_simp
      linarith
    refine ⟨hint, ?_⟩
    have hval : ∀ ε > 0, |TINT_DEF_00008_integral Q (fun x => c * f x) - c * TINT_DEF_00008_integral Q f| < ε := by
      intro ε hε
      obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf (ε / (-c)) (div_pos hε (neg_pos.mpr hc))
      have hof := (TINT_PRO_00016_lower_le_upper hbd).2.1 P
      have hof' := (TINT_PRO_00016_lower_le_upper hbd').2.1 P
      have heq' := hint.2
      have hsw := hswap P
      have hc_ne : c ≠ 0 := ne_of_lt hc
      have hmul : (-c) * (TINT_DEF_00008_upperSum f P - TINT_DEF_00008_lowerSum f P) < ε := by
        have h1 := mul_lt_mul_of_pos_left hP (neg_pos.mpr hc)
        have h2 : (-c) * (ε / (-c)) = ε := by field_simp
        linarith
      unfold TINT_DEF_00008_integral
      rw [abs_lt]
      constructor <;> nlinarith [hof.1, hof.2, hof'.1, hof'.2, heqf, heq', hsw.1, hsw.2, hmul]
    by_contra hne
    linarith [hval _ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  · have hbd0 : ∀ x ∈ Q.toSet, (0 : ℝ) ≤ (0 : ℝ) * f x ∧ (0 : ℝ) * f x ≤ 0 := fun _ _ => by simp
    have hzero : ∀ P : TINT_DEF_00008_ProdPartition Q,
        TINT_DEF_00008_lowerSum (fun x => (0 : ℝ) * f x) P = 0 ∧
        TINT_DEF_00008_upperSum (fun x => (0 : ℝ) * f x) P = 0 := by
      intro P
      have hfun : (fun x : Fin n → ℝ => (0 : ℝ) * f x) = fun _ => 0 := by funext _; simp
      rw [hfun]
      have h0 : ∀ k : TINT_DEF_00008_SubIdx P,
          TINT_DEF_00008_subInf (fun _ => (0 : ℝ)) P k = 0 ∧
          TINT_DEF_00008_subSup (fun _ => (0 : ℝ)) P k = 0 := by
        intro k
        have himg : ((fun _ : Fin n → ℝ => (0 : ℝ)) '' (TINT_DEF_00008_subRect P k).toSet) = {0} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨_, (TINT_DEF_00008_subRect P k).toSet_nonempty.some_mem, rfl⟩⟩
        simp [TINT_DEF_00008_subInf, TINT_DEF_00008_subSup, himg]
      exact ⟨Finset.sum_eq_zero fun k _ => by rw [(h0 k).1, zero_mul],
             Finset.sum_eq_zero fun k _ => by rw [(h0 k).2, zero_mul]⟩
    have hint : (fun x => (0 : ℝ) * f x) ∈ TINT_DEF_00008_RiemannSet Q := by
      rw [TINT_PRO_00016_darboux_criterion hbd0]
      intro ε hε
      exact ⟨defaultProdPartition Q, by rw [(hzero _).1, (hzero _).2, sub_self]; exact hε⟩
    refine ⟨hint, ?_⟩
    rw [zero_mul]
    unfold TINT_DEF_00008_integral TINT_DEF_00008_lowerIntegral
    have hrg : Set.range (TINT_DEF_00008_lowerSum (Q := Q) (fun x => (0 : ℝ) * f x)) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨P, rfl⟩; exact (hzero P).1, by rintro rfl; exact ⟨defaultProdPartition Q, (hzero _).1⟩⟩
    rw [hrg, csSup_singleton]
  · have hbd' : ∀ x ∈ Q.toSet, c * m ≤ c * f x ∧ c * f x ≤ c * M := fun x hx =>
      ⟨mul_le_mul_of_nonneg_left (hbd x hx).1 (le_of_lt hc),
       mul_le_mul_of_nonneg_left (hbd x hx).2 (le_of_lt hc)⟩
    have hscale : ∀ P : TINT_DEF_00008_ProdPartition Q,
        TINT_DEF_00008_lowerSum (fun x => c * f x) P = c * TINT_DEF_00008_lowerSum f P ∧
        TINT_DEF_00008_upperSum (fun x => c * f x) P = c * TINT_DEF_00008_upperSum f P := by
      intro P
      unfold TINT_DEF_00008_lowerSum TINT_DEF_00008_upperSum
      rw [Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hinf : TINT_DEF_00008_subInf (fun x => c * f x) P k = c * TINT_DEF_00008_subInf f P k := by
          unfold TINT_DEF_00008_subInf
          have hne : (f '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
            (TINT_DEF_00008_subRect P k).toSet_nonempty.image f
          have hbb : BddBelow (f '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).1⟩
          have hbb' : BddBelow ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd' x (subRect_subset P k hx)).1⟩
          apply le_antisymm
          · by_contra hlt; push Not at hlt
            obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_csInf_lt hne
              (by have := div_pos (sub_pos.mpr hlt) hc; linarith :
                sInf (f '' (TINT_DEF_00008_subRect P k).toSet) <
                sInf (f '' (TINT_DEF_00008_subRect P k).toSet) +
                (sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) - c * sInf (f '' (TINT_DEF_00008_subRect P k).toSet)) / c)
            have hle := csInf_le hbb' ⟨x, hx, rfl⟩
            have h1 := mul_lt_mul_of_pos_left hfx hc
            have hne_c : c ≠ 0 := ne_of_gt hc
            have hsimp : c * (sInf (f '' (TINT_DEF_00008_subRect P k).toSet) +
                (sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) - c * sInf (f '' (TINT_DEF_00008_subRect P k).toSet)) / c) =
                sInf ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) := by field_simp; ring
            linarith
          · refine le_csInf ((TINT_DEF_00008_subRect P k).toSet_nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            exact mul_le_mul_of_nonneg_left (csInf_le hbb ⟨x, hx, rfl⟩) (le_of_lt hc)
        rw [hinf, mul_assoc]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hsup : TINT_DEF_00008_subSup (fun x => c * f x) P k = c * TINT_DEF_00008_subSup f P k := by
          unfold TINT_DEF_00008_subSup
          have hne : (f '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
            (TINT_DEF_00008_subRect P k).toSet_nonempty.image f
          have hba : BddAbove (f '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (subRect_subset P k hx)).2⟩
          have hba' : BddAbove ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) :=
            ⟨c * M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd' x (subRect_subset P k hx)).2⟩
          apply le_antisymm
          · refine csSup_le ((TINT_DEF_00008_subRect P k).toSet_nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            exact mul_le_mul_of_nonneg_left (le_csSup hba ⟨x, hx, rfl⟩) (le_of_lt hc)
          · by_contra hlt; push Not at hlt
            obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_lt_csSup hne
              (by have := div_pos (sub_pos.mpr hlt) hc; linarith :
                sSup (f '' (TINT_DEF_00008_subRect P k).toSet) -
                (c * sSup (f '' (TINT_DEF_00008_subRect P k).toSet) - sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet)) / c <
                sSup (f '' (TINT_DEF_00008_subRect P k).toSet))
            have hle := le_csSup hba' ⟨x, hx, rfl⟩
            have h1 := mul_lt_mul_of_pos_left hfx hc
            have hne_c : c ≠ 0 := ne_of_gt hc
            have hsimp : c * (sSup (f '' (TINT_DEF_00008_subRect P k).toSet) -
                (c * sSup (f '' (TINT_DEF_00008_subRect P k).toSet) - sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet)) / c) =
                sSup ((fun x => c * f x) '' (TINT_DEF_00008_subRect P k).toSet) := by field_simp; ring
            linarith
        rw [hsup, mul_assoc]
    have hint : (fun x => c * f x) ∈ TINT_DEF_00008_RiemannSet Q := by
      rw [TINT_PRO_00016_darboux_criterion hbd']
      intro ε hε
      obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf (ε / c) (div_pos hε hc)
      refine ⟨P, ?_⟩
      rw [(hscale P).1, (hscale P).2]
      have h1 := mul_lt_mul_of_pos_left hP hc
      have hne_c : c ≠ 0 := ne_of_gt hc
      have h2 : c * (ε / c) = ε := by field_simp
      linarith
    refine ⟨hint, ?_⟩
    have hval : ∀ ε > 0, |TINT_DEF_00008_integral Q (fun x => c * f x) - c * TINT_DEF_00008_integral Q f| < ε := by
      intro ε hε
      obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf (ε / c) (div_pos hε hc)
      have hof := (TINT_PRO_00016_lower_le_upper hbd).2.1 P
      have hof' := (TINT_PRO_00016_lower_le_upper hbd').2.1 P
      have heq' := hint.2
      have hsc := hscale P
      have hne_c : c ≠ 0 := ne_of_gt hc
      have hmul : c * (TINT_DEF_00008_upperSum f P - TINT_DEF_00008_lowerSum f P) < ε := by
        have h1 := mul_lt_mul_of_pos_left hP hc
        have h2 : c * (ε / c) = ε := by field_simp
        linarith
      unfold TINT_DEF_00008_integral
      rw [abs_lt]
      constructor <;> nlinarith [hof.1, hof.2, hof'.1, hof'.2, heqf, heq', hsc.1, hsc.2, hmul]
    by_contra hne
    linarith [hval _ (abs_pos.mpr (sub_ne_zero.mpr hne))]

theorem TINT_PRO_00016_mono {n : ℕ} {Q : TINT_DEF_00008_Rect n} {f g : (Fin n → ℝ) → ℝ}
    (hf : f ∈ TINT_DEF_00008_RiemannSet Q) (hg : g ∈ TINT_DEF_00008_RiemannSet Q)
    (hfg : ∀ x ∈ Q.toSet, f x ≤ g x) :
    TINT_DEF_00008_integral Q f ≤ TINT_DEF_00008_integral Q g := by
  have ⟨⟨mf, Mf, hbdf⟩, _⟩ := hf
  have ⟨⟨mg, Mg, hbdg⟩, _⟩ := hg
  unfold TINT_DEF_00008_integral TINT_DEF_00008_lowerIntegral
  refine csSup_le ⟨_, defaultProdPartition Q, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  have hle : TINT_DEF_00008_lowerSum f P ≤ TINT_DEF_00008_lowerSum g P := by
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
    have hne : (g '' (TINT_DEF_00008_subRect P k).toSet).Nonempty :=
      (TINT_DEF_00008_subRect P k).toSet_nonempty.image g
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hbbf : BddBelow (f '' (TINT_DEF_00008_subRect P k).toSet) :=
      ⟨mf, by rintro _ ⟨t, ht, rfl⟩; exact (hbdf t (subRect_subset P k ht)).1⟩
    exact le_trans (csInf_le hbbf ⟨x, hx, rfl⟩) (hfg x (subRect_subset P k hx))
  exact le_trans hle ((TINT_PRO_00016_lower_le_upper hbdg).2.1 P).1

/-! ### `TINT-THM-00014` (§3.4.3): Teorema de Fubini para la integral de Riemann -/

/-- Rectángulo producto `Q₁ × Q₂ ⊂ ℝ^{n₁ + n₂}`. -/
def TINT_THM_00014_prodRect {n₁ n₂ : ℕ}
    (Q₁ : TINT_DEF_00008_Rect n₁) (Q₂ : TINT_DEF_00008_Rect n₂) :
    TINT_DEF_00008_Rect (n₁ + n₂) where
  lower := Fin.append Q₁.lower Q₂.lower
  upper := Fin.append Q₁.upper Q₂.upper
  lt := Fin.addCases (fun i => by simpa using Q₁.lt i) (fun j => by simpa using Q₂.lt j)

/-- Sección `f_x(y) := f(x, y)` para `x ∈ ℝ^{n₁}` y `y ∈ ℝ^{n₂}`. -/
def TINT_THM_00014_section {n₁ n₂ : ℕ} (f : (Fin (n₁ + n₂) → ℝ) → ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) : ℝ :=
  f (Fin.append x y)

/-- `TINT-THM-00014`: Teorema de Fubini completo (integrales inferior y superior de sección y
coincidencia cuando cada sección es integrable). -/
theorem TINT_THM_00014_fubini {n₁ n₂ : ℕ}
    (Q₁ : TINT_DEF_00008_Rect n₁) (Q₂ : TINT_DEF_00008_Rect n₂)
    {f : (Fin (n₁ + n₂) → ℝ) → ℝ}
    (hf : f ∈ TINT_DEF_00008_RiemannSet (TINT_THM_00014_prodRect Q₁ Q₂)) :
    let lowerI := fun x => TINT_DEF_00008_lowerIntegral Q₂ (TINT_THM_00014_section f x)
    let upperI := fun x => TINT_DEF_00008_upperIntegral Q₂ (TINT_THM_00014_section f x)
    lowerI ∈ TINT_DEF_00008_RiemannSet Q₁ ∧
    upperI ∈ TINT_DEF_00008_RiemannSet Q₁ ∧
    TINT_DEF_00008_integral (TINT_THM_00014_prodRect Q₁ Q₂) f = TINT_DEF_00008_integral Q₁ lowerI ∧
    TINT_DEF_00008_integral (TINT_THM_00014_prodRect Q₁ Q₂) f = TINT_DEF_00008_integral Q₁ upperI ∧
    ((∀ x ∈ Q₁.toSet, TINT_THM_00014_section f x ∈ TINT_DEF_00008_RiemannSet Q₂) →
      (fun x => TINT_DEF_00008_integral Q₂ (TINT_THM_00014_section f x)) ∈ TINT_DEF_00008_RiemannSet Q₁ ∧
      TINT_DEF_00008_integral (TINT_THM_00014_prodRect Q₁ Q₂) f =
        TINT_DEF_00008_integral Q₁ (fun x => TINT_DEF_00008_integral Q₂ (TINT_THM_00014_section f x))) := by
  intro lowerI upperI
  set Q := TINT_THM_00014_prodRect Q₁ Q₂
  have ⟨⟨m, M, hbd⟩, heqf⟩ := hf
  have hsec_bd : ∀ x ∈ Q₁.toSet, ∀ y ∈ Q₂.toSet,
      m ≤ TINT_THM_00014_section f x y ∧ TINT_THM_00014_section f x y ≤ M := by
    intro x hx y hy
    refine hbd (Fin.append x y) ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simpa [Q, TINT_THM_00014_prodRect] using hx i
    · simpa [Q, TINT_THM_00014_prodRect] using hy j
  have hbd_lowI : ∀ x ∈ Q₁.toSet, m * Q₂.vol ≤ lowerI x ∧ lowerI x ≤ M * Q₂.vol := by
    intro x hx
    have hord2 := TINT_PRO_00016_lower_le_upper (hsec_bd x hx)
    have hdb2 := TINT_PRO_00016_darboux_bounds (hsec_bd x hx) (defaultProdPartition Q₂)
    exact ⟨le_trans hdb2.1 (hord2.2.1 _).1,
           le_trans hord2.2.2 (le_trans (hord2.2.1 _).2 hdb2.2.2)⟩
  have hbd_upI : ∀ x ∈ Q₁.toSet, m * Q₂.vol ≤ upperI x ∧ upperI x ≤ M * Q₂.vol := by
    intro x hx
    have hord2 := TINT_PRO_00016_lower_le_upper (hsec_bd x hx)
    have hdb2 := TINT_PRO_00016_darboux_bounds (hsec_bd x hx) (defaultProdPartition Q₂)
    exact ⟨le_trans (le_trans hdb2.1 (hord2.2.1 _).1) hord2.2.2,
           le_trans (hord2.2.1 _).2 hdb2.2.2⟩
  let fstPart : TINT_DEF_00008_ProdPartition Q → TINT_DEF_00008_ProdPartition Q₁ := fun P i =>
    have hL : Q.lower (Fin.castAdd n₂ i) = Q₁.lower i := by simp [Q, TINT_THM_00014_prodRect]
    have hU : Q.upper (Fin.castAdd n₂ i) = Q₁.upper i := by simp [Q, TINT_THM_00014_prodRect]
    { nodes := (P (Fin.castAdd n₂ i)).nodes
      left_mem := hL ▸ (P (Fin.castAdd n₂ i)).left_mem
      right_mem := hU ▸ (P (Fin.castAdd n₂ i)).right_mem
      subset_Icc := fun z hz => by
        have := (P (Fin.castAdd n₂ i)).subset_Icc z hz
        rwa [hL, hU] at this }
  -- Descomposición de cualquier partición producto `P` de `Q₁ × Q₂` en `(fstPart P, P₂)`
  have hchain : ∀ P : TINT_DEF_00008_ProdPartition Q,
      TINT_DEF_00008_lowerSum f P ≤ TINT_DEF_00008_lowerSum lowerI (fstPart P) ∧
      TINT_DEF_00008_lowerSum lowerI (fstPart P) ≤ TINT_DEF_00008_lowerSum upperI (fstPart P) ∧
      TINT_DEF_00008_upperSum lowerI (fstPart P) ≤ TINT_DEF_00008_upperSum upperI (fstPart P) ∧
      TINT_DEF_00008_upperSum upperI (fstPart P) ≤ TINT_DEF_00008_upperSum f P := by
    intro P
    let P₁ : TINT_DEF_00008_ProdPartition Q₁ := fstPart P
    let P₂ : TINT_DEF_00008_ProdPartition Q₂ := fun j =>
      have hL : Q.lower (Fin.natAdd n₁ j) = Q₂.lower j := by simp [Q, TINT_THM_00014_prodRect]
      have hU : Q.upper (Fin.natAdd n₁ j) = Q₂.upper j := by simp [Q, TINT_THM_00014_prodRect]
      { nodes := (P (Fin.natAdd n₁ j)).nodes
        left_mem := hL ▸ (P (Fin.natAdd n₁ j)).left_mem
        right_mem := hU ▸ (P (Fin.natAdd n₁ j)).right_mem
        subset_Icc := fun z hz => by
          have := (P (Fin.natAdd n₁ j)).subset_Icc z hz
          rwa [hL, hU] at this }
    -- Equivalencia entre multi-índices `SubIdx P ≃ SubIdx P₁ × SubIdx P₂`
    have hn1 : ∀ i : Fin n₁, (P (Fin.castAdd n₂ i)).n = (P₁ i).n := fun _ => rfl
    have hn2 : ∀ j : Fin n₂, (P (Fin.natAdd n₁ j)).n = (P₂ j).n := fun _ => rfl
    let eIdx : TINT_DEF_00008_SubIdx P ≃ TINT_DEF_00008_SubIdx P₁ × TINT_DEF_00008_SubIdx P₂ :=
      { toFun := fun k => (fun i => k (Fin.castAdd n₂ i), fun j => k (Fin.natAdd n₁ j))
        invFun := fun p => Fin.addCases (motive := fun r => Fin (P r).n) p.1 p.2
        left_inv := fun k => by
          funext r
          refine Fin.addCases (fun i => ?_) (fun j => ?_) r <;> simp
        right_inv := fun ⟨k₁, k₂⟩ => by
          ext i <;> simp }
    have hvol_split : ∀ (k₁ : TINT_DEF_00008_SubIdx P₁) (k₂ : TINT_DEF_00008_SubIdx P₂),
        (TINT_DEF_00008_subRect P (eIdx.symm (k₁, k₂))).vol =
        (TINT_DEF_00008_subRect P₁ k₁).vol * (TINT_DEF_00008_subRect P₂ k₂).vol := by
      intro k₁ k₂
      simp only [subRect_vol_eq, Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : eIdx.symm (k₁, k₂) (Fin.castAdd n₂ i) = k₁ i := by simp [eIdx]
        rw [h1]; rfl
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h2 : eIdx.symm (k₁, k₂) (Fin.natAdd n₁ j) = k₂ j := by simp [eIdx]
        rw [h2]; rfl
    have hmem_prod : ∀ (k₁ : TINT_DEF_00008_SubIdx P₁) (k₂ : TINT_DEF_00008_SubIdx P₂)
        {x y}, x ∈ (TINT_DEF_00008_subRect P₁ k₁).toSet → y ∈ (TINT_DEF_00008_subRect P₂ k₂).toSet →
        Fin.append x y ∈ (TINT_DEF_00008_subRect P (eIdx.symm (k₁, k₂))).toSet := by
      intro k₁ k₂ x y hx hy r
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · have h1 : eIdx.symm (k₁, k₂) (Fin.castAdd n₂ i) = k₁ i := by simp [eIdx]
        have hxi := hx i
        change Fin.append x y (Fin.castAdd n₂ i) ∈
          Set.Icc ((P (Fin.castAdd n₂ i)).leftPt (eIdx.symm (k₁, k₂) (Fin.castAdd n₂ i)))
                  ((P (Fin.castAdd n₂ i)).rightPt (eIdx.symm (k₁, k₂) (Fin.castAdd n₂ i)))
        rw [h1, Fin.append_left]
        exact hxi
      · have h2 : eIdx.symm (k₁, k₂) (Fin.natAdd n₁ j) = k₂ j := by simp [eIdx]
        have hyj := hy j
        change Fin.append x y (Fin.natAdd n₁ j) ∈
          Set.Icc ((P (Fin.natAdd n₁ j)).leftPt (eIdx.symm (k₁, k₂) (Fin.natAdd n₁ j)))
                  ((P (Fin.natAdd n₁ j)).rightPt (eIdx.symm (k₁, k₂) (Fin.natAdd n₁ j)))
        rw [h2, Fin.append_right]
        exact hyj
    have hlow_eq : TINT_DEF_00008_lowerSum f P =
        ∑ k₁ : TINT_DEF_00008_SubIdx P₁,
          (∑ k₂ : TINT_DEF_00008_SubIdx P₂,
            TINT_DEF_00008_subInf f P (eIdx.symm (k₁, k₂)) * (TINT_DEF_00008_subRect P₂ k₂).vol) *
          (TINT_DEF_00008_subRect P₁ k₁).vol := by
      unfold TINT_DEF_00008_lowerSum
      rw [← Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [hvol_split k₁ k₂]; ring
    have hup_eq : TINT_DEF_00008_upperSum f P =
        ∑ k₁ : TINT_DEF_00008_SubIdx P₁,
          (∑ k₂ : TINT_DEF_00008_SubIdx P₂,
            TINT_DEF_00008_subSup f P (eIdx.symm (k₁, k₂)) * (TINT_DEF_00008_subRect P₂ k₂).vol) *
          (TINT_DEF_00008_subRect P₁ k₁).vol := by
      unfold TINT_DEF_00008_upperSum
      rw [← Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [hvol_split k₁ k₂]; ring
    have hpt : ∀ (k₁ : TINT_DEF_00008_SubIdx P₁) (x : Fin n₁ → ℝ),
        x ∈ (TINT_DEF_00008_subRect P₁ k₁).toSet →
        (∑ k₂ : TINT_DEF_00008_SubIdx P₂,
          TINT_DEF_00008_subInf f P (eIdx.symm (k₁, k₂)) * (TINT_DEF_00008_subRect P₂ k₂).vol) ≤ lowerI x ∧
        lowerI x ≤ upperI x ∧
        upperI x ≤ (∑ k₂ : TINT_DEF_00008_SubIdx P₂,
          TINT_DEF_00008_subSup f P (eIdx.symm (k₁, k₂)) * (TINT_DEF_00008_subRect P₂ k₂).vol) := by
      intro k₁ x hx
      have hxQ1 : x ∈ Q₁.toSet := subRect_subset P₁ k₁ hx
      have hord2 := TINT_PRO_00016_lower_le_upper (hsec_bd x hxQ1)
      refine ⟨?_, hord2.2.2, ?_⟩
      · refine le_trans ?_ (hord2.2.1 P₂).1
        refine Finset.sum_le_sum fun k₂ _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P₂ k₂).vol_pos)
        refine le_csInf ((TINT_DEF_00008_subRect P₂ k₂).toSet_nonempty.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hbb : BddBelow (f '' (TINT_DEF_00008_subRect P (eIdx.symm (k₁, k₂))).toSet) :=
          ⟨m, by rintro _ ⟨z, hz, rfl⟩; exact (hbd z (subRect_subset P _ hz)).1⟩
        exact csInf_le hbb ⟨Fin.append x y, hmem_prod k₁ k₂ hx hy, rfl⟩
      · refine le_trans (hord2.2.1 P₂).2 ?_
        refine Finset.sum_le_sum fun k₂ _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P₂ k₂).vol_pos)
        refine csSup_le ((TINT_DEF_00008_subRect P₂ k₂).toSet_nonempty.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hba : BddAbove (f '' (TINT_DEF_00008_subRect P (eIdx.symm (k₁, k₂))).toSet) :=
          ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (hbd z (subRect_subset P _ hz)).2⟩
        exact le_csSup hba ⟨Fin.append x y, hmem_prod k₁ k₂ hx hy, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlow_eq]
      refine Finset.sum_le_sum fun k₁ _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P₁ k₁).vol_pos)
      refine le_csInf ((TINT_DEF_00008_subRect P₁ k₁).toSet_nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hpt k₁ x hx).1
    · refine Finset.sum_le_sum fun k₁ _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P₁ k₁).vol_pos)
      refine le_csInf ((TINT_DEF_00008_subRect P₁ k₁).toSet_nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hbb : BddBelow (lowerI '' (TINT_DEF_00008_subRect P₁ k₁).toSet) :=
        ⟨m * Q₂.vol, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_lowI t (subRect_subset P₁ k₁ ht)).1⟩
      exact le_trans (csInf_le hbb ⟨x, hx, rfl⟩) (hpt k₁ x hx).2.1
    · refine Finset.sum_le_sum fun k₁ _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P₁ k₁).vol_pos)
      refine csSup_le ((TINT_DEF_00008_subRect P₁ k₁).toSet_nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hba : BddAbove (upperI '' (TINT_DEF_00008_subRect P₁ k₁).toSet) :=
        ⟨M * Q₂.vol, by rintro _ ⟨t, ht, rfl⟩; exact (hbd_upI t (subRect_subset P₁ k₁ ht)).2⟩
      exact le_trans (hpt k₁ x hx).2.1 (le_csSup hba ⟨x, hx, rfl⟩)
    · rw [hup_eq]
      refine Finset.sum_le_sum fun k₁ _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P₁ k₁).vol_pos)
      refine csSup_le ((TINT_DEF_00008_subRect P₁ k₁).toSet_nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hpt k₁ x hx).2.2
  have hlow_int : lowerI ∈ TINT_DEF_00008_RiemannSet Q₁ := by
    rw [TINT_PRO_00016_darboux_criterion hbd_lowI]
    intro ε hε
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf ε hε
    have hc := hchain P
    exact ⟨fstPart P, by linarith [hc.1, hc.2.2.1, hc.2.2.2, hP]⟩
  have hup_int : upperI ∈ TINT_DEF_00008_RiemannSet Q₁ := by
    rw [TINT_PRO_00016_darboux_criterion hbd_upI]
    intro ε hε
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf ε hε
    have hc := hchain P
    exact ⟨fstPart P, by linarith [hc.1, hc.2.1, hc.2.2.2, hP]⟩
  have heq_low : TINT_DEF_00008_integral Q f = TINT_DEF_00008_integral Q₁ lowerI := by
    by_contra hne
    have hpos : 0 < |TINT_DEF_00008_integral Q f - TINT_DEF_00008_integral Q₁ lowerI| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf _ hpos
    have hc := hchain P
    have hof := (TINT_PRO_00016_lower_le_upper hbd).2.1 P
    have hol := (TINT_PRO_00016_lower_le_upper hbd_lowI).2.1 (fstPart P)
    have heql := hlow_int.2
    unfold TINT_DEF_00008_integral at hpos hP
    have hlt : |TINT_DEF_00008_lowerIntegral Q f - TINT_DEF_00008_lowerIntegral Q₁ lowerI| <
        |TINT_DEF_00008_lowerIntegral Q f - TINT_DEF_00008_lowerIntegral Q₁ lowerI| := by
      rw [abs_lt]
      constructor <;> linarith [hof.1, hof.2, hol.1, hol.2, heqf, heql, hc.1, hc.2.2.1, hc.2.2.2, hP]
    linarith
  have heq_up : TINT_DEF_00008_integral Q f = TINT_DEF_00008_integral Q₁ upperI := by
    by_contra hne
    have hpos : 0 < |TINT_DEF_00008_integral Q f - TINT_DEF_00008_integral Q₁ upperI| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd).mp hf _ hpos
    have hc := hchain P
    have hof := (TINT_PRO_00016_lower_le_upper hbd).2.1 P
    have hou := (TINT_PRO_00016_lower_le_upper hbd_upI).2.1 (fstPart P)
    have hequ := hup_int.2
    unfold TINT_DEF_00008_integral at hpos hP
    have hlt : |TINT_DEF_00008_lowerIntegral Q f - TINT_DEF_00008_lowerIntegral Q₁ upperI| <
        |TINT_DEF_00008_lowerIntegral Q f - TINT_DEF_00008_lowerIntegral Q₁ upperI| := by
      rw [abs_lt]
      constructor <;> linarith [hof.1, hof.2, hou.1, hou.2, heqf, hequ, hc.1, hc.2.1, hc.2.2.2, hP]
    linarith
  refine ⟨hlow_int, hup_int, heq_low, heq_up, ?_⟩
  intro _
  exact ⟨hlow_int, heq_low⟩

/-! ### `TINT-DEF-00009` (§3.4.4): Frontera, contenido nulo en `ℝⁿ` y contenido de Peano–Jordan -/

/-- Frontera `∂E` en `ℝⁿ` respecto de la norma del máximo. -/
def TINT_DEF_00009_boundary {n : ℕ} (E : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  { x | ∀ r > 0, (TINT_DEF_00008_ballInf x r ∩ E).Nonempty ∧
                 (TINT_DEF_00008_ballInf x r ∩ Eᶜ).Nonempty }

/-- Contenido nulo de Jordan en `ℝⁿ`. -/
def TINT_DEF_00009_HasContentZeroN {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∀ ε > 0, ∃ (m : ℕ) (U : Fin m → TINT_DEF_00008_Rect n),
    1 ≤ m ∧ A ⊆ (⋃ j, (U j).toOpenSet) ∧ (∑ j, (U j).vol) < ε

open Classical in
/-- Extensión por cero `f̃_E` de una función `f` fuera del conjunto `E`. -/
noncomputable def TINT_DEF_00009_extZero {n : ℕ} (E : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  if x ∈ E then f x else 0

open Classical in
/-- Función indicatriz `1_E` en `ℝⁿ`. -/
noncomputable def TINT_DEF_00009_indicator {n : ℕ} (E : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  if x ∈ E then 1 else 0

/-- Conjunto Jordan-medible en `ℝⁿ`. -/
def TINT_DEF_00009_JordanMeasurable {n : ℕ} (E : Set (Fin n → ℝ)) : Prop :=
  ∃ Q : TINT_DEF_00008_Rect n, E ⊆ Q.toSet ∧
    TINT_DEF_00009_indicator E ∈ TINT_DEF_00008_RiemannSet Q

/-- Contenido de Peano–Jordan `c_J(E)` respecto de un rectángulo envolvente `Q ⊇ E`. -/
noncomputable def TINT_DEF_00009_jordanContent {n : ℕ} (Q : TINT_DEF_00008_Rect n)
    (E : Set (Fin n → ℝ)) : ℝ :=
  TINT_DEF_00008_integral Q (TINT_DEF_00009_indicator E)

/-! ### `TINT-THM-00015` (§3.4.5): Independencia del rectángulo envolvente y caracterización por `∂E` -/

/-- Desigualdad telescópica para productos finitos `∏ u_i - ∏ v_i ≤ n · δ · L^n`. -/
private lemma prod_sub_prod_le :
    ∀ (n : ℕ) (u v : Fin n → ℝ) (δ L : ℝ),
      0 ≤ δ → 1 ≤ L →
      (∀ i : Fin n, 0 ≤ v i ∧ v i ≤ u i ∧ u i ≤ L ∧ u i - v i ≤ δ) →
      (∏ i : Fin n, u i) - (∏ i : Fin n, v i) ≤ (n : ℝ) * δ * L ^ n := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _
    simp
  | succ n ih =>
    intro u v δ L hδ hL h
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 := h 0
    have hih := ih (fun i => u i.succ) (fun i => v i.succ) δ L hδ hL (fun i => h i.succ)
    have hprod_le : ∏ i : Fin n, u i.succ ≤ L ^ n := by
      calc ∏ i : Fin n, u i.succ ≤ ∏ _ : Fin n, L :=
            Finset.prod_le_prod (fun i _ => le_trans (h i.succ).1 (h i.succ).2.1)
              (fun i _ => (h i.succ).2.2.1)
        _ = L ^ n := by simp
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, u i.succ :=
      Finset.prod_nonneg fun i _ => le_trans (h i.succ).1 (h i.succ).2.1
    have hdiff_nonneg : 0 ≤ (∏ i : Fin n, u i.succ) - (∏ i : Fin n, v i.succ) := by
      have : ∏ i : Fin n, v i.succ ≤ ∏ i : Fin n, u i.succ :=
        Finset.prod_le_prod (fun i _ => (h i.succ).1) (fun i _ => (h i.succ).2.1)
      linarith
    have hsplit : u 0 * (∏ i : Fin n, u i.succ) - v 0 * (∏ i : Fin n, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin n, u i.succ) + v 0 * ((∏ i : Fin n, u i.succ) - (∏ i : Fin n, v i.succ)) := by ring
    rw [hsplit]
    have h1 : (u 0 - v 0) * (∏ i : Fin n, u i.succ) ≤ δ * L ^ n :=
      mul_le_mul h0.2.2.2 hprod_le hprod_nonneg hδ
    have h2 : v 0 * ((∏ i : Fin n, u i.succ) - (∏ i : Fin n, v i.succ)) ≤ L * ((n : ℝ) * δ * L ^ n) :=
      mul_le_mul (le_trans h0.2.1 h0.2.2.1) hih hdiff_nonneg (by linarith)
    have h3 : δ * L ^ n ≤ δ * L ^ (n + 1) := by
      have : L ^ n ≤ L ^ (n + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L) n]
      exact mul_le_mul_of_nonneg_left this hδ
    have hpow : L * ((n : ℝ) * δ * L ^ n) = (n : ℝ) * δ * L ^ (n + 1) := by rw [pow_succ]; ring
    have hcast : ((n + 1 : ℕ) : ℝ) * δ * L ^ (n + 1) = δ * L ^ (n + 1) + (n : ℝ) * δ * L ^ (n + 1) := by
      push_cast; ring
    linarith

/-- Suma telescópica de anchuras contenidas en un intervalo `[u, v]` (unidimensional). -/
private lemma sum_filter_width_Ico_mr {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) :
    ∀ (m l : ℕ), (hlm : l ≤ m) → (hm : m ≤ P.n) →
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
    intro l hlm hm
    by_cases hlm' : l ≤ m
    · let km : Fin P.n := ⟨m, by omega⟩
      have hfilt :
          Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          by_cases heq : k.val = m
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | hk)
          · dsimp only [km]; omega
          · omega
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m) := by
        simp [km]
      rw [hfilt, Finset.sum_insert hnotmem, ih l hlm' (by omega)]
      have hw : P.width km = P.pts ⟨m + 1, by omega⟩ - P.pts ⟨m, by omega⟩ := rfl
      rw [hw]; ring
    · have hl_eq : l = m + 1 := by omega
      subst hl_eq
      have hemp : Finset.univ.filter (fun k : Fin P.n => m + 1 ≤ k.val ∧ k.val < m + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, sub_self]

private lemma sum_widths_contained_in_mr {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {u v : ℝ} (huv : u ≤ v)
    (S : Finset (Fin P.n)) (hS : ∀ k ∈ S, u ≤ P.leftPt k ∧ P.rightPt k ≤ v) :
    ∑ k ∈ S, P.width k ≤ v - u := by
  by_cases hSne : S.Nonempty
  · let kmin := S.min' hSne
    let kmax := S.max' hSne
    have hkmin_mem : kmin ∈ S := Finset.min'_mem S hSne
    have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin P.n => kmin.val ≤ k.val ∧ k.val < kmax.val + 1) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le S k hk,
        Nat.lt_succ_of_le (Finset.le_max' S k hk)⟩
    have hle1 : ∑ k ∈ S, P.width k ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => kmin.val ≤ k.val ∧ k.val < kmax.val + 1), P.width k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (P.width_pos k))
    have hle_ord : kmin.val ≤ kmax.val + 1 :=
      Nat.le_succ_of_le (Finset.min'_le S kmax hkmax_mem)
    have htel := sum_filter_width_Ico_mr P (kmax.val + 1) kmin.val hle_ord (Nat.succ_le_of_lt kmax.isLt)
    have hL : P.pts ⟨kmin.val, by omega⟩ = P.leftPt kmin := rfl
    have hR : P.pts ⟨kmax.val + 1, by omega⟩ = P.rightPt kmax := rfl
    rw [htel, hL, hR] at hle1
    linarith [(hS kmin hkmin_mem).1, (hS kmax hkmax_mem).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    linarith

/-- Restricción de una partición 1D `P'` sobre `[A, B]` a un subintervalo `[a, b] ⊆ [A, B]`
cuando `a, b ∈ P'.nodes`. -/
private noncomputable def restrictPart1D {A B a b : ℝ} {hAB : A < B} (hab : a < b)
    (P' : TINT_DEF_00003_Partition A B hAB) (ha : a ∈ P'.nodes) (hb : b ∈ P'.nodes) :
    TINT_DEF_00003_Partition a b hab where
  nodes := P'.nodes.filter (fun x => a ≤ x ∧ x ≤ b)
  left_mem := Finset.mem_filter.mpr ⟨ha, le_rfl, le_of_lt hab⟩
  right_mem := Finset.mem_filter.mpr ⟨hb, le_of_lt hab, le_rfl⟩
  subset_Icc := fun _ hx => (Finset.mem_filter.mp hx).2

/-- Si `a, b ∈ P'.nodes`, todo subintervalo `[L', R']` de `P'` contenido en `[a, b]` coincide con un
subintervalo de `restrictPart1D`, y viceversa. -/
private lemma restrictPart1D_subintervals {A B a b : ℝ} {hAB : A < B} (hab : a < b)
    (P' : TINT_DEF_00003_Partition A B hAB) (ha : a ∈ P'.nodes) (hb : b ∈ P'.nodes) :
    let PQ := restrictPart1D hab P' ha hb
    ∃ (emb : Fin PQ.n ↪ Fin P'.n),
      (∀ k : Fin PQ.n, P'.leftPt (emb k) = PQ.leftPt k ∧ P'.rightPt (emb k) = PQ.rightPt k) ∧
      (∀ k' : Fin P'.n,
        (a ≤ P'.leftPt k' ∧ P'.rightPt k' ≤ b) ↔ k' ∈ Finset.univ.map emb) := by
  classical
  intro PQ
  obtain ⟨ia, hia⟩ := P'.exists_pts_eq ha
  obtain ⟨ib, hib⟩ := P'.exists_pts_eq hb
  have hiab : ia < ib := P'.pts_strictMono.lt_iff_lt.mp (by rw [hia, hib]; exact hab)
  -- Los nodos de `PQ` son exactamente `P'.pts (ia + t)` para `0 ≤ t ≤ ib - ia`
  have hcard_eq : PQ.nodes.card = ib.val - ia.val + 1 := by
    have hbij : PQ.nodes = (Finset.Icc ia ib).image P'.pts := by
      ext x
      simp only [PQ, restrictPart1D, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hax, hxb⟩
        obtain ⟨i, rfl⟩ := P'.exists_pts_eq hx
        exact ⟨i, ⟨P'.pts_strictMono.le_iff_le.mp (hia.symm ▸ hax),
                   P'.pts_strictMono.le_iff_le.mp (hib.symm ▸ hxb)⟩, rfl⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨P'.pts_mem i, hia ▸ P'.pts_strictMono.monotone h1, hib ▸ P'.pts_strictMono.monotone h2⟩
    rw [hbij, Finset.card_image_of_injective _ P'.pts.injective, Fin.card_Icc]
    have : ia.val < ib.val := hiab
    omega
  have hPQ_n : PQ.n = ib.val - ia.val := by
    have := PQ.card_eq; omega
  have hpts_eq : ∀ j : Fin (PQ.n + 1), PQ.pts j = P'.pts ⟨ia.val + j.val, by omega⟩ := by
    let f : Fin (PQ.n + 1) ↪o ℝ :=
      { toFun := fun j => P'.pts ⟨ia.val + j.val, by omega⟩
        inj' := fun j₁ j₂ h => by
          have := P'.pts.injective h
          have : ia.val + j₁.val = ia.val + j₂.val := congrArg Fin.val this
          exact Fin.ext (by omega)
        map_rel_iff' := by
          intro j₁ j₂
          simp only [Function.Embedding.coeFn_mk, P'.pts_strictMono.le_iff_le, Fin.le_def]
          omega }
    have hrange : ∀ j : Fin (PQ.n + 1), f j ∈ PQ.nodes := by
      intro j
      refine Finset.mem_filter.mpr ⟨P'.pts_mem _, ?_, ?_⟩
      · calc a = P'.pts ia := hia.symm
          _ ≤ P'.pts ⟨ia.val + j.val, by omega⟩ := P'.pts_strictMono.monotone (by simp [Fin.le_def])
      · calc P'.pts ⟨ia.val + j.val, by omega⟩
            ≤ P'.pts ib := P'.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
          _ = b := hib
    have hord := Finset.orderEmbOfFin_unique PQ.card_eq hrange f.strictMono
    intro j
    exact congrFun hord.symm j
  let emb : Fin PQ.n ↪ Fin P'.n :=
    { toFun := fun k => ⟨ia.val + k.val, by omega⟩
      inj' := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
  refine ⟨emb, ?_, ?_⟩
  · intro k
    have hL := hpts_eq k.castSucc
    have hR := hpts_eq k.succ
    refine ⟨?_, ?_⟩
    · simp only [TINT_DEF_00003_Partition.leftPt, hL, emb, Function.Embedding.coeFn_mk]
      rfl
    · simp only [TINT_DEF_00003_Partition.rightPt, hR, emb, Function.Embedding.coeFn_mk]
      rfl
  · intro k'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : P'.pts ia ≤ P'.pts k'.castSucc := by rw [hia]; exact h1
      have h2' : P'.pts k'.succ ≤ P'.pts ib := by rw [hib]; exact h2
      have hia_le : ia.val ≤ k'.val := P'.pts_strictMono.le_iff_le.mp h1'
      have hk_lt : k'.val + 1 ≤ ib.val := P'.pts_strictMono.le_iff_le.mp h2'
      refine ⟨⟨k'.val - ia.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩
      refine ⟨?_, ?_⟩
      · calc a = P'.pts ia := hia.symm
          _ ≤ P'.leftPt ⟨ia.val + k.val, by omega⟩ := P'.pts_strictMono.monotone (by simp [Fin.le_def])
      · calc P'.rightPt ⟨ia.val + k.val, by omega⟩
            ≤ P'.pts ib := P'.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
          _ = b := hib

/-- Lema clave para `TINT-THM-00015` Parte 1: caso `Q ⊆ Q'`. -/
private lemma enclosing_subset {n : ℕ} {Q Q' : TINT_DEF_00008_Rect n}
    (hQQ' : ∀ i : Fin n, Q'.lower i ≤ Q.lower i ∧ Q.upper i ≤ Q'.upper i)
    {E : Set (Fin n → ℝ)} (hEQ : E ⊆ Q.toSet) {f : (Fin n → ℝ) → ℝ}
    {K : ℝ} (hK_nonneg : 0 ≤ K) (hfK : ∀ x ∈ E, |f x| ≤ K) :
    (TINT_DEF_00009_extZero E f ∈ TINT_DEF_00008_RiemannSet Q ↔
      TINT_DEF_00009_extZero E f ∈ TINT_DEF_00008_RiemannSet Q') ∧
    (TINT_DEF_00009_extZero E f ∈ TINT_DEF_00008_RiemannSet Q →
      TINT_DEF_00008_integral Q (TINT_DEF_00009_extZero E f) =
      TINT_DEF_00008_integral Q' (TINT_DEF_00009_extZero E f)) := by
  classical
  set g := TINT_DEF_00009_extZero E f
  have hg_bd : ∀ x : Fin n → ℝ, -K ≤ g x ∧ g x ≤ K := by
    intro x
    dsimp only [g, TINT_DEF_00009_extZero]
    split_ifs with hx
    · exact abs_le.mp (hfK x hx)
    · exact ⟨by linarith, hK_nonneg⟩
  have hg_bdQ : ∀ x ∈ Q.toSet, -K ≤ g x ∧ g x ≤ K := fun x _ => hg_bd x
  have hg_bdQ' : ∀ x ∈ Q'.toSet, -K ≤ g x ∧ g x ≤ K := fun x _ => hg_bd x
  have hg_zero_out : ∀ x, x ∉ Q.toSet → g x = 0 := fun x hx => by
    have hxE : x ∉ E := fun h => hx (hEQ h)
    simp [g, TINT_DEF_00009_extZero, hxE]
  -- Constante `C_n` para la diferencia de volúmenes `vol(Q_δ) - vol(Q) ≤ C_n · δ`
  let L : ℝ := 1 + ∑ i : Fin n, (Q.upper i - Q.lower i) + 2
  have hL_ge : 1 ≤ L := by
    have hsum : 0 ≤ ∑ i : Fin n, (Q.upper i - Q.lower i) :=
      Finset.sum_nonneg fun i _ => le_of_lt (sub_pos.mpr (Q.lt i))
    dsimp only [L]; linarith
  have hside_le : ∀ i : Fin n, Q.upper i - Q.lower i + 2 ≤ L := by
    intro i
    have hle : Q.upper i - Q.lower i ≤ ∑ j : Fin n, (Q.upper j - Q.lower j) :=
      Finset.single_le_sum (f := fun j => Q.upper j - Q.lower j)
        (fun j _ => le_of_lt (sub_pos.mpr (Q.lt j))) (Finset.mem_univ i)
    dsimp only [L]; linarith
  let Cn : ℝ := 2 * (n : ℝ) * L ^ n + 1
  have hCn_pos : 0 < Cn := by
    have : 0 ≤ (n : ℝ) * L ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) n)
    dsimp only [Cn]; linarith
  -- Paso clave: para todo `ε > 0`, existe `P₀' ∈ 𝒫(Q')` tal que para todo `P' ⪰ P₀'` con restricción `P_Q`,
  -- `|s(g, P') - s(g, P_Q)| < ε` y `|S(g, P') - S(g, P_Q)| < ε`.
  have hbridge : ∀ ε > 0, ∃ P₀' : TINT_DEF_00008_ProdPartition Q',
      (∀ i : Fin n, Q.lower i ∈ (P₀' i).nodes ∧ Q.upper i ∈ (P₀' i).nodes) ∧
      ∀ (P' : TINT_DEF_00008_ProdPartition Q') (_hRef : TINT_DEF_00008_Refines P₀' P')
        (ha_in : ∀ i, Q.lower i ∈ (P' i).nodes) (hb_in : ∀ i, Q.upper i ∈ (P' i).nodes),
        let P_Q : TINT_DEF_00008_ProdPartition Q := fun i =>
          restrictPart1D (Q.lt i) (P' i) (ha_in i) (hb_in i)
        |TINT_DEF_00008_lowerSum g P' - TINT_DEF_00008_lowerSum g P_Q| < ε ∧
        |TINT_DEF_00008_upperSum g P' - TINT_DEF_00008_upperSum g P_Q| < ε := by
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * (K + 1) * Cn))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let aδ : Fin n → ℝ := fun i => max (Q'.lower i) (Q.lower i - δ)
    let bδ : Fin n → ℝ := fun i => min (Q'.upper i) (Q.upper i + δ)
    have haδ_mem : ∀ i, aδ i ∈ Set.Icc (Q'.lower i) (Q'.upper i) := fun i =>
      ⟨le_max_left _ _, max_le (le_of_lt (Q'.lt i)) (by linarith [(hQQ' i).2, Q.lt i])⟩
    have hbδ_mem : ∀ i, bδ i ∈ Set.Icc (Q'.lower i) (Q'.upper i) := fun i =>
      ⟨le_min (le_of_lt (Q'.lt i)) (by linarith [(hQQ' i).1, Q.lt i]), min_le_left _ _⟩
    let P₀' : TINT_DEF_00008_ProdPartition Q' := fun i =>
      { nodes := {Q'.lower i, Q'.upper i, Q.lower i, Q.upper i, aδ i, bδ i}
        left_mem := by simp
        right_mem := by simp
        subset_Icc := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨le_rfl, le_of_lt (Q'.lt i)⟩
          · exact ⟨le_of_lt (Q'.lt i), le_rfl⟩
          · exact ⟨(hQQ' i).1, le_trans (le_of_lt (Q.lt i)) (hQQ' i).2⟩
          · exact ⟨le_trans (hQQ' i).1 (le_of_lt (Q.lt i)), (hQQ' i).2⟩
          · exact haδ_mem i
          · exact hbδ_mem i }
    have hmem_Q : ∀ i : Fin n, Q.lower i ∈ (P₀' i).nodes ∧ Q.upper i ∈ (P₀' i).nodes :=
      fun i => ⟨by simp [P₀'], by simp [P₀']⟩
    refine ⟨P₀', hmem_Q, ?_⟩
    intro P' hRef ha_in hb_in
    have haδ_in : ∀ i, aδ i ∈ (P' i).nodes := fun i => hRef i (by simp [P₀'])
    have hbδ_in : ∀ i, bδ i ∈ (P' i).nodes := fun i => hRef i (by simp [P₀'])
    let P_Q : TINT_DEF_00008_ProdPartition Q := fun i => restrictPart1D (Q.lt i) (P' i) (ha_in i) (hb_in i)
    -- Definimos los 3 conjuntos disjuntos: `InQ`, `Bdy`, y el resto (donde `R ∩ Q = ∅`)
    let InQ : Finset (TINT_DEF_00008_SubIdx P') :=
      Finset.univ.filter (fun k' => ∀ i : Fin n, Q.lower i ≤ (P' i).leftPt (k' i) ∧ (P' i).rightPt (k' i) ≤ Q.upper i)
    let QδRect : TINT_DEF_00008_Rect n :=
      { lower := aδ
        upper := bδ
        lt := fun i => by
          have h1 : aδ i ≤ Q.lower i := max_le (hQQ' i).1 (by linarith)
          have h2 : Q.upper i ≤ bδ i := le_min (hQQ' i).2 (by linarith)
          linarith [Q.lt i] }
    let InQδ : Finset (TINT_DEF_00008_SubIdx P') :=
      Finset.univ.filter (fun k' => ∀ i : Fin n, aδ i ≤ (P' i).leftPt (k' i) ∧ (P' i).rightPt (k' i) ≤ bδ i)
    have hInQ_sub : InQ ⊆ InQδ := by
      intro k' hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      have h1 := (Finset.mem_filter.mp hk').2 i
      exact ⟨le_trans (max_le (hQQ' i).1 (by linarith)) h1.1,
             le_trans h1.2 (le_min (hQQ' i).2 (by linarith))⟩
    -- Si `k' ∉ InQδ`, entonces `(subRect P' k').toSet` es disjunto de `Q.toSet`!
    have hout_disj : ∀ k' : TINT_DEF_00008_SubIdx P', k' ∉ InQδ →
        Disjoint (TINT_DEF_00008_subRect P' k').toSet Q.toSet := by
      intro k' hnot
      simp only [InQδ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_and_or] at hnot
      obtain ⟨i, hbad⟩ := hnot
      rw [Set.disjoint_left]
      intro x hxR hxQ
      have hLR := (P' i).leftPt_lt_rightPt (k' i)
      rcases hbad with hlt | hlt
      · push Not at hlt
        -- `(P' i).leftPt (k' i) < aδ i`; como `aδ i ∈ (P' i).nodes`, `(P' i).rightPt (k' i) ≤ aδ i`
        have hRle : (P' i).rightPt (k' i) ≤ aδ i := by
          by_contra hgt; push Not at hgt
          exact (P' i).no_node_strictly_between (k' i) (haδ_in i) ⟨hlt, hgt⟩
        -- Como `(P' i).leftPt (k' i) ≥ Q'.lower i` y `leftPt < aδ i = max (Q'.lower i) (Q.lower i - δ)`,
        -- debe ser `aδ i = Q.lower i - δ < Q.lower i`
        have hLa : Q'.lower i ≤ (P' i).leftPt (k' i) :=
          ((P' i).subinterval_subset_Icc (k' i) (Set.left_mem_Icc.mpr (le_of_lt hLR))).1
        have haδ_lt : aδ i < Q.lower i := by
          dsimp only [aδ]
          rw [max_lt_iff]
          exact ⟨lt_of_le_of_lt hLa (lt_of_lt_of_le hlt (max_le (hQQ' i).1 (by linarith))), by linarith⟩
        have hxiR : x i ≤ (P' i).rightPt (k' i) := (hxR i).2
        linarith [hxiR, (hxQ i).1]
      · push Not at hlt
        have hLge : bδ i ≤ (P' i).leftPt (k' i) := by
          by_contra hgt; push Not at hgt
          exact (P' i).no_node_strictly_between (k' i) (hbδ_in i) ⟨hgt, hlt⟩
        have hRb : (P' i).rightPt (k' i) ≤ Q'.upper i :=
          ((P' i).subinterval_subset_Icc (k' i) (Set.right_mem_Icc.mpr (le_of_lt hLR))).2
        have hbδ_gt : Q.upper i < bδ i := by
          dsimp only [bδ]
          rw [lt_min_iff]
          exact ⟨lt_of_le_of_lt (le_min (hQQ' i).2 (by linarith)) (lt_of_lt_of_le hlt hRb), by linarith⟩
        have hxiL : (P' i).leftPt (k' i) ≤ x i := (hxR i).1
        linarith [hxiL, (hxQ i).2]
    -- En todo `k' ∉ InQδ`, `g ≡ 0` sobre `R_{k'}`, luego `subInf = subSup = 0`
    have hout_zero : ∀ k' : TINT_DEF_00008_SubIdx P', k' ∉ InQδ →
        TINT_DEF_00008_subInf g P' k' = 0 ∧ TINT_DEF_00008_subSup g P' k' = 0 := by
      intro k' hnot
      have hdisj := hout_disj k' hnot
      have himg : g '' (TINT_DEF_00008_subRect P' k').toSet = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hg_zero_out x (Set.disjoint_left.mp hdisj hx)
        · rintro rfl
          obtain ⟨x, hx⟩ := (TINT_DEF_00008_subRect P' k').toSet_nonempty
          exact ⟨x, hx, hg_zero_out x (Set.disjoint_left.mp hdisj hx)⟩
      simp [TINT_DEF_00008_subInf, TINT_DEF_00008_subSup, himg]
    -- Sobre `InQ`, las sumas coinciden exactamente con `P_Q`
    have hInQ_match :
        (∑ k' ∈ InQ, TINT_DEF_00008_subInf g P' k' * (TINT_DEF_00008_subRect P' k').vol) =
          TINT_DEF_00008_lowerSum g P_Q ∧
        (∑ k' ∈ InQ, TINT_DEF_00008_subSup g P' k' * (TINT_DEF_00008_subRect P' k').vol) =
          TINT_DEF_00008_upperSum g P_Q ∧
        (∑ k' ∈ InQ, (TINT_DEF_00008_subRect P' k').vol) = Q.vol := by
      have hex := fun i => restrictPart1D_subintervals (Q.lt i) (P' i) (ha_in i) (hb_in i)
      let emb1 := fun i => (hex i).choose
      have hemb_pts := fun i => (hex i).choose_spec.1
      have hemb_iff := fun i => (hex i).choose_spec.2
      let embProd : TINT_DEF_00008_SubIdx P_Q ↪ TINT_DEF_00008_SubIdx P' :=
        { toFun := fun k i => emb1 i (k i)
          inj' := fun k₁ k₂ h => funext fun i => (emb1 i).injective (congrFun h i) }
      have hInQ_eq : InQ = Finset.univ.map embProd := by
        ext k'
        simp only [InQ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          embProd, Function.Embedding.coeFn_mk]
        constructor
        · intro hk'
          have hexk : ∀ i, ∃ j : Fin (P_Q i).n, emb1 i j = k' i := by
            intro i
            obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((hemb_iff i (k' i)).mp (hk' i))
            exact ⟨j, hj⟩
          exact ⟨fun i => (hexk i).choose, funext fun i => (hexk i).choose_spec⟩
        · rintro ⟨k, rfl⟩ i
          exact (hemb_iff i _).mpr (Finset.mem_map.mpr ⟨k i, Finset.mem_univ _, rfl⟩)
      have hrect_eq : ∀ k : TINT_DEF_00008_SubIdx P_Q,
          TINT_DEF_00008_subRect P' (embProd k) = TINT_DEF_00008_subRect P_Q k := by
        intro k
        cases hL : TINT_DEF_00008_subRect P' (embProd k)
        cases hR : TINT_DEF_00008_subRect P_Q k
        have h1 : ∀ i, (P' i).leftPt (emb1 i (k i)) = (P_Q i).leftPt (k i) := fun i => (hemb_pts i (k i)).1
        have h2 : ∀ i, (P' i).rightPt (emb1 i (k i)) = (P_Q i).rightPt (k i) := fun i => (hemb_pts i (k i)).2
        have hEqL : (TINT_DEF_00008_subRect P' (embProd k)).lower = (TINT_DEF_00008_subRect P_Q k).lower :=
          funext h1
        have hEqU : (TINT_DEF_00008_subRect P' (embProd k)).upper = (TINT_DEF_00008_subRect P_Q k).upper :=
          funext h2
        rw [hL, hR] at hEqL hEqU
        cases hEqL; cases hEqU; rfl
      rw [hInQ_eq, Finset.sum_map, Finset.sum_map, Finset.sum_map]
      refine ⟨?_, ?_, ?_⟩
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [TINT_DEF_00008_subInf, hrect_eq k]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [TINT_DEF_00008_subSup, hrect_eq k]
      · rw [← TINT_PRO_00016_vol_decomp P_Q]
        exact Finset.sum_congr rfl fun k _ => by rw [hrect_eq k]
    -- Análogamente `∑_{k' ∈ InQδ} vol(R_{k'}) = QδRect.vol`
    have hInQδ_vol : ∑ k' ∈ InQδ, (TINT_DEF_00008_subRect P' k').vol = QδRect.vol := by
      let P_Qδ : TINT_DEF_00008_ProdPartition QδRect :=
        fun i => restrictPart1D (QδRect.lt i) (P' i) (haδ_in i) (hbδ_in i)
      have hex := fun i => restrictPart1D_subintervals (QδRect.lt i) (P' i) (haδ_in i) (hbδ_in i)
      let emb1 := fun i => (hex i).choose
      have hemb_pts := fun i => (hex i).choose_spec.1
      have hemb_iff := fun i => (hex i).choose_spec.2
      let embProd : TINT_DEF_00008_SubIdx P_Qδ ↪ TINT_DEF_00008_SubIdx P' :=
        { toFun := fun k i => emb1 i (k i)
          inj' := fun k₁ k₂ h => funext fun i => (emb1 i).injective (congrFun h i) }
      have hEq : InQδ = Finset.univ.map embProd := by
        ext k'
        simp only [InQδ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          embProd, Function.Embedding.coeFn_mk]
        constructor
        · intro hk'
          have hexk : ∀ i, ∃ j : Fin (P_Qδ i).n, emb1 i j = k' i := by
            intro i
            obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((hemb_iff i (k' i)).mp (hk' i))
            exact ⟨j, hj⟩
          exact ⟨fun i => (hexk i).choose, funext fun i => (hexk i).choose_spec⟩
        · rintro ⟨k, rfl⟩ i
          exact (hemb_iff i _).mpr (Finset.mem_map.mpr ⟨k i, Finset.mem_univ _, rfl⟩)
      rw [hEq, Finset.sum_map, ← TINT_PRO_00016_vol_decomp P_Qδ]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [subRect_vol_eq]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 := (hemb_pts i (k i)).1
      have h2 := (hemb_pts i (k i)).2
      change (P' i).rightPt (emb1 i (k i)) - (P' i).leftPt (emb1 i (k i)) =
        (P_Qδ i).rightPt (k i) - (P_Qδ i).leftPt (k i)
      rw [h1, h2]
    -- Cota de volumen de la capa de frontera `InQδ \ InQ`
    have hBdy_vol : ∑ k' ∈ InQδ \ InQ, (TINT_DEF_00008_subRect P' k').vol ≤ Cn * δ := by
      have hadd := Finset.sum_sdiff hInQ_sub (f := fun k' => (TINT_DEF_00008_subRect P' k').vol)
      have hdiff_eq : ∑ k' ∈ InQδ \ InQ, (TINT_DEF_00008_subRect P' k').vol = QδRect.vol - Q.vol := by
        linarith [hadd, hInQ_match.2.2, hInQδ_vol]
      rw [hdiff_eq]
      have hprod_est := prod_sub_prod_le n
        (fun i => bδ i - aδ i) (fun i => Q.upper i - Q.lower i) (2 * δ) L (by linarith) hL_ge
        (fun i => by
          have ha1 : aδ i ≤ Q.lower i := max_le (hQQ' i).1 (by linarith)
          have ha2 : Q.lower i - δ ≤ aδ i := le_max_right _ _
          have hb1 : Q.upper i ≤ bδ i := le_min (hQQ' i).2 (by linarith)
          have hb2 : bδ i ≤ Q.upper i + δ := min_le_right _ _
          have hs := hside_le i
          refine ⟨le_of_lt (sub_pos.mpr (Q.lt i)), by linarith, by linarith, by linarith⟩)
      have h1 : (n : ℝ) * (2 * δ) * L ^ n ≤ Cn * δ := by
        dsimp only [Cn]; nlinarith
      exact le_trans hprod_est h1
    -- Acotamos `|s(g, P') - s(g, P_Q)|` y `|S(g, P') - S(g, P_Q)|` por `K * Cn * δ < ε`
    have hK_est : K * (Cn * δ) < ε := by
      have hδ2 : δ ≤ ε / (2 * (K + 1) * Cn) := min_le_right _ _
      have hden_pos : 0 < 2 * (K + 1) * Cn := by positivity
      have hmul : (K + 1) * Cn * δ ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ (K + 1) * Cn)
        have h2 : (K + 1) * Cn * (ε / (2 * (K + 1) * Cn)) = ε / 2 := by field_simp
        linarith
      nlinarith [mul_pos hCn_pos hδ_pos]
    constructor
    · have hL_split : TINT_DEF_00008_lowerSum g P' =
          (∑ k' ∈ InQδ \ InQ, TINT_DEF_00008_subInf g P' k' * (TINT_DEF_00008_subRect P' k').vol) +
          TINT_DEF_00008_lowerSum g P_Q := by
        unfold TINT_DEF_00008_lowerSum
        rw [← Finset.sum_sdiff (Finset.subset_univ InQδ)]
        have hrest0 : ∑ k' ∈ Finset.univ \ InQδ, TINT_DEF_00008_subInf g P' k' * (TINT_DEF_00008_subRect P' k').vol = 0 :=
          Finset.sum_eq_zero fun k' hk' => by rw [(hout_zero k' (Finset.mem_sdiff.mp hk').2).1, zero_mul]
        rw [hrest0, zero_add, ← Finset.sum_sdiff hInQ_sub, hInQ_match.1]; rfl
      change |TINT_DEF_00008_lowerSum g P' - TINT_DEF_00008_lowerSum g P_Q| < ε
      rw [hL_split, add_sub_cancel_right]
      calc |∑ k' ∈ InQδ \ InQ, TINT_DEF_00008_subInf g P' k' * (TINT_DEF_00008_subRect P' k').vol|
          ≤ ∑ k' ∈ InQδ \ InQ, |TINT_DEF_00008_subInf g P' k' * (TINT_DEF_00008_subRect P' k').vol| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k' ∈ InQδ \ InQ, K * (TINT_DEF_00008_subRect P' k').vol := by
            refine Finset.sum_le_sum fun k' _ => ?_
            rw [abs_mul, abs_of_pos (TINT_DEF_00008_subRect P' k').vol_pos]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P' k').vol_pos)
            rw [abs_le]
            have hne := (TINT_DEF_00008_subRect P' k').toSet_nonempty.image g
            have hbb : BddBelow (g '' (TINT_DEF_00008_subRect P' k').toSet) :=
              ⟨-K, by rintro _ ⟨x, _, rfl⟩; exact (hg_bd x).1⟩
            obtain ⟨x₀, hx₀⟩ := (TINT_DEF_00008_subRect P' k').toSet_nonempty
            exact ⟨le_csInf hne (by rintro _ ⟨x, _, rfl⟩; exact (hg_bd x).1),
                   le_trans (csInf_le hbb ⟨x₀, hx₀, rfl⟩) (hg_bd x₀).2⟩
        _ = K * ∑ k' ∈ InQδ \ InQ, (TINT_DEF_00008_subRect P' k').vol := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (Cn * δ) := mul_le_mul_of_nonneg_left hBdy_vol hK_nonneg
        _ < ε := hK_est
    · have hU_split : TINT_DEF_00008_upperSum g P' =
          (∑ k' ∈ InQδ \ InQ, TINT_DEF_00008_subSup g P' k' * (TINT_DEF_00008_subRect P' k').vol) +
          TINT_DEF_00008_upperSum g P_Q := by
        unfold TINT_DEF_00008_upperSum
        rw [← Finset.sum_sdiff (Finset.subset_univ InQδ)]
        have hrest0 : ∑ k' ∈ Finset.univ \ InQδ, TINT_DEF_00008_subSup g P' k' * (TINT_DEF_00008_subRect P' k').vol = 0 :=
          Finset.sum_eq_zero fun k' hk' => by rw [(hout_zero k' (Finset.mem_sdiff.mp hk').2).2, zero_mul]
        rw [hrest0, zero_add, ← Finset.sum_sdiff hInQ_sub, hInQ_match.2.1]; rfl
      change |TINT_DEF_00008_upperSum g P' - TINT_DEF_00008_upperSum g P_Q| < ε
      rw [hU_split, add_sub_cancel_right]
      calc |∑ k' ∈ InQδ \ InQ, TINT_DEF_00008_subSup g P' k' * (TINT_DEF_00008_subRect P' k').vol|
          ≤ ∑ k' ∈ InQδ \ InQ, |TINT_DEF_00008_subSup g P' k' * (TINT_DEF_00008_subRect P' k').vol| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k' ∈ InQδ \ InQ, K * (TINT_DEF_00008_subRect P' k').vol := by
            refine Finset.sum_le_sum fun k' _ => ?_
            rw [abs_mul, abs_of_pos (TINT_DEF_00008_subRect P' k').vol_pos]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (TINT_DEF_00008_subRect P' k').vol_pos)
            rw [abs_le]
            have hne := (TINT_DEF_00008_subRect P' k').toSet_nonempty.image g
            have hba : BddAbove (g '' (TINT_DEF_00008_subRect P' k').toSet) :=
              ⟨K, by rintro _ ⟨x, _, rfl⟩; exact (hg_bd x).2⟩
            obtain ⟨x₀, hx₀⟩ := (TINT_DEF_00008_subRect P' k').toSet_nonempty
            exact ⟨le_trans (hg_bd x₀).1 (le_csSup hba ⟨x₀, hx₀, rfl⟩),
                   csSup_le hne (by rintro _ ⟨x, _, rfl⟩; exact (hg_bd x).2)⟩
        _ = K * ∑ k' ∈ InQδ \ InQ, (TINT_DEF_00008_subRect P' k').vol := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (Cn * δ) := mul_le_mul_of_nonneg_left hBdy_vol hK_nonneg
        _ < ε := hK_est
  -- Concluimos la equivalencia y la igualdad de integrales
  have hiff : g ∈ TINT_DEF_00008_RiemannSet Q ↔ g ∈ TINT_DEF_00008_RiemannSet Q' := by
    rw [TINT_PRO_00016_darboux_criterion hg_bdQ, TINT_PRO_00016_darboux_criterion hg_bdQ']
    constructor
    · intro hQ ε hε
      obtain ⟨P₀', hmem0, hbr⟩ := hbridge (ε / 4) (by linarith)
      obtain ⟨P_Q0, hPQ0⟩ := hQ (ε / 2) (by linarith)
      let P' : TINT_DEF_00008_ProdPartition Q' := fun i =>
        { nodes := (P₀' i).nodes ∪ (P_Q0 i).nodes
          left_mem := Finset.mem_union_left _ (P₀' i).left_mem
          right_mem := Finset.mem_union_left _ (P₀' i).right_mem
          subset_Icc := fun x hx => by
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact (P₀' i).subset_Icc x h1
            · have := (P_Q0 i).subset_Icc x h2
              exact ⟨le_trans (hQQ' i).1 this.1, le_trans this.2 (hQQ' i).2⟩ }
      have hRef : TINT_DEF_00008_Refines P₀' P' := fun _ => Finset.subset_union_left
      have ha_in : ∀ i, Q.lower i ∈ (P' i).nodes := fun i => hRef i (hmem0 i).1
      have hb_in : ∀ i, Q.upper i ∈ (P' i).nodes := fun i => hRef i (hmem0 i).2
      have hEst := hbr P' hRef ha_in hb_in
      have hRefQ : TINT_DEF_00008_Refines P_Q0 (fun i => restrictPart1D (Q.lt i) (P' i) (ha_in i) (hb_in i)) := by
        intro i x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, (P_Q0 i).subset_Icc x hx⟩
      have hmono := TINT_PRO_00016_refinement_mono hg_bdQ hRefQ
      refine ⟨P', ?_⟩
      have h1 := (abs_lt.mp hEst.1).1
      have h2 := (abs_lt.mp hEst.2).2
      linarith [hPQ0, hmono.1, hmono.2.2]
    · intro hQ' ε hε
      obtain ⟨P₀', hmem0, hbr⟩ := hbridge (ε / 4) (by linarith)
      obtain ⟨P₁', hP₁'⟩ := hQ' (ε / 2) (by linarith)
      let P' := prodCommonRefinement P₀' P₁'
      have hRef0 : TINT_DEF_00008_Refines P₀' P' := fun _ => Finset.subset_union_left
      have hRef1 : TINT_DEF_00008_Refines P₁' P' := fun _ => Finset.subset_union_right
      have ha_in : ∀ i, Q.lower i ∈ (P' i).nodes := fun i => hRef0 i (hmem0 i).1
      have hb_in : ∀ i, Q.upper i ∈ (P' i).nodes := fun i => hRef0 i (hmem0 i).2
      have hEst := hbr P' hRef0 ha_in hb_in
      have hmono := TINT_PRO_00016_refinement_mono hg_bdQ' hRef1
      refine ⟨fun i => restrictPart1D (Q.lt i) (P' i) (ha_in i) (hb_in i), ?_⟩
      have h1 := (abs_lt.mp hEst.1).2
      have h2 := (abs_lt.mp hEst.2).1
      linarith [hP₁', hmono.1, hmono.2.2]
  refine ⟨hiff, ?_⟩
  intro hgQ
  have hgQ' := hiff.mp hgQ
  by_contra hne
  have hpos : 0 < |TINT_DEF_00008_integral Q g - TINT_DEF_00008_integral Q' g| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε := |TINT_DEF_00008_integral Q g - TINT_DEF_00008_integral Q' g|
  obtain ⟨P₀', hmem0, hbr⟩ := hbridge (ε / 4) (by linarith)
  obtain ⟨P₁', hP₁'⟩ := (TINT_PRO_00016_darboux_criterion hg_bdQ').mp hgQ' (ε / 4) (by linarith)
  let P' := prodCommonRefinement P₀' P₁'
  have hRef0 : TINT_DEF_00008_Refines P₀' P' := fun _ => Finset.subset_union_left
  have hRef1 : TINT_DEF_00008_Refines P₁' P' := fun _ => Finset.subset_union_right
  have ha_in : ∀ i, Q.lower i ∈ (P' i).nodes := fun i => hRef0 i (hmem0 i).1
  have hb_in : ∀ i, Q.upper i ∈ (P' i).nodes := fun i => hRef0 i (hmem0 i).2
  have hEst := hbr P' hRef0 ha_in hb_in
  have hmono' := TINT_PRO_00016_refinement_mono hg_bdQ' hRef1
  have hoQ := (TINT_PRO_00016_lower_le_upper hg_bdQ).2.1 (fun i => restrictPart1D (Q.lt i) (P' i) (ha_in i) (hb_in i))
  have hoQ' := (TINT_PRO_00016_lower_le_upper hg_bdQ').2.1 P'
  have heqQ := hgQ.2
  have heqQ' := hgQ'.2
  have hlt : |TINT_DEF_00008_lowerIntegral Q g - TINT_DEF_00008_lowerIntegral Q' g| < ε := by
    rw [abs_lt]
    have h1 := abs_lt.mp hEst.1
    have h2 := abs_lt.mp hEst.2
    constructor <;> linarith [hoQ.1, hoQ.2, hoQ'.1, hoQ'.2, heqQ, heqQ', hP₁', hmono'.1, hmono'.2.2]
  have hε_eq : ε = |TINT_DEF_00008_lowerIntegral Q g - TINT_DEF_00008_lowerIntegral Q' g| := rfl
  linarith

/-- `TINT-THM-00015` (Parte 1): Independencia del rectángulo envolvente `Q ⊇ E`. -/
theorem TINT_THM_00015_enclosing_independent {n : ℕ}
    {E : Set (Fin n → ℝ)} {Q₁ Q₂ : TINT_DEF_00008_Rect n}
    (hEQ₁ : E ⊆ Q₁.toSet) (hEQ₂ : E ⊆ Q₂.toSet)
    {f : (Fin n → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hfK : ∀ x ∈ E, |f x| ≤ K) :
    (TINT_DEF_00009_extZero E f ∈ TINT_DEF_00008_RiemannSet Q₁ ↔
      TINT_DEF_00009_extZero E f ∈ TINT_DEF_00008_RiemannSet Q₂) ∧
    (TINT_DEF_00009_extZero E f ∈ TINT_DEF_00008_RiemannSet Q₁ →
      TINT_DEF_00008_integral Q₁ (TINT_DEF_00009_extZero E f) =
      TINT_DEF_00008_integral Q₂ (TINT_DEF_00009_extZero E f)) := by
  let Qstar : TINT_DEF_00008_Rect n :=
    { lower := fun i => min (Q₁.lower i) (Q₂.lower i)
      upper := fun i => max (Q₁.upper i) (Q₂.upper i)
      lt := fun i => lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (Q₁.lt i) (le_max_left _ _)) }
  have h1 := enclosing_subset (Q := Q₁) (Q' := Qstar)
    (fun i => ⟨min_le_left _ _, le_max_left _ _⟩) hEQ₁ hK hfK
  have h2 := enclosing_subset (Q := Q₂) (Q' := Qstar)
    (fun i => ⟨min_le_right _ _, le_max_right _ _⟩) hEQ₂ hK hfK
  refine ⟨h1.1.trans h2.1.symm, fun h => ?_⟩
  rw [h1.2 h, ← h2.2 (h1.1.trans h2.1.symm |>.mp h)]

/-- Lema auxiliar: `indicator E` coincide con `extZero E (fun _ => 1)`. -/
private lemma indicator_eq_extZero {n : ℕ} (E : Set (Fin n → ℝ)) :
    TINT_DEF_00009_indicator E = TINT_DEF_00009_extZero E (fun _ => 1) := rfl

/-- `TINT-THM-00015` (Parte 2): Un conjunto acotado `E ⊆ ℝⁿ` (`n ≥ 1`) es Jordan-medible si y
sólo si su frontera `∂E` tiene contenido nulo en `ℝⁿ`. -/
theorem TINT_THM_00015_jordanMeasurable_iff_boundary_contentZero {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ℝ)} (hE_bdd : ∃ Q₀ : TINT_DEF_00008_Rect n, E ⊆ Q₀.toSet) :
    TINT_DEF_00009_JordanMeasurable E ↔
      TINT_DEF_00009_HasContentZeroN (TINT_DEF_00009_boundary E) := by
  classical
  obtain ⟨Q₀, hEQ₀⟩ := hE_bdd
  -- Rectángulo `Q` que contiene a `E` (y a `∂E`) en su interior estricto
  let Q : TINT_DEF_00008_Rect n :=
    { lower := fun i => Q₀.lower i - 1
      upper := fun i => Q₀.upper i + 1
      lt := fun i => by linarith [Q₀.lt i] }
  have hEQ : E ⊆ Q.toSet := fun x hx i =>
    ⟨by linarith [(hEQ₀ hx i).1], by linarith [(hEQ₀ hx i).2]⟩
  have hbd_ind : ∀ x : Fin n → ℝ, (0 : ℝ) ≤ TINT_DEF_00009_indicator E x ∧
      TINT_DEF_00009_indicator E x ≤ 1 := fun x => by
    dsimp only [TINT_DEF_00009_indicator]; split_ifs <;> norm_num
  have hbd_indQ : ∀ x ∈ Q.toSet, (0 : ℝ) ≤ TINT_DEF_00009_indicator E x ∧
      TINT_DEF_00009_indicator E x ≤ 1 := fun x _ => hbd_ind x
  have hJM_iff : TINT_DEF_00009_JordanMeasurable E ↔
      TINT_DEF_00009_indicator E ∈ TINT_DEF_00008_RiemannSet Q := by
    constructor
    · rintro ⟨Q', hEQ', hR'⟩
      rw [indicator_eq_extZero] at hR' ⊢
      exact (TINT_THM_00015_enclosing_independent hEQ' hEQ zero_le_one (fun _ _ => by simp)).1.mp hR'
    · exact fun hR => ⟨Q, hEQ, hR⟩
  rw [hJM_iff]
  have hBdy_in_Q0 : TINT_DEF_00009_boundary E ⊆ Q₀.toSet := by
    intro x hx i
    constructor
    · by_contra hlt; push Not at hlt
      obtain ⟨y, hyB, hyE⟩ := (hx (Q₀.lower i - x i) (by linarith)).1
      have h1 := (abs_lt.mp (hyB i)).2
      linarith [(hEQ₀ hyE i).1]
    · by_contra hlt; push Not at hlt
      obtain ⟨y, hyB, hyE⟩ := (hx (x i - Q₀.upper i) (by linarith)).1
      have h1 := (abs_lt.mp (hyB i)).1
      linarith [(hEQ₀ hyE i).2]
  -- Caracterización de `subSup - subInf` para `indicator E`
  have hosc_ind : ∀ (P : TINT_DEF_00008_ProdPartition Q) (k : TINT_DEF_00008_SubIdx P),
      let R := (TINT_DEF_00008_subRect P k).toSet
      ((R ∩ E).Nonempty ∧ (R ∩ Eᶜ).Nonempty →
        TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k -
        TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k = 1) ∧
      (¬ ((R ∩ E).Nonempty ∧ (R ∩ Eᶜ).Nonempty) →
        TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k -
        TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k = 0) := by
    intro P k R
    have hneR := (TINT_DEF_00008_subRect P k).toSet_nonempty
    have hba : BddAbove (TINT_DEF_00009_indicator E '' R) := ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (hbd_ind x).2⟩
    have hbb : BddBelow (TINT_DEF_00009_indicator E '' R) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (hbd_ind x).1⟩
    constructor
    · rintro ⟨⟨p, hpR, hpE⟩, ⟨q, hqR, hqE⟩⟩
      have hqnot : q ∉ E := hqE
      have hsup1 : TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k = 1 :=
        le_antisymm (csSup_le (hneR.image _) (by rintro _ ⟨x, _, rfl⟩; exact (hbd_ind x).2))
          (by
            have h1 : TINT_DEF_00009_indicator E p ≤ sSup (TINT_DEF_00009_indicator E '' R) :=
              le_csSup hba ⟨p, hpR, rfl⟩
            have hp1 : TINT_DEF_00009_indicator E p = 1 := if_pos hpE
            change 1 ≤ sSup (TINT_DEF_00009_indicator E '' R)
            linarith)
      have hinf0 : TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k = 0 :=
        le_antisymm
          (by
            have h1 : sInf (TINT_DEF_00009_indicator E '' R) ≤ TINT_DEF_00009_indicator E q :=
              csInf_le hbb ⟨q, hqR, rfl⟩
            have hq0 : TINT_DEF_00009_indicator E q = 0 := if_neg hqnot
            change sInf (TINT_DEF_00009_indicator E '' R) ≤ 0
            linarith)
          (le_csInf (hneR.image _) (by rintro _ ⟨x, _, rfl⟩; exact (hbd_ind x).1))
      rw [hsup1, hinf0, sub_zero]
    · intro hnot
      by_cases h1 : (R ∩ E).Nonempty
      · have h2 : ¬ (R ∩ Eᶜ).Nonempty := fun h => hnot ⟨h1, h⟩
        have hall : ∀ x ∈ R, x ∈ E := fun x hx => by
          by_contra hxE; exact h2 ⟨x, hx, hxE⟩
        have himg : TINT_DEF_00009_indicator E '' R = {1} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨x, hx, rfl⟩; simp [TINT_DEF_00009_indicator, hall x hx],
                 by rintro rfl; obtain ⟨x, hx⟩ := hneR; exact ⟨x, hx, by simp [TINT_DEF_00009_indicator, hall x hx]⟩⟩
        change sSup (TINT_DEF_00009_indicator E '' R) - sInf (TINT_DEF_00009_indicator E '' R) = 0
        rw [himg, csSup_singleton, csInf_singleton, sub_self]
      · have hall : ∀ x ∈ R, x ∉ E := fun x hx hxE => h1 ⟨x, hx, hxE⟩
        have himg : TINT_DEF_00009_indicator E '' R = {0} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨x, hx, rfl⟩; simp [TINT_DEF_00009_indicator, hall x hx],
                 by rintro rfl; obtain ⟨x, hx⟩ := hneR; exact ⟨x, hx, by simp [TINT_DEF_00009_indicator, hall x hx]⟩⟩
        change sSup (TINT_DEF_00009_indicator E '' R) - sInf (TINT_DEF_00009_indicator E '' R) = 0
        rw [himg, csSup_singleton, csInf_singleton, sub_self]
  constructor
  · -- Dirección `(→)`: `1_E ∈ ℛ(Q)` implica `∂E` tiene contenido nulo en `ℝⁿ`
    intro hR ε hε
    obtain ⟨P, hP⟩ := (TINT_PRO_00016_darboux_criterion hbd_indQ).mp hR (ε / 2) (by linarith)
    let F : Finset (TINT_DEF_00008_SubIdx P) :=
      Finset.univ.filter (fun k => ((TINT_DEF_00008_subRect P k).toSet ∩ E).Nonempty ∧
                                   ((TINT_DEF_00008_subRect P k).toSet ∩ Eᶜ).Nonempty)
    have hF_vol : ∑ k ∈ F, (TINT_DEF_00008_subRect P k).vol < ε / 2 := by
      have heq : ∑ k ∈ F, (TINT_DEF_00008_subRect P k).vol =
          TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator E) P -
          TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator E) P := by
        unfold TINT_DEF_00008_upperSum TINT_DEF_00008_lowerSum
        rw [← Finset.sum_sub_distrib]
        have hrew : ∀ k : TINT_DEF_00008_SubIdx P,
            TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k * (TINT_DEF_00008_subRect P k).vol -
            TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k * (TINT_DEF_00008_subRect P k).vol =
            (TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k -
             TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k) * (TINT_DEF_00008_subRect P k).vol :=
          fun _ => by ring
        simp_rw [hrew]
        rw [← Finset.sum_sdiff (Finset.subset_univ F)]
        have h0 : ∑ k ∈ Finset.univ \ F,
            (TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k -
             TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k) * (TINT_DEF_00008_subRect P k).vol = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnotF : ¬ (((TINT_DEF_00008_subRect P k).toSet ∩ E).Nonempty ∧
                            ((TINT_DEF_00008_subRect P k).toSet ∩ Eᶜ).Nonempty) := by
              intro h; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [(hosc_ind P k).2 hnotF, zero_mul]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(hosc_ind P k).1 (Finset.mem_filter.mp hk).2, one_mul]
      linarith
    -- Probamos que `∂E ⊆ ⋃_{k ∈ F} R_k`
    have hcov_F : TINT_DEF_00009_boundary E ⊆ ⋃ k ∈ F, (TINT_DEF_00008_subRect P k).toSet := by
      intro x hx
      have hxQ0 := hBdy_in_Q0 hx
      -- Construimos `r > 0` tal que `B_r^∞(x) ⊆ Q` y `B_r^∞(x)` no corta ningún `R_k` que no contenga a `x`
      have hdist_pos : ∀ k : TINT_DEF_00008_SubIdx P, x ∉ (TINT_DEF_00008_subRect P k).toSet →
          ∃ r > 0, Disjoint (TINT_DEF_00008_ballInf x r) (TINT_DEF_00008_subRect P k).toSet := by
        intro k hxk
        simp only [TINT_DEF_00008_Rect.toSet, Set.mem_setOf_eq, Set.mem_Icc, not_forall, not_and_or] at hxk
        obtain ⟨i, hlt | hlt⟩ := hxk
        · push Not at hlt
          refine ⟨(TINT_DEF_00008_subRect P k).lower i - x i, by linarith, Set.disjoint_left.mpr ?_⟩
          intro y hyB hyR
          linarith [(abs_lt.mp (hyB i)).2, (hyR i).1]
        · push Not at hlt
          refine ⟨x i - (TINT_DEF_00008_subRect P k).upper i, by linarith, Set.disjoint_left.mpr ?_⟩
          intro y hyB hyR
          linarith [(abs_lt.mp (hyB i)).1, (hyR i).2]
      let Bad : Finset (TINT_DEF_00008_SubIdx P) :=
        Finset.univ.filter (fun k => x ∉ (TINT_DEF_00008_subRect P k).toSet)
      let radOf : TINT_DEF_00008_SubIdx P → ℝ := fun k =>
        if h : x ∉ (TINT_DEF_00008_subRect P k).toSet then (hdist_pos k h).choose else 1
      let r : ℝ := (insert (1 : ℝ) (Bad.image radOf)).min' (Finset.insert_nonempty _ _)
      have hr_pos : 0 < r := by
        have hmem := Finset.min'_mem (insert (1 : ℝ) (Bad.image radOf)) (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · linarith
        · obtain ⟨k, hk, heq_r⟩ := Finset.mem_image.mp h2
          have hnot := (Finset.mem_filter.mp hk).2
          have hpos_k : 0 < radOf k := by
            dsimp only [radOf]; rw [dif_pos hnot]
            exact (hdist_pos k hnot).choose_spec.1
          change 0 < (insert (1 : ℝ) (Bad.image radOf)).min' (Finset.insert_nonempty _ _)
          linarith
      have hr_le_one : r ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hball_sub_Q : TINT_DEF_00008_ballInf x r ⊆ Q.toSet := by
        intro y hy i
        have := abs_lt.mp (hy i)
        exact ⟨by linarith [(hxQ0 i).1], by linarith [(hxQ0 i).2]⟩
      have hball_cover : ∀ y ∈ TINT_DEF_00008_ballInf x r,
          ∃ k : TINT_DEF_00008_SubIdx P, x ∈ (TINT_DEF_00008_subRect P k).toSet ∧
                                         y ∈ (TINT_DEF_00008_subRect P k).toSet := by
        intro y hy
        -- Todo punto `y ∈ Q` pertenece a algún subrectángulo `R_k` de `P`
        have hyQ := hball_sub_Q hy
        have hex_coord : ∀ i : Fin n, ∃ j : Fin (P i).n, y i ∈ Set.Icc ((P i).leftPt j) ((P i).rightPt j) := by
          intro i
          let Si := Finset.univ.filter (fun t : Fin ((P i).n + 1) => (P i).pts t ≤ y i)
          have h0 : (0 : Fin ((P i).n + 1)) ∈ Si :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(P i).pts_zero]; exact (hyQ i).1⟩
          let t₀ := Si.max' ⟨0, h0⟩
          have ht₀ : (P i).pts t₀ ≤ y i := (Finset.mem_filter.mp (Finset.max'_mem Si _)).2
          by_cases hlast : t₀ = Fin.last (P i).n
          · refine ⟨⟨(P i).n - 1, by have := (P i).n_pos; omega⟩, ?_, ?_⟩
            · have hle : (P i).leftPt ⟨(P i).n - 1, by have := (P i).n_pos; omega⟩ ≤ (P i).pts (Fin.last (P i).n) :=
                (P i).pts_strictMono.monotone (Fin.le_last _)
              linarith [hlast ▸ ht₀]
            · have heqR : (P i).rightPt ⟨(P i).n - 1, by have := (P i).n_pos; omega⟩ = Q.upper i := by
                have h1 : (⟨(P i).n - 1, by have := (P i).n_pos; omega⟩ : Fin (P i).n).succ = Fin.last (P i).n := by
                  ext; simp; have := (P i).n_pos; omega
                rw [TINT_DEF_00003_Partition.rightPt, h1, (P i).pts_last]
              rw [heqR]; exact (hyQ i).2
          · have ht_lt : t₀.val < (P i).n := by
              have := t₀.isLt; have : t₀.val ≠ (P i).n := fun h => hlast (Fin.ext h); omega
            let j : Fin (P i).n := ⟨t₀.val, ht_lt⟩
            refine ⟨j, ht₀, ?_⟩
            by_contra hgt; push Not at hgt
            have hmemS : j.succ ∈ Si := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
            have hle := Finset.le_max' Si j.succ hmemS
            have : j.val + 1 ≤ t₀.val := hle
            dsimp only [j] at this; omega
        let k : TINT_DEF_00008_SubIdx P := fun i => (hex_coord i).choose
        have hyR : y ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => (hex_coord i).choose_spec
        have hxR : x ∈ (TINT_DEF_00008_subRect P k).toSet := by
          by_contra hnot
          have hkBad : k ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
          have hr_le : r ≤ radOf k := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkBad))
          have hyB' : y ∈ TINT_DEF_00008_ballInf x (radOf k) := fun i => lt_of_lt_of_le (hy i) hr_le
          have hdisj := (hdist_pos k hnot).choose_spec.2
          simp only [radOf, dif_pos hnot] at hyB'
          exact Set.disjoint_left.mp hdisj hyB' hyR
        exact ⟨k, hxR, hyR⟩
      by_cases hxE : x ∈ E
      · obtain ⟨y, hyB, hyEc⟩ := (hx r hr_pos).2
        obtain ⟨k, hxR, hyR⟩ := hball_cover y hyB
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxR, hxE⟩, ⟨y, hyR, hyEc⟩⟩, hxR⟩
      · obtain ⟨y, hyB, hyE⟩ := (hx r hr_pos).1
        obtain ⟨k, hxR, hyR⟩ := hball_cover y hyB
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hyR, hyE⟩, ⟨x, hxR, hxE⟩⟩, hxR⟩
    -- Ensanchamos ligeramente los rectángulos de `F` para obtener cajas abiertas de volumen `< ε`
    by_cases hFne : F.Nonempty
    · have hm1 : 1 ≤ F.card := Finset.one_le_card.mpr hFne
      let L : ℝ := 1 + ∑ i : Fin n, (Q.upper i - Q.lower i) + 2
      have hL_ge : 1 ≤ L := by
        have : 0 ≤ ∑ i : Fin n, (Q.upper i - Q.lower i) :=
          Finset.sum_nonneg fun i _ => le_of_lt (sub_pos.mpr (Q.lt i))
        dsimp only [L]; linarith
      let Cn : ℝ := 2 * (n : ℝ) * L ^ n + 1
      have hCn_pos : 0 < Cn := by
        have : 0 ≤ (n : ℝ) * L ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) n)
        dsimp only [Cn]; linarith
      let η : ℝ := min (1 / 2) (ε / (4 * (F.card : ℝ) * Cn))
      have hFcard_pos : (0 : ℝ) < F.card := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
      have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
      have hη_le : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      let eF := F.equivFin.symm
      let U : Fin F.card → TINT_DEF_00008_Rect n := fun j =>
        let R := TINT_DEF_00008_subRect P (eF j).1
        { lower := fun i => R.lower i - η
          upper := fun i => R.upper i + η
          lt := fun i => by linarith [R.lt i] }
      refine ⟨F.card, U, hm1, ?_, ?_⟩
      · intro x hx
        obtain ⟨k, hk, hxR⟩ := Set.mem_iUnion₂.mp (hcov_F hx)
        refine Set.mem_iUnion.mpr ⟨F.equivFin ⟨k, hk⟩, fun i => ?_⟩
        have he : (eF (F.equivFin ⟨k, hk⟩)).1 = k := by simp [eF]
        simp only [U, Set.mem_Ioo, he]
        exact ⟨by linarith [(hxR i).1], by linarith [(hxR i).2]⟩
      · have hvol_each : ∀ j : Fin F.card, (U j).vol ≤ (TINT_DEF_00008_subRect P (eF j).1).vol + Cn * η := by
          intro j
          let R := TINT_DEF_00008_subRect P (eF j).1
          have hprod := prod_sub_prod_le n (fun i => (R.upper i + η) - (R.lower i - η))
            (fun i => R.upper i - R.lower i) (2 * η) L (by linarith) hL_ge (fun i => by
              have hsub := subRect_subset P (eF j).1
              have hLa : Q.lower i ≤ R.lower i := (hsub (R.toSet_nonempty.some_mem) i).1 |> fun _ =>
                ((P i).subinterval_subset_Icc ((eF j).1 i) (Set.left_mem_Icc.mpr (le_of_lt (R.lt i)))).1
              have hRb : R.upper i ≤ Q.upper i :=
                ((P i).subinterval_subset_Icc ((eF j).1 i) (Set.right_mem_Icc.mpr (le_of_lt (R.lt i)))).2
              have hle_sum : Q.upper i - Q.lower i ≤ ∑ t : Fin n, (Q.upper t - Q.lower t) :=
                Finset.single_le_sum (f := fun t => Q.upper t - Q.lower t)
                  (fun t _ => le_of_lt (sub_pos.mpr (Q.lt t))) (Finset.mem_univ i)
              refine ⟨le_of_lt (sub_pos.mpr (R.lt i)), by linarith, by dsimp only [L]; linarith, by linarith⟩)
          have h1 : (n : ℝ) * (2 * η) * L ^ n ≤ Cn * η := by dsimp only [Cn]; nlinarith
          have hUvol : (U j).vol = ∏ i : Fin n, ((R.upper i + η) - (R.lower i - η)) := rfl
          have hRvol : (TINT_DEF_00008_subRect P (eF j).1).vol = ∏ i : Fin n, (R.upper i - R.lower i) := rfl
          rw [hUvol, hRvol]; linarith
        have hsum_le : ∑ j : Fin F.card, (U j).vol ≤
            (∑ k ∈ F, (TINT_DEF_00008_subRect P k).vol) + (F.card : ℝ) * (Cn * η) := by
          calc ∑ j : Fin F.card, (U j).vol
              ≤ ∑ j : Fin F.card, ((TINT_DEF_00008_subRect P (eF j).1).vol + Cn * η) :=
                Finset.sum_le_sum fun j _ => hvol_each j
            _ = (∑ j : Fin F.card, (TINT_DEF_00008_subRect P (eF j).1).vol) + (F.card : ℝ) * (Cn * η) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (∑ k ∈ F, (TINT_DEF_00008_subRect P k).vol) + (F.card : ℝ) * (Cn * η) := by
                congr 1
                rw [← Finset.sum_attach (s := F)]
                exact Fintype.sum_equiv eF _ _ (fun _ => rfl)
        have htail : (F.card : ℝ) * (Cn * η) ≤ ε / 4 := by
          have hη2 : η ≤ ε / (4 * (F.card : ℝ) * Cn) := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ (F.card : ℝ) * Cn)
          have h2 : (F.card : ℝ) * Cn * (ε / (4 * (F.card : ℝ) * Cn)) = ε / 4 := by field_simp
          linarith
        linarith
    · -- `F = ∅`, luego `∂E = ∅`: basta cualquier caja abierta de volumen `< ε`
      rw [Finset.not_nonempty_iff_eq_empty] at hFne
      have hBdy_empty : TINT_DEF_00009_boundary E = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx; have := hcov_F hx; simp [hFne] at this
      let s : ℝ := min 1 (ε / 2)
      have hs : 0 < s := lt_min zero_lt_one (by linarith)
      let U0 : TINT_DEF_00008_Rect n :=
        { lower := fun _ => 0, upper := fun _ => s, lt := fun _ => hs }
      have hvol0 : U0.vol < ε := by
        have hU : U0.vol = s ^ n := by simp [U0, TINT_DEF_00008_Rect.vol]
        rw [hU]
        have hpow : s ^ n ≤ s ^ 1 := pow_le_pow_of_le_one (le_of_lt hs) (min_le_left _ _) hn
        have hs2 : s ≤ ε / 2 := min_le_right _ _
        simp only [pow_one] at hpow
        linarith
      refine ⟨1, fun _ => U0, le_rfl, ?_, by simpa using hvol0⟩
      rw [hBdy_empty]; exact Set.empty_subset _
  · -- Dirección `(←)`: `∂E` tiene contenido nulo en `ℝⁿ` implica `1_E ∈ ℛ(Q)`
    intro hBdy_c0
    rw [TINT_PRO_00016_darboux_criterion hbd_indQ]
    intro ε hε
    obtain ⟨m, U, hm1, hcov_Bdy, hsum_U⟩ := hBdy_c0 (ε / 2) (by linarith)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
    -- Ensanchamos cada `U j` en `η > 0` común a `V j` con `∑ vol(V j) < ε`
    let L : ℝ := 1 + (∑ j : Fin m, ∑ i : Fin n, ((U j).upper i - (U j).lower i)) + 2
    have hL_ge : 1 ≤ L := by
      have : 0 ≤ ∑ j : Fin m, ∑ i : Fin n, ((U j).upper i - (U j).lower i) :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => le_of_lt (sub_pos.mpr ((U j).lt i))
      dsimp only [L]; linarith
    let Cn : ℝ := 2 * (n : ℝ) * L ^ n + 1
    have hCn_pos : 0 < Cn := by
      have : 0 ≤ (n : ℝ) * L ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) n)
      dsimp only [Cn]; linarith
    let η : ℝ := min (1 / 2) (ε / (4 * (m : ℝ) * Cn))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let V : Fin m → TINT_DEF_00008_Rect n := fun j =>
      { lower := fun i => (U j).lower i - η
        upper := fun i => (U j).upper i + η
        lt := fun i => by linarith [(U j).lt i] }
    have hsum_V : ∑ j : Fin m, (V j).vol < ε := by
      have hvol_j : ∀ j : Fin m, (V j).vol ≤ (U j).vol + Cn * η := by
        intro j
        have hprod := prod_sub_prod_le n (fun i => (V j).upper i - (V j).lower i)
          (fun i => (U j).upper i - (U j).lower i) (2 * η) L (by linarith) hL_ge (fun i => by
            have h1 : (U j).upper i - (U j).lower i ≤ ∑ t : Fin n, ((U j).upper t - (U j).lower t) :=
              Finset.single_le_sum (f := fun t => (U j).upper t - (U j).lower t)
                (fun t _ => le_of_lt (sub_pos.mpr ((U j).lt t))) (Finset.mem_univ i)
            have h2 : ∑ t : Fin n, ((U j).upper t - (U j).lower t) ≤
                ∑ j' : Fin m, ∑ t : Fin n, ((U j').upper t - (U j').lower t) :=
              Finset.single_le_sum (f := fun j' => ∑ t : Fin n, ((U j').upper t - (U j').lower t))
                (fun j' _ => Finset.sum_nonneg fun t _ => le_of_lt (sub_pos.mpr ((U j').lt t)))
                (Finset.mem_univ j)
            refine ⟨le_of_lt (sub_pos.mpr ((U j).lt i)), by dsimp only [V]; linarith,
              by dsimp only [V, L]; linarith, by dsimp only [V]; linarith⟩)
        have h1 : (n : ℝ) * (2 * η) * L ^ n ≤ Cn * η := by dsimp only [Cn]; nlinarith
        unfold TINT_DEF_00008_Rect.vol
        linarith
      have hsum1 : ∑ j : Fin m, (V j).vol ≤ (∑ j : Fin m, (U j).vol) + (m : ℝ) * (Cn * η) := by
        calc ∑ j : Fin m, (V j).vol
            ≤ ∑ j : Fin m, ((U j).vol + Cn * η) := Finset.sum_le_sum fun j _ => hvol_j j
          _ = (∑ j : Fin m, (U j).vol) + (m : ℝ) * (Cn * η) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htail : (m : ℝ) * (Cn * η) ≤ ε / 4 := by
        have hη2 : η ≤ ε / (4 * (m : ℝ) * Cn) := min_le_right _ _
        have h1 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ (m : ℝ) * Cn)
        have h2 : (m : ℝ) * Cn * (ε / (4 * (m : ℝ) * Cn)) = ε / 4 := by field_simp
        linarith
      linarith
    -- Construimos `P : ProdPartition Q` de malla `< η` en cada eje
    have hP_ex : ∀ i : Fin n, ∃ Pi : TINT_DEF_00003_Partition (Q.lower i) (Q.upper i) (Q.lt i), Pi.mesh < η := fun i => by
      obtain ⟨mi, hmi, _, hlti⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt (Q.lt i) hη_pos
      exact ⟨TINT_LEM_00003_equidistant (Q.lt i) mi hmi, hlti⟩
    let P : TINT_DEF_00008_ProdPartition Q := fun i => (hP_ex i).choose
    have hP_mesh : ∀ i : Fin n, (P i).mesh < η := fun i => (hP_ex i).choose_spec
    -- Todo subrectángulo `k ∈ F` (que corta a `E` y a `Eᶜ`) contiene un punto de `∂E`, luego queda contenido en algún `V j`
    let F : Finset (TINT_DEF_00008_SubIdx P) :=
      Finset.univ.filter (fun k => ((TINT_DEF_00008_subRect P k).toSet ∩ E).Nonempty ∧
                                   ((TINT_DEF_00008_subRect P k).toSet ∩ Eᶜ).Nonempty)
    have hF_in_V : ∀ k ∈ F, ∃ j : Fin m,
        ∀ i : Fin n, (V j).lower i ≤ (P i).leftPt (k i) ∧ (P i).rightPt (k i) ≤ (V j).upper i := by
      intro k hk
      obtain ⟨⟨p, hpR, hpE⟩, ⟨q, hqR, hqEc⟩⟩ := (Finset.mem_filter.mp hk).2
      -- Segmento convexo `γ(t) = (1 - t)p + t q` dentro de `R_k`, con `γ(0) ∈ E` y `γ(1) ∉ E`
      let γ : ℝ → Fin n → ℝ := fun t i => (1 - t) * p i + t * q i
      let S : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ E }
      have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by
        have hγ0 : γ 0 = p := funext fun i => by simp [γ]
        rwa [hγ0]⟩
      have hSba : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
      let tstar : ℝ := sSup S
      have htstar01 : tstar ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_csSup hSba h0S, csSup_le ⟨0, h0S⟩ (fun _ ht => ht.1.2)⟩
      let z : Fin n → ℝ := γ tstar
      have hzR : z ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => by
        have hp := hpR i; have hq := hqR i
        have h0 := htstar01.1; have h1 := htstar01.2
        dsimp only [z, γ]
        exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
      have hzBdy : z ∈ TINT_DEF_00009_boundary E := by
        intro r hr
        let D : ℝ := (∑ i : Fin n, |q i - p i|) + 1
        have hD : 0 < D := by
          have : 0 ≤ ∑ i : Fin n, |q i - p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          dsimp only [D]; linarith
        have hlip : ∀ t : ℝ, ∀ i : Fin n, |γ t i - z i| ≤ |t - tstar| * D := by
          intro t i
          have h1 : γ t i - z i = (t - tstar) * (q i - p i) := by dsimp only [z, γ]; ring
          rw [h1, abs_mul]
          have hle : |q i - p i| ≤ D := by
            have := Finset.single_le_sum (f := fun s => |q s - p s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            dsimp only [D]; linarith
          exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        constructor
        · obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
            (by have : 0 < r / (2 * D) := by positivity
                linarith : tstar - r / (2 * D) < sSup S)
          have ht_le : t ≤ tstar := le_csSup hSba htS
          refine ⟨γ t, fun i => ?_, htS.2⟩
          have habs : |t - tstar| < r / (2 * D) := by rw [abs_lt]; constructor <;> linarith
          have h1 := hlip t i
          have h2 : |t - tstar| * D < (r / (2 * D)) * D := mul_lt_mul_of_pos_right habs hD
          have h3 : (r / (2 * D)) * D = r / 2 := by field_simp
          linarith
        · by_cases ht1 : tstar = 1
          · refine ⟨q, fun i => ?_, hqEc⟩
            have hzq : z = q := funext fun i => by simp [z, γ, ht1]
            rw [hzq, sub_self, abs_zero]; exact hr
          · have hlt1 : tstar < 1 := lt_of_le_of_ne htstar01.2 ht1
            let t := min 1 (tstar + r / (2 * D))
            have ht_gt : tstar < t := lt_min hlt1 (by
              have hpos_d : 0 < r / (2 * D) := by positivity
              linarith)
            have ht_le1 : t ≤ 1 := min_le_left _ _
            have ht_notE : γ t ∉ E := fun hE => by
              have htS : t ∈ S := ⟨⟨le_trans htstar01.1 (le_of_lt ht_gt), ht_le1⟩, hE⟩
              linarith [le_csSup hSba htS]
            refine ⟨γ t, fun i => ?_, ht_notE⟩
            have habs : |t - tstar| ≤ r / (2 * D) := by
              rw [abs_of_pos (sub_pos.mpr ht_gt)]
              linarith [min_le_right (1 : ℝ) (tstar + r / (2 * D))]
            have h1 := hlip t i
            have h2 : |t - tstar| * D ≤ (r / (2 * D)) * D := mul_le_mul_of_nonneg_right habs (le_of_lt hD)
            have h3 : (r / (2 * D)) * D = r / 2 := by field_simp
            linarith
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov_Bdy hzBdy)
      refine ⟨j, fun i => ?_⟩
      have hw : (P i).width (k i) < η := lt_of_le_of_lt ((P i).width_le_mesh (k i)) (hP_mesh i)
      have hz_i := hzR i
      have hzj := hj i
      dsimp only [TINT_DEF_00008_subRect, TINT_DEF_00003_Partition.width, V] at hz_i hw ⊢
      exact ⟨by linarith [hz_i.2, hzj.1], by linarith [hz_i.1, hzj.2]⟩
    -- Agrupamos los `k ∈ F` según un índice `j : Fin m` que contiene a `R_k` dentro de `V j`
    have hm_pos_nat : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm1
    let pick : TINT_DEF_00008_SubIdx P → Fin m := fun k =>
      if h : k ∈ F then (hF_in_V k h).choose else ⟨0, hm_pos_nat⟩
    have hF_vol_le : ∑ k ∈ F, (TINT_DEF_00008_subRect P k).vol ≤ ∑ j : Fin m, (V j).vol := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun j _ => ?_
      let Sj : Finset (TINT_DEF_00008_SubIdx P) := F.filter (fun k => pick k = j)
      let Ci : ∀ i : Fin n, Finset (Fin (P i).n) :=
        fun i => Finset.univ.filter (fun r => (V j).lower i ≤ (P i).leftPt r ∧ (P i).rightPt r ≤ (V j).upper i)
      have hSj_sub : Sj ⊆ Fintype.piFinset Ci := by
        intro k hk
        rw [Fintype.mem_piFinset]
        have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
        have hpk : pick k = j := (Finset.mem_filter.mp hk).2
        have hspec := (hF_in_V k hkF).choose_spec
        have hEq : (hF_in_V k hkF).choose = j := by simpa [pick, dif_pos hkF] using hpk
        rw [hEq] at hspec
        intro i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec i⟩
      have h1 : ∑ k ∈ Sj, (TINT_DEF_00008_subRect P k).vol ≤
          ∑ k ∈ Fintype.piFinset Ci, (TINT_DEF_00008_subRect P k).vol :=
        Finset.sum_le_sum_of_subset_of_nonneg hSj_sub (fun k _ _ => le_of_lt (TINT_DEF_00008_subRect P k).vol_pos)
      have h2 : ∑ k ∈ Fintype.piFinset Ci, (TINT_DEF_00008_subRect P k).vol =
          ∏ i : Fin n, ∑ r ∈ Ci i, (P i).width r := by
        simp_rw [subRect_vol_eq]
        rw [Finset.prod_univ_sum (t := Ci) (f := fun i r => (P i).width r)]
      have h3 : ∏ i : Fin n, (∑ r ∈ Ci i, (P i).width r) ≤ (V j).vol := by
        refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun r _ => le_of_lt ((P i).width_pos r)) ?_
        intro i _
        exact sum_widths_contained_in_mr (P i) (le_of_lt ((V j).lt i)) (Ci i)
          (fun r hr => (Finset.mem_filter.mp hr).2)
      linarith
    refine ⟨P, ?_⟩
    have heq : TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator E) P -
        TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator E) P =
        ∑ k ∈ F, (TINT_DEF_00008_subRect P k).vol := by
      unfold TINT_DEF_00008_upperSum TINT_DEF_00008_lowerSum
      rw [← Finset.sum_sub_distrib]
      have hrew : ∀ k : TINT_DEF_00008_SubIdx P,
          TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k * (TINT_DEF_00008_subRect P k).vol -
          TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k * (TINT_DEF_00008_subRect P k).vol =
          (TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k -
           TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k) * (TINT_DEF_00008_subRect P k).vol :=
        fun _ => by ring
      simp_rw [hrew]
      rw [← Finset.sum_sdiff (Finset.subset_univ F)]
      have h0 : ∑ k ∈ Finset.univ \ F,
          (TINT_DEF_00008_subSup (TINT_DEF_00009_indicator E) P k -
           TINT_DEF_00008_subInf (TINT_DEF_00009_indicator E) P k) * (TINT_DEF_00008_subRect P k).vol = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hnotF : ¬ (((TINT_DEF_00008_subRect P k).toSet ∩ E).Nonempty ∧
                          ((TINT_DEF_00008_subRect P k).toSet ∩ Eᶜ).Nonempty) := by
            intro h; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [(hosc_ind P k).2 hnotF, zero_mul]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(hosc_ind P k).1 (Finset.mem_filter.mp hk).2, one_mul]
    linarith

/-! ### `TINT-CEX-00008` (§3.4.6): `([0, 1] ∩ ℚ)²` es acotado y numerable, pero no Jordan-medible -/

/-- Cuadrado unidad `[0, 1]² ⊂ ℝ²`. -/
def TINT_CEX_00008_unitSquare : TINT_DEF_00008_Rect 2 where
  lower _ := 0
  upper _ := 1
  lt _ := zero_lt_one

/-- Malla racional plana `E := ([0, 1] ∩ ℚ)² ⊂ [0, 1]²`. -/
def TINT_CEX_00008_ratSquare : Set (Fin 2 → ℝ) :=
  { x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 ∧ x i ∈ Set.range ((↑) : ℚ → ℝ) }

/-- `TINT-CEX-00008`: `E = ([0, 1] ∩ ℚ)²` es numerable y unión de singletons Jordan-medibles de
contenido `0`, pero para toda partición producto `P` de `[0, 1]²` se cumple `s(1_E, P) = 0` y
`S(1_E, P) = 1`, luego `underline = 0 < 1 = overline` y `E` no es Jordan-medible. -/
theorem TINT_CEX_00008_ratSquare_not_jordanMeasurable :
    TINT_CEX_00008_ratSquare.Countable ∧
    (∀ p ∈ TINT_CEX_00008_unitSquare.toSet,
      TINT_DEF_00009_JordanMeasurable ({p} : Set (Fin 2 → ℝ)) ∧
      TINT_DEF_00009_jordanContent TINT_CEX_00008_unitSquare {p} = 0) ∧
    (∀ P : TINT_DEF_00008_ProdPartition TINT_CEX_00008_unitSquare,
      TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P = 0 ∧
      TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P = 1) ∧
    TINT_DEF_00008_lowerIntegral TINT_CEX_00008_unitSquare (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) = 0 ∧
    TINT_DEF_00008_upperIntegral TINT_CEX_00008_unitSquare (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) = 1 ∧
    ¬ TINT_DEF_00009_JordanMeasurable TINT_CEX_00008_ratSquare := by
  have hQvol : TINT_CEX_00008_unitSquare.vol = 1 := by
    simp [TINT_CEX_00008_unitSquare, TINT_DEF_00008_Rect.vol]
  -- 1. Numerabilidad de `([0, 1] ∩ ℚ)²`
  have hcount : TINT_CEX_00008_ratSquare.Countable := by
    let f : ℚ × ℚ → (Fin 2 → ℝ) := fun q => ![(q.1 : ℝ), (q.2 : ℝ)]
    have hsub : TINT_CEX_00008_ratSquare ⊆ Set.range f := by
      intro x hx
      obtain ⟨q0, hq0⟩ := (hx 0).2
      obtain ⟨q1, hq1⟩ := (hx 1).2
      refine ⟨(q0, q1), funext fun i => ?_⟩
      fin_cases i
      · simpa [f] using hq0
      · simpa [f] using hq1
    exact (Set.countable_range f).mono hsub
  -- 2. Cada singleton `{p}` en `[0, 1]²` es Jordan-medible con contenido `0`
  have hsing : ∀ p ∈ TINT_CEX_00008_unitSquare.toSet,
      TINT_DEF_00009_JordanMeasurable ({p} : Set (Fin 2 → ℝ)) ∧
      TINT_DEF_00009_jordanContent TINT_CEX_00008_unitSquare {p} = 0 := by
    intro p hp
    have hsub : ({p} : Set (Fin 2 → ℝ)) ⊆ TINT_CEX_00008_unitSquare.toSet := Set.singleton_subset_iff.mpr hp
    have hBdy_p : TINT_DEF_00009_HasContentZeroN (TINT_DEF_00009_boundary ({p} : Set (Fin 2 → ℝ))) := by
      intro ε hε
      let δ : ℝ := min 1 (ε / 4)
      have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
      let U0 : TINT_DEF_00008_Rect 2 :=
        { lower := fun i => p i - δ / 2
          upper := fun i => p i + δ / 2
          lt := fun i => by linarith }
      refine ⟨1, fun _ => U0, le_rfl, ?_, ?_⟩
      · intro x hx
        have hxp : x = p := by
          by_contra hne
          have hne_i : ∃ i : Fin 2, x i ≠ p i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨i, hi⟩ := hne_i
          obtain ⟨y, hyB, hyP⟩ := (hx (|x i - p i|) (abs_pos.mpr (sub_ne_zero.mpr hi))).1
          have hEq : y = p := Set.mem_singleton_iff.mp hyP
          subst hEq
          have := hyB i
          rw [abs_sub_comm] at this
          linarith
        subst hxp
        exact Set.mem_iUnion.mpr ⟨0, fun i => ⟨by dsimp [U0]; linarith, by dsimp [U0]; linarith⟩⟩
      · have hvol : U0.vol = δ ^ 2 := by
          dsimp only [U0, TINT_DEF_00008_Rect.vol]
          rw [Fin.prod_univ_two]
          ring
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hvol]
        have h1 : δ ^ 2 ≤ δ := by nlinarith [min_le_left (1 : ℝ) (ε / 4)]
        have h2 : δ ≤ ε / 4 := min_le_right _ _
        linarith
    have hJM : TINT_DEF_00009_JordanMeasurable ({p} : Set (Fin 2 → ℝ)) :=
      (TINT_THM_00015_jordanMeasurable_iff_boundary_contentZero (by norm_num) ⟨TINT_CEX_00008_unitSquare, hsub⟩).mpr hBdy_p
    refine ⟨hJM, ?_⟩
    have hlow0 : ∀ P : TINT_DEF_00008_ProdPartition TINT_CEX_00008_unitSquare,
        TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator {p}) P = 0 := by
      intro P
      refine Finset.sum_eq_zero fun k _ => ?_
      have hinf0 : TINT_DEF_00008_subInf (TINT_DEF_00009_indicator {p}) P k = 0 := by
        have hne := (TINT_DEF_00008_subRect P k).toSet_nonempty
        have hbb : BddBelow (TINT_DEF_00009_indicator {p} '' (TINT_DEF_00008_subRect P k).toSet) :=
          ⟨0, by rintro _ ⟨x, _, rfl⟩; dsimp [TINT_DEF_00009_indicator]; split_ifs <;> norm_num⟩
        apply le_antisymm
        · -- Dos puntos distintos en `R_k`, luego alguno difiere de `p`
          let x1 : Fin 2 → ℝ := (TINT_DEF_00008_subRect P k).lower
          let x2 : Fin 2 → ℝ := (TINT_DEF_00008_subRect P k).upper
          have hx1 : x1 ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => ⟨le_rfl, le_of_lt ((TINT_DEF_00008_subRect P k).lt i)⟩
          have hx2 : x2 ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => ⟨le_of_lt ((TINT_DEF_00008_subRect P k).lt i), le_rfl⟩
          have hne12 : x1 ≠ x2 := fun h => by
            have := congrFun h 0; linarith [(TINT_DEF_00008_subRect P k).lt 0]
          by_cases h1 : x1 = p
          · have h2 : x2 ≠ p := fun h => hne12 (h1.trans h.symm)
            have hle := csInf_le hbb ⟨x2, hx2, rfl⟩
            simpa [TINT_DEF_00008_subInf, TINT_DEF_00009_indicator, h2] using hle
          · have hle := csInf_le hbb ⟨x1, hx1, rfl⟩
            simpa [TINT_DEF_00008_subInf, TINT_DEF_00009_indicator, h1] using hle
        · refine le_csInf (hne.image _) ?_
          rintro _ ⟨x, _, rfl⟩; dsimp [TINT_DEF_00009_indicator]; split_ifs <;> norm_num
      rw [hinf0, zero_mul]
    unfold TINT_DEF_00009_jordanContent TINT_DEF_00008_integral TINT_DEF_00008_lowerIntegral
    have hrg : Set.range (TINT_DEF_00008_lowerSum (Q := TINT_CEX_00008_unitSquare) (TINT_DEF_00009_indicator {p})) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨P, rfl⟩; exact hlow0 P, by rintro rfl; exact ⟨defaultProdPartition _, hlow0 _⟩⟩
    rw [hrg, csSup_singleton]
  -- 3. Para toda `P` de `[0, 1]²`, `s(1_E, P) = 0` y `S(1_E, P) = 1`
  have hsums : ∀ P : TINT_DEF_00008_ProdPartition TINT_CEX_00008_unitSquare,
      TINT_DEF_00008_lowerSum (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P = 0 ∧
      TINT_DEF_00008_upperSum (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P = 1 := by
    intro P
    have hsub_vals : ∀ k : TINT_DEF_00008_SubIdx P,
        TINT_DEF_00008_subInf (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P k = 0 ∧
        TINT_DEF_00008_subSup (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P k = 1 := by
      intro k
      have hne := (TINT_DEF_00008_subRect P k).toSet_nonempty
      have hba : BddAbove (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨1, by rintro _ ⟨x, _, rfl⟩; dsimp [TINT_DEF_00009_indicator]; split_ifs <;> norm_num⟩
      have hbb : BddBelow (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare '' (TINT_DEF_00008_subRect P k).toSet) :=
        ⟨0, by rintro _ ⟨x, _, rfl⟩; dsimp [TINT_DEF_00009_indicator]; split_ifs <;> norm_num⟩
      -- Punto racional en `R_k ∩ E`
      obtain ⟨q0, hq0l, hq0r⟩ := exists_rat_btwn ((TINT_DEF_00008_subRect P k).lt 0)
      obtain ⟨q1, hq1l, hq1r⟩ := exists_rat_btwn ((TINT_DEF_00008_subRect P k).lt 1)
      let qpt : Fin 2 → ℝ := ![(q0 : ℝ), (q1 : ℝ)]
      have hqpt_R : qpt ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => by
        fin_cases i
        · exact ⟨le_of_lt hq0l, le_of_lt hq0r⟩
        · exact ⟨le_of_lt hq1l, le_of_lt hq1r⟩
      have hqpt_E : qpt ∈ TINT_CEX_00008_ratSquare := fun i => by
        refine ⟨subRect_subset P k hqpt_R i, ?_⟩
        fin_cases i
        · exact ⟨q0, rfl⟩
        · exact ⟨q1, rfl⟩
      -- Punto irracional en `R_k \ E`
      obtain ⟨w0, hw0_irr, hw0l, hw0r⟩ := exists_irrational_btwn ((TINT_DEF_00008_subRect P k).lt 0)
      let wpt : Fin 2 → ℝ := ![w0, (TINT_DEF_00008_subRect P k).lower 1]
      have hwpt_R : wpt ∈ (TINT_DEF_00008_subRect P k).toSet := fun i => by
        fin_cases i
        · exact ⟨le_of_lt hw0l, le_of_lt hw0r⟩
        · exact ⟨le_rfl, le_of_lt ((TINT_DEF_00008_subRect P k).lt 1)⟩
      have hwpt_notE : wpt ∉ TINT_CEX_00008_ratSquare := fun hE => by
        obtain ⟨q, hq⟩ := (hE 0).2
        exact hw0_irr ⟨q, hq⟩
      constructor
      · apply le_antisymm
        · have hle := csInf_le hbb ⟨wpt, hwpt_R, rfl⟩
          simpa [TINT_DEF_00008_subInf, TINT_DEF_00009_indicator, hwpt_notE] using hle
        · refine le_csInf (hne.image _) ?_
          rintro _ ⟨x, _, rfl⟩; dsimp [TINT_DEF_00009_indicator]; split_ifs <;> norm_num
      · apply le_antisymm
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, _, rfl⟩; dsimp [TINT_DEF_00009_indicator]; split_ifs <;> norm_num
        · have hge := le_csSup hba ⟨qpt, hqpt_R, rfl⟩
          simpa [TINT_DEF_00008_subSup, TINT_DEF_00009_indicator, hqpt_E] using hge
    constructor
    · exact Finset.sum_eq_zero fun k _ => by rw [(hsub_vals k).1, zero_mul]
    · unfold TINT_DEF_00008_upperSum
      calc ∑ k : TINT_DEF_00008_SubIdx P,
            TINT_DEF_00008_subSup (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) P k * (TINT_DEF_00008_subRect P k).vol
          = ∑ k : TINT_DEF_00008_SubIdx P, (TINT_DEF_00008_subRect P k).vol :=
            Finset.sum_congr rfl fun k _ => by rw [(hsub_vals k).2, one_mul]
        _ = 1 := by rw [TINT_PRO_00016_vol_decomp P, hQvol]
  have hlowI : TINT_DEF_00008_lowerIntegral TINT_CEX_00008_unitSquare (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) = 0 := by
    unfold TINT_DEF_00008_lowerIntegral
    have hrg : Set.range (TINT_DEF_00008_lowerSum (Q := TINT_CEX_00008_unitSquare)
        (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare)) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨P, rfl⟩; exact (hsums P).1, by rintro rfl; exact ⟨defaultProdPartition _, (hsums _).1⟩⟩
    rw [hrg, csSup_singleton]
  have hupI : TINT_DEF_00008_upperIntegral TINT_CEX_00008_unitSquare (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare) = 1 := by
    unfold TINT_DEF_00008_upperIntegral
    have hrg : Set.range (TINT_DEF_00008_upperSum (Q := TINT_CEX_00008_unitSquare)
        (TINT_DEF_00009_indicator TINT_CEX_00008_ratSquare)) = {1} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨P, rfl⟩; exact (hsums P).2, by rintro rfl; exact ⟨defaultProdPartition _, (hsums _).2⟩⟩
    rw [hrg, csInf_singleton]
  have hnotJM : ¬ TINT_DEF_00009_JordanMeasurable TINT_CEX_00008_ratSquare := by
    rintro ⟨Q', hEQ', hR'⟩
    have hEQ0 : TINT_CEX_00008_ratSquare ⊆ TINT_CEX_00008_unitSquare.toSet := fun x hx i => (hx i).1
    rw [indicator_eq_extZero] at hR'
    have hR0 := (TINT_THM_00015_enclosing_independent hEQ' hEQ0 zero_le_one (fun _ _ => by simp)).1.mp hR'
    rw [← indicator_eq_extZero] at hR0
    have heq := hR0.2
    linarith [hlowI, hupI]
  exact ⟨hcount, hsing, hsums, hlowI, hupI, hnotJM⟩

end TratadoIntegracion.Chapter3.MultipleRiemann
