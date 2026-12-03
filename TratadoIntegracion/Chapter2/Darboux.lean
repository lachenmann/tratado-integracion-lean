import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import TratadoIntegracion.Chapter2.Partitions

/-!
# Capítulo 2 (§§2.3.1–2.3.5) — Sumas de Darboux, integrales inferior y superior, y criterio de Darboux

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cinco
resultados fundamentales del edificio de Darboux en el *Tratado de integración*
(`TINT-C02 v1.0.0`):

- `TINT-DEF-00004` (`Definición 2.3.1`): extremos locales `m_k(f, P)`, `M_k(f, P)`
  y sumas inferior y superior de Darboux `s(f, P)`, `S(f, P)`;
- `TINT-PRO-00009` (`Proposición 2.3.2`): encierro `m(b-a) ≤ s(f, P) ≤ R(f, P, ξ) ≤ S(f, P) ≤ M(b-a)`,
  monotonía por refinamiento `P ≼ P'` y separación global `s(f, P₁) ≤ S(f, P₂)`;
- `TINT-DEF-00005` (`Definición 2.3.3`): integrales inferior y superior de Darboux,
  desigualdad estructural `∫_inf ≤ ∫_sup` e integrabilidad según Darboux;
- `TINT-NOT-00002` (`Notación 2.3.4`): espacio `ℛ([a, b])` e integral definida;
- `TINT-THM-00006` (`Teorema 2.3.5`): criterio de integrabilidad de Darboux
  (`f ∈ ℛ([a, b]) ↔ ∀ ε > 0, ∃ P, S(f, P) - s(f, P) < ε`).
-/

namespace TratadoIntegracion.Chapter2.Darboux

open TratadoIntegracion.Chapter2.Partitions

/-! ## `TINT-DEF-00004` — Definición 2.3.1: Sumas inferiores y superiores de Darboux -/

/-- `TINT-DEF-00004` — Ínfimo local `m_k(f, P) := inf_{x ∈ [x_{k-1}, x_k]} f(x)`. -/
noncomputable def TINT_DEF_00004_subInf {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) : ℝ :=
  sInf (f '' Set.Icc (P.leftPt k) (P.rightPt k))

/-- `TINT-DEF-00004` — Supremo local `M_k(f, P) := sup_{x ∈ [x_{k-1}, x_k]} f(x)`. -/
noncomputable def TINT_DEF_00004_subSup {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) : ℝ :=
  sSup (f '' Set.Icc (P.leftPt k) (P.rightPt k))

/-- `TINT-DEF-00004` (Definición 2.3.1 — Suma inferior de Darboux `s(f, P)`). -/
noncomputable def TINT_DEF_00004_lowerSum {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) : ℝ :=
  ∑ k : Fin P.n, TINT_DEF_00004_subInf f P k * P.width k

/-- `TINT-DEF-00004` (Definición 2.3.1 — Suma superior de Darboux `S(f, P)`). -/
noncomputable def TINT_DEF_00004_upperSum {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) : ℝ :=
  ∑ k : Fin P.n, TINT_DEF_00004_subSup f P k * P.width k

/-! ## Lemas auxiliares de imágenes sobre subintervalos -/

private lemma image_subinterval_nonempty {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    (f '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
  ⟨f (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩

private lemma image_subinterval_bddBelow {a b : ℝ} {hab : a < b}
    {f : ℝ → ℝ} {m M : ℝ} (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M)
    (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    BddBelow (f '' Set.Icc (P.leftPt k) (P.rightPt k)) := by
  refine ⟨m, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (hbd x (P.subinterval_subset_Icc k hx)).1

private lemma image_subinterval_bddAbove {a b : ℝ} {hab : a < b}
    {f : ℝ → ℝ} {m M : ℝ} (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M)
    (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    BddAbove (f '' Set.Icc (P.leftPt k) (P.rightPt k)) := by
  refine ⟨M, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (hbd x (P.subinterval_subset_Icc k hx)).2

/-! ## `TINT-PRO-00009` — Proposición 2.3.2: Monotonía de sumas de Darboux y separación global -/

/-- `TINT-PRO-00009` Parte (1) — Encierro de toda suma etiquetada de Cauchy–Riemann entre
las sumas inferior y superior de Darboux y entre las cotas globales `m(b-a)` y `M(b-a)`. -/
theorem TINT_PRO_00009_darboux_bounds
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M)
    (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P) :
    m * (b - a) ≤ TINT_DEF_00004_lowerSum f P ∧
    TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00003_riemannSum f P ξ ∧
    TINT_DEF_00003_riemannSum f P ξ ≤ TINT_DEF_00004_upperSum f P ∧
    TINT_DEF_00004_upperSum f P ≤ M * (b - a) := by
  have h1 : ∀ k : Fin P.n, m ≤ TINT_DEF_00004_subInf f P k := by
    intro k
    refine le_csInf (image_subinterval_nonempty f P k) ?_
    rintro y ⟨x, hx, rfl⟩
    exact (hbd x (P.subinterval_subset_Icc k hx)).1
  have h2 : ∀ k : Fin P.n, TINT_DEF_00004_subInf f P k ≤ f (ξ.ξ k) := by
    intro k
    exact csInf_le (image_subinterval_bddBelow hbd P k) ⟨ξ.ξ k, ξ.mem_sub k, rfl⟩
  have h3 : ∀ k : Fin P.n, f (ξ.ξ k) ≤ TINT_DEF_00004_subSup f P k := by
    intro k
    exact le_csSup (image_subinterval_bddAbove hbd P k) ⟨ξ.ξ k, ξ.mem_sub k, rfl⟩
  have h4 : ∀ k : Fin P.n, TINT_DEF_00004_subSup f P k ≤ M := by
    intro k
    refine csSup_le (image_subinterval_nonempty f P k) ?_
    rintro y ⟨x, hx, rfl⟩
    exact (hbd x (P.subinterval_subset_Icc k hx)).2
  have hsum_w := TINT_LEM_00003_sum_widths P
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : ∑ k : Fin P.n, m * P.width k ≤ ∑ k : Fin P.n, TINT_DEF_00004_subInf f P k * P.width k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (h1 k) (le_of_lt (P.width_pos k)))
    rw [← Finset.mul_sum, hsum_w] at hle
    exact hle
  · exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (h2 k) (le_of_lt (P.width_pos k)))
  · exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (h3 k) (le_of_lt (P.width_pos k)))
  · have hle : ∑ k : Fin P.n, TINT_DEF_00004_subSup f P k * P.width k ≤ ∑ k : Fin P.n, M * P.width k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (h4 k) (le_of_lt (P.width_pos k)))
    rw [← Finset.mul_sum, hsum_w] at hle
    exact hle

/-- `TINT-PRO-00009` Parte (2) — Monotonía por refinamiento: si `P ≼ P'`, entonces
`s(f, P) ≤ s(f, P') ≤ S(f, P') ≤ S(f, P)`. -/
theorem TINT_PRO_00009_refinement_mono
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M)
    {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P') :
    TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00004_lowerSum f P' ∧
    TINT_DEF_00004_lowerSum f P' ≤ TINT_DEF_00004_upperSum f P' ∧
    TINT_DEF_00004_upperSum f P' ≤ TINT_DEF_00004_upperSum f P := by
  have hsub_img : ∀ j : Fin P'.n,
      f '' Set.Icc (P'.leftPt j) (P'.rightPt j) ⊆
        f '' Set.Icc (P.leftPt (TINT_LEM_00003_coverIdx hRef j))
          (P.rightPt (TINT_LEM_00003_coverIdx hRef j)) := by
    intro j
    have hspec := TINT_LEM_00003_coverIdx_spec hRef j
    exact Set.image_mono (Set.Icc_subset_Icc hspec.1 hspec.2)
  have hlow : TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00004_lowerSum f P' := by
    unfold TINT_DEF_00004_lowerSum
    rw [TINT_LEM_00003_sum_regroup hRef (fun i => TINT_DEF_00004_subInf f P i)]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hinf_le : TINT_DEF_00004_subInf f P (TINT_LEM_00003_coverIdx hRef j) ≤
        TINT_DEF_00004_subInf f P' j :=
      csInf_le_csInf (image_subinterval_bddBelow hbd P _)
        (image_subinterval_nonempty f P' j) (hsub_img j)
    exact mul_le_mul_of_nonneg_right hinf_le (le_of_lt (P'.width_pos j))
  have hmid : TINT_DEF_00004_lowerSum f P' ≤ TINT_DEF_00004_upperSum f P' := by
    have hb := TINT_PRO_00009_darboux_bounds hbd P' (TINT_DEF_00003_leftTag P')
    exact le_trans hb.2.1 hb.2.2.1
  have hup : TINT_DEF_00004_upperSum f P' ≤ TINT_DEF_00004_upperSum f P := by
    unfold TINT_DEF_00004_upperSum
    rw [TINT_LEM_00003_sum_regroup hRef (fun i => TINT_DEF_00004_subSup f P i)]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hsup_le : TINT_DEF_00004_subSup f P' j ≤
        TINT_DEF_00004_subSup f P (TINT_LEM_00003_coverIdx hRef j) :=
      csSup_le_csSup (image_subinterval_bddAbove hbd P _)
        (image_subinterval_nonempty f P' j) (hsub_img j)
    exact mul_le_mul_of_nonneg_right hsup_le (le_of_lt (P'.width_pos j))
  exact ⟨hlow, hmid, hup⟩

/-- `TINT-PRO-00009` Parte (3) — Separación global de todas las sumas de Darboux:
`s(f, P₁) ≤ S(f, P₂)` para cualesquiera dos particiones `P₁, P₂ ∈ 𝒫[a, b]`. -/
theorem TINT_PRO_00009_lower_le_upper
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M)
    (P₁ P₂ : TINT_DEF_00003_Partition a b hab) :
    TINT_DEF_00004_lowerSum f P₁ ≤ TINT_DEF_00004_upperSum f P₂ := by
  let Pstar := TINT_LEM_00003_commonRefinement P₁ P₂
  have hRef1 : P₁.Refines Pstar := Finset.subset_union_left
  have hRef2 : P₂.Refines Pstar := Finset.subset_union_right
  have h1 := TINT_PRO_00009_refinement_mono hbd hRef1
  have h2 := TINT_PRO_00009_refinement_mono hbd hRef2
  exact le_trans h1.1 (le_trans h1.2.1 h2.2.2)

/-! ## `TINT-DEF-00005` — Definición 2.3.3: Integrales inferior y superior e integrabilidad -/

/-- `TINT-DEF-00005` — Integral inferior de Darboux `sup_{P ∈ 𝒫[a, b]} s(f, P)`. -/
noncomputable def TINT_DEF_00005_lowerIntegral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range (fun P : TINT_DEF_00003_Partition a b hab => TINT_DEF_00004_lowerSum f P))

/-- `TINT-DEF-00005` — Integral superior de Darboux `inf_{P ∈ 𝒫[a, b]} S(f, P)`. -/
noncomputable def TINT_DEF_00005_upperIntegral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) : ℝ :=
  sInf (Set.range (fun P : TINT_DEF_00003_Partition a b hab => TINT_DEF_00004_upperSum f P))

private lemma range_lowerSum_nonempty {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (Set.range (fun P : TINT_DEF_00003_Partition a b hab => TINT_DEF_00004_lowerSum f P)).Nonempty :=
  ⟨TINT_DEF_00004_lowerSum f (TINT_LEM_00003_equidistant hab 1 le_rfl),
    TINT_LEM_00003_equidistant hab 1 le_rfl, rfl⟩

private lemma range_upperSum_nonempty {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    (Set.range (fun P : TINT_DEF_00003_Partition a b hab => TINT_DEF_00004_upperSum f P)).Nonempty :=
  ⟨TINT_DEF_00004_upperSum f (TINT_LEM_00003_equidistant hab 1 le_rfl),
    TINT_LEM_00003_equidistant hab 1 le_rfl, rfl⟩

private lemma range_lowerSum_bddAbove {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    BddAbove (Set.range (fun P : TINT_DEF_00003_Partition a b hab => TINT_DEF_00004_lowerSum f P)) := by
  refine ⟨M * (b - a), ?_⟩
  rintro _ ⟨P, rfl⟩
  have hb := TINT_PRO_00009_darboux_bounds hbd P (TINT_DEF_00003_leftTag P)
  exact le_trans hb.2.1 (le_trans hb.2.2.1 hb.2.2.2)

private lemma range_upperSum_bddBelow {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    BddBelow (Set.range (fun P : TINT_DEF_00003_Partition a b hab => TINT_DEF_00004_upperSum f P)) := by
  refine ⟨m * (b - a), ?_⟩
  rintro _ ⟨P, rfl⟩
  have hb := TINT_PRO_00009_darboux_bounds hbd P (TINT_DEF_00003_leftTag P)
  exact le_trans hb.1 (le_trans hb.2.1 hb.2.2.1)

/-- `TINT-DEF-00005` — Encierro y desigualdad estructural `s(f, P) ≤ ∫_inf ≤ ∫_sup ≤ S(f, P)`. -/
theorem TINT_DEF_00005_lower_le_upper
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    (∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00005_lowerIntegral hab f) ∧
    (∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00005_upperIntegral hab f ≤ TINT_DEF_00004_upperSum f P) ∧
    TINT_DEF_00005_lowerIntegral hab f ≤ TINT_DEF_00005_upperIntegral hab f := by
  have h1 : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00005_lowerIntegral hab f := fun P =>
    le_csSup (range_lowerSum_bddAbove hab hbd) ⟨P, rfl⟩
  have h2 : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00005_upperIntegral hab f ≤ TINT_DEF_00004_upperSum f P := fun P =>
    csInf_le (range_upperSum_bddBelow hab hbd) ⟨P, rfl⟩
  have h3 : TINT_DEF_00005_lowerIntegral hab f ≤ TINT_DEF_00005_upperIntegral hab f := by
    refine le_csInf (range_upperSum_nonempty hab f) ?_
    rintro _ ⟨P₂, rfl⟩
    refine csSup_le (range_lowerSum_nonempty hab f) ?_
    rintro _ ⟨P₁, rfl⟩
    exact TINT_PRO_00009_lower_le_upper hbd P₁ P₂
  exact ⟨h1, h2, h3⟩

/-- `TINT-DEF-00005` (Definición 2.3.3 — Integrabilidad según Darboux sobre `[a, b]`). -/
def TINT_DEF_00005_DarbouxIntegrable {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) : Prop :=
  (∃ m M : ℝ, ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) ∧
  TINT_DEF_00005_lowerIntegral hab f = TINT_DEF_00005_upperIntegral hab f

/-! ## `TINT-NOT-00002` — Notación 2.3.4: Espacio `ℛ([a, b])` e integral definida -/

/-- `TINT-NOT-00002` (Notación 2.3.4 — Espacio `ℛ([a, b])` de funciones integrables). -/
def TINT_NOT_00002_RiemannSet {a b : ℝ} (hab : a < b) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | TINT_DEF_00005_DarbouxIntegrable hab f}

/-- `TINT-NOT-00002` (Notación 2.3.4 — Integral definida `∫_a^b f` como valor común
de las integrales inferior y superior de Darboux). -/
noncomputable def TINT_NOT_00002_integral {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) : ℝ :=
  TINT_DEF_00005_lowerIntegral hab f

lemma TINT_NOT_00002_integral_eq_upper {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    TINT_NOT_00002_integral hab f = TINT_DEF_00005_upperIntegral hab f :=
  hf.2

/-! ## `TINT-THM-00006` — Teorema 2.3.5: Criterio de integrabilidad de Darboux -/

/-- `TINT-THM-00006` (Teorema 2.3.5 — Criterio de integrabilidad de Darboux):
para toda función acotada `f` sobre `[a, b]`, `f ∈ ℛ([a, b])` si y sólo si para todo
`ε > 0` existe una partición `P ∈ 𝒫[a, b]` tal que `S(f, P) - s(f, P) < ε`. -/
theorem TINT_THM_00006_darboux_criterion
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {m M : ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    f ∈ TINT_NOT_00002_RiemannSet hab ↔
      ∀ ε > 0, ∃ P : TINT_DEF_00003_Partition a b hab,
        TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P < ε := by
  constructor
  · intro hf ε hε
    have heq : TINT_DEF_00005_lowerIntegral hab f = TINT_DEF_00005_upperIntegral hab f := hf.2
    set I := TINT_DEF_00005_lowerIntegral hab f
    have hlt_low : I - ε / 2 < TINT_DEF_00005_lowerIntegral hab f := by linarith
    obtain ⟨_, ⟨P₁, rfl⟩, hP₁⟩ := exists_lt_of_lt_csSup (range_lowerSum_nonempty hab f) hlt_low
    have hlt_up : TINT_DEF_00005_upperIntegral hab f < I + ε / 2 := by rw [← heq]; linarith
    obtain ⟨_, ⟨P₂, rfl⟩, hP₂⟩ := exists_lt_of_csInf_lt (range_upperSum_nonempty hab f) hlt_up
    let Pstar := TINT_LEM_00003_commonRefinement P₁ P₂
    have hRef1 : P₁.Refines Pstar := Finset.subset_union_left
    have hRef2 : P₂.Refines Pstar := Finset.subset_union_right
    have h1 := TINT_PRO_00009_refinement_mono hbd hRef1
    have h2 := TINT_PRO_00009_refinement_mono hbd hRef2
    refine ⟨Pstar, ?_⟩
    linarith [hP₁, hP₂, h1.1, h2.2.2]
  · intro hcrit
    refine ⟨⟨m, M, hbd⟩, ?_⟩
    have hord := TINT_DEF_00005_lower_le_upper hab hbd
    by_contra hne
    have hlt : TINT_DEF_00005_lowerIntegral hab f < TINT_DEF_00005_upperIntegral hab f :=
      lt_of_le_of_ne hord.2.2 hne
    have hε : 0 < TINT_DEF_00005_upperIntegral hab f - TINT_DEF_00005_lowerIntegral hab f :=
      sub_pos.mpr hlt
    obtain ⟨P, hP⟩ := hcrit _ hε
    have hlow := hord.1 P
    have hup := hord.2.1 P
    linarith

end TratadoIntegracion.Chapter2.Darboux
