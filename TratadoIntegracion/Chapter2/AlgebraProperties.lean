import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter1.Exhaustion
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv

/-!
# Capítulo 2 (§2.4) — Primeras clases integrables, propiedades estructurales e integral orientada

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cinco
resultados de la Sección 2.4 del *Tratado de integración* (`TINT-C02 v1.0.0`):

- `TINT-THM-00008` (`Teorema 2.4.1`): integrabilidad de toda función continua en
  `[a, b]` (coincidiendo con la integral de Cauchy de `TINT-THM-00005`) y de toda
  función monótona (no decreciente o no creciente) en `[a, b]`;
- `TINT-PRO-00010` (`Proposición 2.4.2`): linealidad, monotonía, acotación,
  valor absoluto y desigualdad triangular, producto e invariancia por modificación
  en un conjunto finito de puntos;
- `TINT-PRO-00011` (`Proposición 2.4.3`): aditividad por intervalos
  (`a < c < b → f ∈ ℛ([a, b]) ↔ f ∈ ℛ([a, c]) ∧ f ∈ ℛ([c, b])` con
  `∫_a^b f = ∫_a^c f + ∫_c^b f`);
- `TINT-CNV-00001` (`Convención 2.4.4`): integral orientada (`∫_u^u f = 0`,
  `∫_u^v f = -∫_v^u f`);
- `TINT-COR-00003` (`Corolario 2.4.5`): aditividad orientada para cualquier orden
  de tres puntos `u, v, w ∈ [a, b]` y realización de
  `TINT_DEF_00001_AdditiveAreaFamily` sobre `ℛ([a, b])`.
-/

namespace TratadoIntegracion.Chapter2.AlgebraProperties

open TratadoIntegracion.Chapter1.Exhaustion
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv

/-! ## Lemas auxiliares locales -/

private lemma sum_Ico_sub_fun (g : ℕ → ℝ) :
    ∀ p q : ℕ, p ≤ q → ∑ m ∈ Finset.Ico p q, (g (m + 1) - g m) = g q - g p := by
  intro p q hpq
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; simp
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · simp
    · have hle : p ≤ q := by omega
      rw [Finset.sum_Ico_succ_top hle, ih hle]; ring

private lemma telescope_partition_fn {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (f : ℝ → ℝ) :
    (∑ k : Fin P.n, (f (P.rightPt k) - f (P.leftPt k))) = f b - f a := by
  let g : ℕ → ℝ := fun m => if h : m < P.n + 1 then f (P.pts ⟨m, h⟩) else f b
  have hsum : (∑ k : Fin P.n, (f (P.rightPt k) - f (P.leftPt k))) =
      ∑ m ∈ Finset.Ico 0 P.n, (g (m + 1) - g m) := by
    refine Finset.sum_nbij (fun k : Fin P.n => k.val) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_Ico]; exact ⟨Nat.zero_le _, k.isLt⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro k _
      dsimp only [TINT_DEF_00003_Partition.rightPt, TINT_DEF_00003_Partition.leftPt, g]
      rw [dif_pos (by omega : k.val + 1 < P.n + 1), dif_pos (by omega : k.val < P.n + 1)]
      rfl
  rw [hsum, sum_Ico_sub_fun g 0 P.n (Nat.zero_le _)]
  dsimp only [g]
  rw [dif_pos (Nat.lt_succ_self P.n), dif_pos (Nat.succ_pos P.n)]
  have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
  have hzero : (⟨0, Nat.succ_pos P.n⟩ : Fin (P.n + 1)) = 0 := rfl
  rw [hlast, hzero, P.pts_last, P.pts_zero]

/-! ## `TINT-THM-00008` — Teorema 2.4.1: Integrabilidad de funciones continuas y monótonas -/

/-- `TINT-THM-00008` Parte (1) — Toda función continua en `[a, b]` es Riemann-integrable
y su integral de Darboux coincide con la integral de Cauchy de `TINT-THM-00005`. -/
theorem TINT_THM_00008_continuous_integrable
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    f ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab f = TINT_THM_00005_cauchyIntegral hab f hf :=
  (TINT_THM_00007_darboux_iff_riemann hab f (TINT_THM_00005_cauchyIntegral hab f hf)).mpr
    (TINT_THM_00005_cauchyIntegral_spec hab hf)

/-- `TINT-THM-00008` Parte (2a) — Toda función monótona no decreciente en `[a, b]`
es acotada y pertenece a `ℛ([a, b])`. -/
theorem TINT_THM_00008_monotone_integrable
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc a b)) :
    f ∈ TINT_NOT_00002_RiemannSet hab := by
  have hbd : ∀ x ∈ Set.Icc a b, f a ≤ f x ∧ f x ≤ f b := fun x hx =>
    ⟨hf ⟨le_rfl, le_of_lt hab⟩ hx hx.1, hf hx ⟨le_of_lt hab, le_rfl⟩ hx.2⟩
  rw [TINT_THM_00006_darboux_criterion hab hbd]
  intro ε hε
  have hfab : 0 ≤ f b - f a := sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))
  have hδ : 0 < ε / (f b - f a + 1) := by positivity
  obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt hab hδ
  let E := TINT_LEM_00003_equidistant hab n hn
  have hEw := (TINT_LEM_00003_equidistant_mesh hab n hn).2.1
  have hEm := (TINT_LEM_00003_equidistant_mesh hab n hn).2.2
  refine ⟨E, ?_⟩
  have hsubInf_eq : ∀ k : Fin E.n, TINT_DEF_00004_subInf f E k = f (E.leftPt k) := by
    intro k
    have hL_Icc : E.leftPt k ∈ Set.Icc a b :=
      E.subinterval_subset_Icc k ⟨le_rfl, le_of_lt (E.leftPt_lt_rightPt k)⟩
    apply le_antisymm
    · refine csInf_le ⟨f a, ?_⟩ ⟨E.leftPt k, ⟨le_rfl, le_of_lt (E.leftPt_lt_rightPt k)⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩; exact (hbd x (E.subinterval_subset_Icc k hx)).1
    · refine le_csInf ⟨f (E.leftPt k), E.leftPt k, ⟨le_rfl, le_of_lt (E.leftPt_lt_rightPt k)⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hf hL_Icc (E.subinterval_subset_Icc k hx) hx.1
  have hsubSup_eq : ∀ k : Fin E.n, TINT_DEF_00004_subSup f E k = f (E.rightPt k) := by
    intro k
    have hR_Icc : E.rightPt k ∈ Set.Icc a b :=
      E.subinterval_subset_Icc k ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩
    apply le_antisymm
    · refine csSup_le ⟨f (E.rightPt k), E.rightPt k, ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hf (E.subinterval_subset_Icc k hx) hR_Icc hx.2
    · refine le_csSup ⟨f b, ?_⟩ ⟨E.rightPt k, ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩; exact (hbd x (E.subinterval_subset_Icc k hx)).2
  unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
  rw [← Finset.sum_sub_distrib]
  have hrew : (∑ k : Fin E.n, (TINT_DEF_00004_subSup f E k * E.width k -
      TINT_DEF_00004_subInf f E k * E.width k)) =
      ((b - a) / (n : ℝ)) * ∑ k : Fin E.n, (f (E.rightPt k) - f (E.leftPt k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsubSup_eq k, hsubInf_eq k, hEw k]
    ring
  rw [hrew, telescope_partition_fn E f, ← hEm]
  have h1 : E.mesh * (f b - f a) < (ε / (f b - f a + 1)) * (f b - f a + 1) := by
    have hlt1 : E.mesh * (f b - f a) ≤ E.mesh * (f b - f a + 1) := by
      have hm_pos := le_of_lt E.mesh_pos
      nlinarith
    have hlt2 : E.mesh * (f b - f a + 1) < (ε / (f b - f a + 1)) * (f b - f a + 1) :=
      mul_lt_mul_of_pos_right hmesh (by positivity)
    linarith
  have hcan : (ε / (f b - f a + 1)) * (f b - f a + 1) = ε := by
    have hne : f b - f a + 1 ≠ 0 := by linarith
    field_simp [hne]
  linarith

/-- `TINT-THM-00008` Parte (2b) — Toda función monótona no creciente en `[a, b]`
es acotada y pertenece a `ℛ([a, b])`. -/
theorem TINT_THM_00008_antitone_integrable
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc a b)) :
    f ∈ TINT_NOT_00002_RiemannSet hab := by
  have hbd : ∀ x ∈ Set.Icc a b, f b ≤ f x ∧ f x ≤ f a := fun x hx =>
    ⟨hf hx ⟨le_of_lt hab, le_rfl⟩ hx.2, hf ⟨le_rfl, le_of_lt hab⟩ hx hx.1⟩
  rw [TINT_THM_00006_darboux_criterion hab hbd]
  intro ε hε
  have hfba : 0 ≤ f a - f b := sub_nonneg.mpr (hf ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))
  have hδ : 0 < ε / (f a - f b + 1) := by positivity
  obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt hab hδ
  let E := TINT_LEM_00003_equidistant hab n hn
  have hEw := (TINT_LEM_00003_equidistant_mesh hab n hn).2.1
  have hEm := (TINT_LEM_00003_equidistant_mesh hab n hn).2.2
  refine ⟨E, ?_⟩
  have hsubInf_eq : ∀ k : Fin E.n, TINT_DEF_00004_subInf f E k = f (E.rightPt k) := by
    intro k
    have hR_Icc : E.rightPt k ∈ Set.Icc a b :=
      E.subinterval_subset_Icc k ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩
    apply le_antisymm
    · refine csInf_le ⟨f b, ?_⟩ ⟨E.rightPt k, ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩; exact (hbd x (E.subinterval_subset_Icc k hx)).1
    · refine le_csInf ⟨f (E.rightPt k), E.rightPt k, ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hf (E.subinterval_subset_Icc k hx) hR_Icc hx.2
  have hsubSup_eq : ∀ k : Fin E.n, TINT_DEF_00004_subSup f E k = f (E.leftPt k) := by
    intro k
    have hL_Icc : E.leftPt k ∈ Set.Icc a b :=
      E.subinterval_subset_Icc k ⟨le_rfl, le_of_lt (E.leftPt_lt_rightPt k)⟩
    apply le_antisymm
    · refine csSup_le ⟨f (E.leftPt k), E.leftPt k, ⟨le_rfl, le_of_lt (E.leftPt_lt_rightPt k)⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hf hL_Icc (E.subinterval_subset_Icc k hx) hx.1
    · refine le_csSup ⟨f a, ?_⟩ ⟨E.leftPt k, ⟨le_rfl, le_of_lt (E.leftPt_lt_rightPt k)⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩; exact (hbd x (E.subinterval_subset_Icc k hx)).2
  unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
  rw [← Finset.sum_sub_distrib]
  have hrew : (∑ k : Fin E.n, (TINT_DEF_00004_subSup f E k * E.width k -
      TINT_DEF_00004_subInf f E k * E.width k)) =
      -((b - a) / (n : ℝ)) * ∑ k : Fin E.n, (f (E.rightPt k) - f (E.leftPt k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsubSup_eq k, hsubInf_eq k, hEw k]
    ring
  rw [hrew, telescope_partition_fn E f, ← hEm]
  have hneg : -E.mesh * (f b - f a) = E.mesh * (f a - f b) := by ring
  rw [hneg]
  have h1 : E.mesh * (f a - f b) < (ε / (f a - f b + 1)) * (f a - f b + 1) := by
    have hlt1 : E.mesh * (f a - f b) ≤ E.mesh * (f a - f b + 1) := by
      have hm_pos := le_of_lt E.mesh_pos
      nlinarith
    have hlt2 : E.mesh * (f a - f b + 1) < (ε / (f a - f b + 1)) * (f a - f b + 1) :=
      mul_lt_mul_of_pos_right hmesh (by positivity)
    linarith
  have hcan : (ε / (f a - f b + 1)) * (f a - f b + 1) = ε := by
    have hne : f a - f b + 1 ≠ 0 := by linarith
    field_simp [hne]
  linarith

/-! ## `TINT-PRO-00010` — Proposición 2.4.2: Álgebra, orden, valor absoluto, producto e invariancia finita -/

/-- `TINT-PRO-00010` Parte (1a) — Aditividad en el integrando: `f + g ∈ ℛ([a, b])` y
`∫_a^b (f + g) = ∫_a^b f + ∫_a^b g`. -/
theorem TINT_PRO_00010_add
    {a b : ℝ} {hab : a < b} {f g : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab) :
    (fun x => f x + g x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab (fun x => f x + g x) =
      TINT_NOT_00002_integral hab f + TINT_NOT_00002_integral hab g := by
  rw [TINT_THM_00007_darboux_iff_riemann]
  have hRf := (TINT_THM_00007_darboux_iff_riemann hab f (TINT_NOT_00002_integral hab f)).mp ⟨hf, rfl⟩
  have hRg := (TINT_THM_00007_darboux_iff_riemann hab g (TINT_NOT_00002_integral hab g)).mp ⟨hg, rfl⟩
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hRf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := hRg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P ξ hP => ?_⟩
  have hsum : TINT_DEF_00003_riemannSum (fun x => f x + g x) P ξ =
      TINT_DEF_00003_riemannSum f P ξ + TINT_DEF_00003_riemannSum g P ξ := by
    unfold TINT_DEF_00003_riemannSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum]
  have hf_c := h1 P ξ (lt_of_lt_of_le hP (min_le_left _ _))
  have hg_c := h2 P ξ (lt_of_lt_of_le hP (min_le_right _ _))
  rw [abs_lt] at hf_c hg_c ⊢
  constructor <;> linarith

/-- `TINT-PRO-00010` Parte (1b) — Homogeneidad: `c · f ∈ ℛ([a, b])` y
`∫_a^b (c · f) = c · ∫_a^b f`. -/
theorem TINT_PRO_00010_smul
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (c : ℝ) :
    (fun x => c * f x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab (fun x => c * f x) = c * TINT_NOT_00002_integral hab f := by
  rw [TINT_THM_00007_darboux_iff_riemann]
  have hRf := (TINT_THM_00007_darboux_iff_riemann hab f (TINT_NOT_00002_integral hab f)).mp ⟨hf, rfl⟩
  intro ε hε
  have hden : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, h1⟩ := hRf (ε / (|c| + 1)) (div_pos hε hden)
  refine ⟨δ, hδ, fun P ξ hP => ?_⟩
  have hsmul : TINT_DEF_00003_riemannSum (fun x => c * f x) P ξ =
      c * TINT_DEF_00003_riemannSum f P ξ := by
    unfold TINT_DEF_00003_riemannSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsmul, ← mul_sub, abs_mul]
  have hf_c := h1 P ξ hP
  calc
    |c| * |TINT_DEF_00003_riemannSum f P ξ - TINT_NOT_00002_integral hab f|
      ≤ (|c| + 1) * |TINT_DEF_00003_riemannSum f P ξ - TINT_NOT_00002_integral hab f| := by
        have := abs_nonneg (TINT_DEF_00003_riemannSum f P ξ - TINT_NOT_00002_integral hab f)
        nlinarith
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hf_c hden
    _ = ε := by field_simp [ne_of_gt hden]

/-- `TINT-PRO-00010` Parte (2) — Monotonía: `f ≤ g` en `[a, b]` implica `∫_a^b f ≤ ∫_a^b g`. -/
theorem TINT_PRO_00010_mono
    {a b : ℝ} {hab : a < b} {f g : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    TINT_NOT_00002_integral hab f ≤ TINT_NOT_00002_integral hab g := by
  obtain ⟨mf, Mf, hbdf⟩ := hf.1
  obtain ⟨mg, Mg, hbdg⟩ := hg.1
  have hordg := TINT_DEF_00005_lower_le_upper hab hbdg
  have hP_le : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00004_lowerSum f P ≤ TINT_NOT_00002_integral hab g := by
    intro P
    have hsum_le : TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00004_lowerSum g P := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hinf_le : TINT_DEF_00004_subInf f P k ≤ TINT_DEF_00004_subInf g P k := by
        refine le_csInf ⟨g (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 : TINT_DEF_00004_subInf f P k ≤ f x := by
          refine csInf_le ⟨mf, ?_⟩ ⟨x, hx, rfl⟩
          rintro _ ⟨t, ht, rfl⟩; exact (hbdf t (P.subinterval_subset_Icc k ht)).1
        exact le_trans h1 (hle x (P.subinterval_subset_Icc k hx))
      exact mul_le_mul_of_nonneg_right hinf_le (le_of_lt (P.width_pos k))
    exact le_trans hsum_le (hordg.1 P)
  unfold TINT_NOT_00002_integral TINT_DEF_00005_lowerIntegral
  refine csSup_le ⟨TINT_DEF_00004_lowerSum f (TINT_LEM_00003_equidistant hab 1 le_rfl),
    TINT_LEM_00003_equidistant hab 1 le_rfl, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  exact hP_le P

/-- Cotas constantes de la integral de Darboux: `m(b - a) ≤ ∫_a^b f ≤ M(b - a)`. -/
theorem TINT_PRO_00010_bounds
    {a b m M : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    m * (b - a) ≤ TINT_NOT_00002_integral hab f ∧
    TINT_NOT_00002_integral hab f ≤ M * (b - a) := by
  let E := TINT_LEM_00003_equidistant hab 1 le_rfl
  have hb := TINT_PRO_00009_darboux_bounds hbd E (TINT_DEF_00003_leftTag E)
  have hord := TINT_DEF_00005_lower_le_upper hab hbd
  constructor
  · exact le_trans hb.1 (hord.1 E)
  · rw [TINT_NOT_00002_integral_eq_upper hf]
    exact le_trans (hord.2.1 E) hb.2.2.2

/-- Lema auxiliar de oscilación en un subintervalo: si `g x - g y ≤ C * (M_k(f) - m_k(f))`
para todo `x, y ∈ [x_{k-1}, x_k]`, entonces `M_k(g) - m_k(g) ≤ C * (M_k(f) - m_k(f))`. -/
private lemma subSup_sub_subInf_le_of_lip
    {a b C : ℝ} {hab : a < b} {f g : ℝ → ℝ}
    (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n)
    (hbdg : BddBelow (g '' Set.Icc (P.leftPt k) (P.rightPt k)) ∧
            BddAbove (g '' Set.Icc (P.leftPt k) (P.rightPt k)))
    (hlip : ∀ x ∈ Set.Icc (P.leftPt k) (P.rightPt k),
            ∀ y ∈ Set.Icc (P.leftPt k) (P.rightPt k),
              g x - g y ≤ C * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k)) :
    TINT_DEF_00004_subSup g P k - TINT_DEF_00004_subInf g P k ≤
      C * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) := by
  have hne : (g '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
    ⟨g (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
  have hstep1 : ∀ y ∈ Set.Icc (P.leftPt k) (P.rightPt k),
      TINT_DEF_00004_subSup g P k - C * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) ≤ g y := by
    intro y hy
    have hsup : TINT_DEF_00004_subSup g P k ≤
        g y + C * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) := by
      refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      linarith [hlip x hx y hy]
    linarith
  have hstep2 : TINT_DEF_00004_subSup g P k -
      C * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) ≤
      TINT_DEF_00004_subInf g P k := by
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hstep1 y hy
  have _ := hbdg
  linarith

/-- `TINT-PRO-00010` Parte (3) — Integrabilidad del valor absoluto y desigualdad triangular
`|∫_a^b f| ≤ ∫_a^b |f|`. -/
theorem TINT_PRO_00010_abs
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    (fun x => |f x|) ∈ TINT_NOT_00002_RiemannSet hab ∧
    |TINT_NOT_00002_integral hab f| ≤ TINT_NOT_00002_integral hab (fun x => |f x|) := by
  obtain ⟨m, M, hbd⟩ := hf.1
  let K : ℝ := max |m| |M|
  have hbd_abs : ∀ x ∈ Set.Icc a b, (0 : ℝ) ≤ |f x| ∧ |f x| ≤ K := by
    intro x hx
    refine ⟨abs_nonneg _, ?_⟩
    have hfx := hbd x hx
    rw [abs_le]
    constructor
    · linarith [neg_abs_le m, le_max_left |m| |M|]
    · linarith [le_abs_self M, le_max_right |m| |M|]
  have habs_int : (fun x => |f x|) ∈ TINT_NOT_00002_RiemannSet hab := by
    rw [TINT_THM_00006_darboux_criterion hab hbd_abs]
    intro ε hε
    obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hbd).mp hf ε hε
    refine ⟨P, ?_⟩
    have hgap : TINT_DEF_00004_upperSum (fun x => |f x|) P -
        TINT_DEF_00004_lowerSum (fun x => |f x|) P ≤
        TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P := by
      unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hosc : TINT_DEF_00004_subSup (fun x => |f x|) P k -
          TINT_DEF_00004_subInf (fun x => |f x|) P k ≤
          1 * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) := by
        refine subSup_sub_subInf_le_of_lip P k ⟨⟨0, ?_⟩, ⟨K, ?_⟩⟩ ?_
        · rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _
        · rintro _ ⟨x, hx, rfl⟩; exact (hbd_abs x (P.subinterval_subset_Icc k hx)).2
        · intro x hx y hy
          have hfx_le : f x ≤ TINT_DEF_00004_subSup f P k := by
            refine le_csSup ⟨M, ?_⟩ ⟨x, hx, rfl⟩
            rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).2
          have hfy_le : f y ≤ TINT_DEF_00004_subSup f P k := by
            refine le_csSup ⟨M, ?_⟩ ⟨y, hy, rfl⟩
            rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).2
          have hfx_ge : TINT_DEF_00004_subInf f P k ≤ f x := by
            refine csInf_le ⟨m, ?_⟩ ⟨x, hx, rfl⟩
            rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).1
          have hfy_ge : TINT_DEF_00004_subInf f P k ≤ f y := by
            refine csInf_le ⟨m, ?_⟩ ⟨y, hy, rfl⟩
            rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).1
          have htri : |f x| - |f y| ≤ |f x - f y| := abs_sub_abs_le_abs_sub (f x) (f y)
          have hdiff : |f x - f y| ≤ TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k := by
            rw [abs_le]; constructor <;> linarith
          linarith
      have hw := le_of_lt (P.width_pos k)
      nlinarith
    linarith
  refine ⟨habs_int, ?_⟩
  have hneg_int := TINT_PRO_00010_smul habs_int (-1)
  have h1 : TINT_NOT_00002_integral hab f ≤ TINT_NOT_00002_integral hab (fun x => |f x|) :=
    TINT_PRO_00010_mono hf habs_int (fun x _ => le_abs_self (f x))
  have h2 : TINT_NOT_00002_integral hab (fun x => (-1 : ℝ) * |f x|) ≤ TINT_NOT_00002_integral hab f :=
    TINT_PRO_00010_mono hneg_int.1 hf (fun x _ => by linarith [neg_abs_le (f x)])
  rw [hneg_int.2] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Lema auxiliar: `f ∈ ℛ([a, b]) → f² ∈ ℛ([a, b])`. -/
private lemma sq_integrable
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) :
    (fun x => (f x) ^ 2) ∈ TINT_NOT_00002_RiemannSet hab := by
  obtain ⟨m, M, hbd⟩ := hf.1
  let K : ℝ := max |m| |M|
  have hK0 : 0 ≤ K := le_trans (abs_nonneg m) (le_max_left _ _)
  have hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K := by
    intro x hx
    have hfx := hbd x hx
    rw [abs_le]
    constructor
    · linarith [neg_abs_le m, le_max_left |m| |M|]
    · linarith [le_abs_self M, le_max_right |m| |M|]
  have hbd_sq : ∀ x ∈ Set.Icc a b, (0 : ℝ) ≤ (f x) ^ 2 ∧ (f x) ^ 2 ≤ K ^ 2 := by
    intro x hx
    refine ⟨sq_nonneg _, ?_⟩
    have h1 := hK x hx
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [TINT_THM_00006_darboux_criterion hab hbd_sq]
  intro ε hε
  have hden : 0 < 2 * K + 1 := by positivity
  obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hbd).mp hf (ε / (2 * K + 1)) (div_pos hε hden)
  refine ⟨P, ?_⟩
  have hgap : TINT_DEF_00004_upperSum (fun x => (f x) ^ 2) P -
      TINT_DEF_00004_lowerSum (fun x => (f x) ^ 2) P ≤
      (2 * K) * (TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P) := by
    unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hosc : TINT_DEF_00004_subSup (fun x => (f x) ^ 2) P k -
        TINT_DEF_00004_subInf (fun x => (f x) ^ 2) P k ≤
        (2 * K) * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) := by
      refine subSup_sub_subInf_le_of_lip P k ⟨⟨0, ?_⟩, ⟨K ^ 2, ?_⟩⟩ ?_
      · rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _
      · rintro _ ⟨x, hx, rfl⟩; exact (hbd_sq x (P.subinterval_subset_Icc k hx)).2
      · intro x hx y hy
        have hfx_le : f x ≤ TINT_DEF_00004_subSup f P k := by
          refine le_csSup ⟨M, ?_⟩ ⟨x, hx, rfl⟩
          rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).2
        have hfy_le : f y ≤ TINT_DEF_00004_subSup f P k := by
          refine le_csSup ⟨M, ?_⟩ ⟨y, hy, rfl⟩
          rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).2
        have hfx_ge : TINT_DEF_00004_subInf f P k ≤ f x := by
          refine csInf_le ⟨m, ?_⟩ ⟨x, hx, rfl⟩
          rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).1
        have hfy_ge : TINT_DEF_00004_subInf f P k ≤ f y := by
          refine csInf_le ⟨m, ?_⟩ ⟨y, hy, rfl⟩
          rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).1
        have hdiff : |f x - f y| ≤ TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k := by
          rw [abs_le]; constructor <;> linarith
        have hsum_abs : |f x + f y| ≤ 2 * K := by
          have h1 := hK x (P.subinterval_subset_Icc k hx)
          have h2 := hK y (P.subinterval_subset_Icc k hy)
          linarith [abs_add_le (f x) (f y)]
        have hfac : (f x) ^ 2 - (f y) ^ 2 = (f x + f y) * (f x - f y) := by ring
        have hle1 : (f x) ^ 2 - (f y) ^ 2 ≤ |f x + f y| * |f x - f y| := by
          rw [hfac, ← abs_mul]
          exact le_abs_self _
        have hle2 : |f x + f y| * |f x - f y| ≤
            (2 * K) * (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) :=
          mul_le_mul hsum_abs hdiff (abs_nonneg _) (by positivity)
        linarith
    have hw := le_of_lt (P.width_pos k)
    nlinarith
  have hnonneg : 0 ≤ TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P := by
    have hb := TINT_PRO_00009_darboux_bounds hbd P (TINT_DEF_00003_leftTag P)
    linarith [hb.2.1, hb.2.2.1]
  have hstep : (2 * K) * (TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P) <
      (2 * K + 1) * (ε / (2 * K + 1)) := by
    have h1 : (2 * K) * (TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P) ≤
        (2 * K + 1) * (TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P) := by nlinarith
    have h2 : (2 * K + 1) * (TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P) <
        (2 * K + 1) * (ε / (2 * K + 1)) := mul_lt_mul_of_pos_left hP hden
    linarith
  have hcan : (2 * K + 1) * (ε / (2 * K + 1)) = ε := by field_simp [ne_of_gt hden]
  linarith

/-- `TINT-PRO-00010` Parte (4) — Integrabilidad del producto `f · g ∈ ℛ([a, b])`. -/
theorem TINT_PRO_00010_mul
    {a b : ℝ} {hab : a < b} {f g : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab) :
    (fun x => f x * g x) ∈ TINT_NOT_00002_RiemannSet hab := by
  have hadd := (TINT_PRO_00010_add hf hg).1
  have hneg_g := (TINT_PRO_00010_smul hg (-1)).1
  have hsub := (TINT_PRO_00010_add hf hneg_g).1
  have hsq1 := sq_integrable hadd
  have hsq2 := sq_integrable hsub
  have hneg_sq2 := (TINT_PRO_00010_smul hsq2 (-1)).1
  have hdiff := (TINT_PRO_00010_add hsq1 hneg_sq2).1
  have hpol := (TINT_PRO_00010_smul hdiff (1 / 4 : ℝ)).1
  have heq : (fun x => (1 / 4 : ℝ) * ((f x + g x) ^ 2 + (-1 : ℝ) * (f x + (-1 : ℝ) * g x) ^ 2)) =
      (fun x => f x * g x) := by
    funext x; ring
  rw [heq] at hpol
  exact hpol

/-- Lema auxiliar: cualquier función que se anula fuera de un punto único `{p}` tiene integral `0`. -/
private lemma single_point_zero_integral
    {a b : ℝ} {hab : a < b} (p : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, x ≠ p → φ x = 0) :
    φ ∈ TINT_NOT_00002_RiemannSet hab ∧ TINT_NOT_00002_integral hab φ = 0 := by
  classical
  rw [TINT_THM_00007_darboux_iff_riemann]
  intro ε hε
  have hden : 0 < 2 * (|φ p| + 1) := by positivity
  refine ⟨ε / (2 * (|φ p| + 1)), div_pos hε hden, fun P ξ hP => ?_⟩
  let H : Finset (Fin P.n) := Finset.univ.filter (fun k => ξ.ξ k = p)
  -- Acotar |H| ≤ 2: p puede caer a lo sumo en 2 subintervalos cerrados de P
  have hH_card : H.card ≤ 2 := by
    let H1 : Finset (Fin P.n) := Finset.univ.filter (fun k => P.rightPt k = p)
    let H2 : Finset (Fin P.n) := Finset.univ.filter (fun k => P.leftPt k ≤ p ∧ p < P.rightPt k)
    have hH_sub : H ⊆ H1 ∪ H2 := by
      intro k hk
      have hξp : ξ.ξ k = p := (Finset.mem_filter.mp hk).2
      have hmem := ξ.mem_sub k
      rw [hξp] at hmem
      rcases eq_or_lt_of_le hmem.2 with heq | hlt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, hlt⟩)
    have hH1_card : H1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      have h1 : P.rightPt k₁ = p := (Finset.mem_filter.mp hk₁).2
      have h2 : P.rightPt k₂ = p := (Finset.mem_filter.mp hk₂).2
      have hsucc : k₁.succ = k₂.succ := P.pts_strictMono.injective (h1.trans h2.symm)
      exact Fin.succ_injective _ hsucc
    have hH2_card : H2.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k₁.succ ≤ k₂.castSucc := by
          change k₁.val + 1 ≤ k₂.val; have : k₁.val < k₂.val := hlt; omega
        have hpts : P.rightPt k₁ ≤ P.leftPt k₂ := P.pts_strictMono.monotone hle
        linarith
      · have hle : k₂.succ ≤ k₁.castSucc := by
          change k₂.val + 1 ≤ k₁.val; have : k₂.val < k₁.val := hgt; omega
        have hpts : P.rightPt k₂ ≤ P.leftPt k₁ := P.pts_strictMono.monotone hle
        linarith
    calc
      H.card ≤ (H1 ∪ H2).card := Finset.card_le_card hH_sub
      _ ≤ H1.card + H2.card := Finset.card_union_le H1 H2
      _ ≤ 1 + 1 := Nat.add_le_add hH1_card hH2_card
      _ = 2 := rfl
  rw [sub_zero]
  have hsum_eq : TINT_DEF_00003_riemannSum φ P ξ = ∑ k ∈ H, φ p * P.width k := by
    unfold TINT_DEF_00003_riemannSum
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [(Finset.mem_filter.mp hk).2]
    · intro k _ hk
      have hne : ξ.ξ k ≠ p := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hφ (ξ.ξ k) (P.subinterval_subset_Icc k (ξ.mem_sub k)) hne, zero_mul]
  rw [hsum_eq]
  calc
    |∑ k ∈ H, φ p * P.width k|
      ≤ ∑ k ∈ H, |φ p * P.width k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ H, |φ p| * P.mesh := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [abs_mul, abs_of_pos (P.width_pos k)]
        exact mul_le_mul_of_nonneg_left (P.width_le_mesh k) (abs_nonneg _)
    _ = (H.card : ℝ) * (|φ p| * P.mesh) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((|φ p| + 1) * P.mesh) := by
        have hcast : (H.card : ℝ) ≤ 2 := by exact_mod_cast hH_card
        have hm0 : 0 ≤ P.mesh := le_of_lt P.mesh_pos
        have hprod0 : 0 ≤ |φ p| * P.mesh := mul_nonneg (abs_nonneg _) hm0
        nlinarith
    _ < 2 * ((|φ p| + 1) * (ε / (2 * (|φ p| + 1)))) := by
        have hpos : 0 < |φ p| + 1 := by positivity
        nlinarith [mul_lt_mul_of_pos_left hP hpos]
    _ = ε := by field_simp [ne_of_gt hden]

/-- Lema auxiliar: cualquier función que se anula fuera de un `Finset ℝ` tiene integral `0`. -/
private lemma finite_support_zero_integral
    {a b : ℝ} {hab : a < b} (E : Finset ℝ) :
    ∀ φ : ℝ → ℝ, (∀ x ∈ Set.Icc a b, x ∉ E → φ x = 0) →
      φ ∈ TINT_NOT_00002_RiemannSet hab ∧ TINT_NOT_00002_integral hab φ = 0 := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro φ hφ
    rw [TINT_THM_00007_darboux_iff_riemann]
    intro ε hε
    refine ⟨1, zero_lt_one, fun P ξ _ => ?_⟩
    have hzero : TINT_DEF_00003_riemannSum φ P ξ = 0 := by
      unfold TINT_DEF_00003_riemannSum
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [hφ (ξ.ξ k) (P.subinterval_subset_Icc k (ξ.mem_sub k)) (Finset.notMem_empty _), zero_mul]
    rw [hzero, sub_self, abs_zero]
    exact hε
  | @insert p s hps ih =>
    intro φ hφ
    let φ₁ : ℝ → ℝ := fun x => if x = p then 0 else φ x
    let φ₂ : ℝ → ℝ := fun x => if x = p then φ p else 0
    have h1 : φ₁ ∈ TINT_NOT_00002_RiemannSet hab ∧ TINT_NOT_00002_integral hab φ₁ = 0 := by
      refine ih φ₁ (fun x hx hxs => ?_)
      dsimp only [φ₁]
      by_cases hxp : x = p
      · rw [if_pos hxp]
      · rw [if_neg hxp]
        refine hφ x hx (fun hmem => ?_)
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hxp rfl
        · exact hxs hmem'
    have h2 : φ₂ ∈ TINT_NOT_00002_RiemannSet hab ∧ TINT_NOT_00002_integral hab φ₂ = 0 :=
      single_point_zero_integral p (fun x _ hne => by dsimp only [φ₂]; rw [if_neg hne])
    have hsum := TINT_PRO_00010_add h1.1 h2.1
    have hφ_eq : (fun x => φ₁ x + φ₂ x) = φ := by
      funext x
      dsimp only [φ₁, φ₂]
      split_ifs with hxp
      · subst hxp; ring
      · ring
    rw [hφ_eq, h1.2, h2.2, add_zero] at hsum
    exact hsum

/-- `TINT-PRO-00010` Parte (5) — Invariancia por modificación en un conjunto finito de puntos. -/
theorem TINT_PRO_00010_finite_mod
    {a b : ℝ} {hab : a < b} {f h : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (E : Finset ℝ)
    (heq : ∀ x ∈ Set.Icc a b, x ∉ E → h x = f x) :
    h ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_NOT_00002_integral hab h = TINT_NOT_00002_integral hab f := by
  let φ : ℝ → ℝ := fun x => h x - f x
  have hφ : φ ∈ TINT_NOT_00002_RiemannSet hab ∧ TINT_NOT_00002_integral hab φ = 0 :=
    finite_support_zero_integral E φ (fun x hx hxE => by dsimp only [φ]; rw [heq x hx hxE, sub_self])
  have hsum := TINT_PRO_00010_add hf hφ.1
  have hfun : (fun x => f x + φ x) = h := by funext x; dsimp only [φ]; ring
  rw [hfun, hφ.2, add_zero] at hsum
  exact hsum

/-! ## `TINT-PRO-00011` — Proposición 2.4.3: Aditividad por intervalos -/

/-- Concatenación de particiones `P₁ ∈ 𝒫[a, c]` y `P₂ ∈ 𝒫[c, b]` en `𝒫[a, b]`. -/
private noncomputable def concatPartition {a c b : ℝ} {hac : a < c} {hcb : c < b} (hab : a < b)
    (P₁ : TINT_DEF_00003_Partition a c hac) (P₂ : TINT_DEF_00003_Partition c b hcb) :
    TINT_DEF_00003_Partition a b hab where
  nodes := P₁.nodes ∪ P₂.nodes
  left_mem := Finset.mem_union_left _ P₁.left_mem
  right_mem := Finset.mem_union_right _ P₂.right_mem
  subset_Icc := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · have := P₁.subset_Icc x h1; exact ⟨this.1, le_trans this.2 (le_of_lt hcb)⟩
    · have := P₂.subset_Icc x h2; exact ⟨le_trans (le_of_lt hac) this.1, this.2⟩

private lemma lowerSum_split_at_node {a c b : ℝ} {hab : a < b}
    (hac : a < c) (hcb : c < b)
    (P : TINT_DEF_00003_Partition a b hab) (hc : c ∈ P.nodes) (f : ℝ → ℝ) :
    TINT_DEF_00004_lowerSum f P =
      TINT_DEF_00004_lowerSum f (TINT_LEM_00003_restrictLeft hac P hc) +
      TINT_DEF_00004_lowerSum f (TINT_LEM_00003_restrictRight hcb P hc) :=
  (TINT_LEM_00003_sum_split_at_node hac hcb P hc (fun x y => sInf (f '' Set.Icc x y) * (y - x))).2.2

private lemma upperSum_split_at_node {a c b : ℝ} {hab : a < b}
    (hac : a < c) (hcb : c < b)
    (P : TINT_DEF_00003_Partition a b hab) (hc : c ∈ P.nodes) (f : ℝ → ℝ) :
    TINT_DEF_00004_upperSum f P =
      TINT_DEF_00004_upperSum f (TINT_LEM_00003_restrictLeft hac P hc) +
      TINT_DEF_00004_upperSum f (TINT_LEM_00003_restrictRight hcb P hc) :=
  (TINT_LEM_00003_sum_split_at_node hac hcb P hc (fun x y => sSup (f '' Set.Icc x y) * (y - x))).2.2

/-- `TINT-PRO-00011` (Proposición 2.4.3 — Aditividad por intervalos):
para `a < c < b` y `f` acotada en `[a, b]`, `f ∈ ℛ([a, b]) ↔ f ∈ ℛ([a, c]) ∧ f ∈ ℛ([c, b])`,
y en tal caso `∫_a^b f = ∫_a^c f + ∫_c^b f`. -/
theorem TINT_PRO_00011_interval_additivity
    {a c b m M : ℝ} (hac : a < c) (hcb : c < b) {f : ℝ → ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    (f ∈ TINT_NOT_00002_RiemannSet (lt_trans hac hcb) ↔
      f ∈ TINT_NOT_00002_RiemannSet hac ∧ f ∈ TINT_NOT_00002_RiemannSet hcb) ∧
    (f ∈ TINT_NOT_00002_RiemannSet (lt_trans hac hcb) →
      TINT_NOT_00002_integral (lt_trans hac hcb) f =
        TINT_NOT_00002_integral hac f + TINT_NOT_00002_integral hcb f) := by
  have hab : a < b := lt_trans hac hcb
  have hbd1 : ∀ x ∈ Set.Icc a c, m ≤ f x ∧ f x ≤ M := fun x hx =>
    hbd x ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩
  have hbd2 : ∀ x ∈ Set.Icc c b, m ≤ f x ∧ f x ≤ M := fun x hx =>
    hbd x ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩
  have hconcat_sums : ∀ (P₁ : TINT_DEF_00003_Partition a c hac)
      (P₂ : TINT_DEF_00003_Partition c b hcb),
      let P := concatPartition hab P₁ P₂
      TINT_DEF_00004_lowerSum f P = TINT_DEF_00004_lowerSum f P₁ + TINT_DEF_00004_lowerSum f P₂ ∧
      TINT_DEF_00004_upperSum f P = TINT_DEF_00004_upperSum f P₁ + TINT_DEF_00004_upperSum f P₂ := by
    intro P₁ P₂ P
    have hcP : c ∈ P.nodes := Finset.mem_union_left _ P₁.right_mem
    have hL_eq : TINT_LEM_00003_restrictLeft hac P hcP = P₁ := by
      apply TINT_DEF_00003_Partition.ext
      ext x
      simp only [TINT_LEM_00003_restrictLeft, P, concatPartition, Finset.mem_filter,
        Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hxc⟩
        · exact h1
        · have hcx := (P₂.subset_Icc x h2).1
          have : x = c := le_antisymm hxc hcx
          rw [this]; exact P₁.right_mem
      · intro h1
        exact ⟨Or.inl h1, (P₁.subset_Icc x h1).2⟩
    have hR_eq : TINT_LEM_00003_restrictRight hcb P hcP = P₂ := by
      apply TINT_DEF_00003_Partition.ext
      ext x
      simp only [TINT_LEM_00003_restrictRight, P, concatPartition, Finset.mem_filter,
        Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hcx⟩
        · have hxc := (P₁.subset_Icc x h1).2
          have : x = c := le_antisymm hxc hcx
          rw [this]; exact P₂.left_mem
        · exact h2
      · intro h2
        exact ⟨Or.inr h2, (P₂.subset_Icc x h2).1⟩
    have hlo := lowerSum_split_at_node hac hcb P hcP f
    have hhi := upperSum_split_at_node hac hcb P hcP f
    rw [hL_eq, hR_eq] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hiff : f ∈ TINT_NOT_00002_RiemannSet hab ↔
      f ∈ TINT_NOT_00002_RiemannSet hac ∧ f ∈ TINT_NOT_00002_RiemannSet hcb := by
    constructor
    · intro hf
      constructor
      · rw [TINT_THM_00006_darboux_criterion hac hbd1]
        intro ε hε
        obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hbd).mp hf ε hε
        let P' := TINT_LEM_00003_insertNode P hac hcb
        have hRef : P.Refines P' := Finset.subset_insert c P.nodes
        have hmono := TINT_PRO_00009_refinement_mono hbd hRef
        have hcP' : c ∈ P'.nodes := Finset.mem_insert_self c P.nodes
        let PL := TINT_LEM_00003_restrictLeft hac P' hcP'
        let PR := TINT_LEM_00003_restrictRight hcb P' hcP'
        have hlo := lowerSum_split_at_node hac hcb P' hcP' f
        have hhi := upperSum_split_at_node hac hcb P' hcP' f
        have hPR_nonneg : TINT_DEF_00004_lowerSum f PR ≤ TINT_DEF_00004_upperSum f PR := by
          have hb := TINT_PRO_00009_darboux_bounds hbd2 PR (TINT_DEF_00003_leftTag PR)
          exact le_trans hb.2.1 hb.2.2.1
        refine ⟨PL, ?_⟩
        linarith [hP, hmono.1, hmono.2.2, hlo, hhi, hPR_nonneg]
      · rw [TINT_THM_00006_darboux_criterion hcb hbd2]
        intro ε hε
        obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hbd).mp hf ε hε
        let P' := TINT_LEM_00003_insertNode P hac hcb
        have hRef : P.Refines P' := Finset.subset_insert c P.nodes
        have hmono := TINT_PRO_00009_refinement_mono hbd hRef
        have hcP' : c ∈ P'.nodes := Finset.mem_insert_self c P.nodes
        let PL := TINT_LEM_00003_restrictLeft hac P' hcP'
        let PR := TINT_LEM_00003_restrictRight hcb P' hcP'
        have hlo := lowerSum_split_at_node hac hcb P' hcP' f
        have hhi := upperSum_split_at_node hac hcb P' hcP' f
        have hPL_nonneg : TINT_DEF_00004_lowerSum f PL ≤ TINT_DEF_00004_upperSum f PL := by
          have hb := TINT_PRO_00009_darboux_bounds hbd1 PL (TINT_DEF_00003_leftTag PL)
          exact le_trans hb.2.1 hb.2.2.1
        refine ⟨PR, ?_⟩
        linarith [hP, hmono.1, hmono.2.2, hlo, hhi, hPL_nonneg]
    · rintro ⟨hf1, hf2⟩
      rw [TINT_THM_00006_darboux_criterion hab hbd]
      intro ε hε
      obtain ⟨P₁, hP₁⟩ := (TINT_THM_00006_darboux_criterion hac hbd1).mp hf1 (ε / 2) (half_pos hε)
      obtain ⟨P₂, hP₂⟩ := (TINT_THM_00006_darboux_criterion hcb hbd2).mp hf2 (ε / 2) (half_pos hε)
      have hc := hconcat_sums P₁ P₂
      refine ⟨concatPartition hab P₁ P₂, ?_⟩
      linarith [hc.1, hc.2, hP₁, hP₂]
  refine ⟨hiff, fun hf => ?_⟩
  obtain ⟨hf1, hf2⟩ := hiff.mp hf
  have hord := TINT_DEF_00005_lower_le_upper hab hbd
  have hord1 := TINT_DEF_00005_lower_le_upper hac hbd1
  have hord2 := TINT_DEF_00005_lower_le_upper hcb hbd2
  by_contra hne
  have hpos : 0 < |TINT_NOT_00002_integral hab f -
      (TINT_NOT_00002_integral hac f + TINT_NOT_00002_integral hcb f)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨P₁, hP₁⟩ := (TINT_THM_00006_darboux_criterion hac hbd1).mp hf1 _ (half_pos hpos)
  obtain ⟨P₂, hP₂⟩ := (TINT_THM_00006_darboux_criterion hcb hbd2).mp hf2 _ (half_pos hpos)
  have hc := hconcat_sums P₁ P₂
  let P := concatPartition hab P₁ P₂
  have hI_lo : TINT_DEF_00004_lowerSum f P ≤ TINT_NOT_00002_integral hab f := hord.1 P
  have hI_hi : TINT_NOT_00002_integral hab f ≤ TINT_DEF_00004_upperSum f P := by
    rw [TINT_NOT_00002_integral_eq_upper hf]; exact hord.2.1 P
  have hI1_lo : TINT_DEF_00004_lowerSum f P₁ ≤ TINT_NOT_00002_integral hac f := hord1.1 P₁
  have hI1_hi : TINT_NOT_00002_integral hac f ≤ TINT_DEF_00004_upperSum f P₁ := by
    rw [TINT_NOT_00002_integral_eq_upper hf1]; exact hord1.2.1 P₁
  have hI2_lo : TINT_DEF_00004_lowerSum f P₂ ≤ TINT_NOT_00002_integral hcb f := hord2.1 P₂
  have hI2_hi : TINT_NOT_00002_integral hcb f ≤ TINT_DEF_00004_upperSum f P₂ := by
    rw [TINT_NOT_00002_integral_eq_upper hf2]; exact hord2.2.1 P₂
  have habs : |TINT_NOT_00002_integral hab f -
      (TINT_NOT_00002_integral hac f + TINT_NOT_00002_integral hcb f)| <
      |TINT_NOT_00002_integral hab f -
      (TINT_NOT_00002_integral hac f + TINT_NOT_00002_integral hcb f)| := by
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  exact lt_irrefl _ habs

/-- Restricción de integrabilidad a cualquier subintervalo cerrado `[u, v] ⊆ [a, b]` (`u < v`). -/
theorem TINT_PRO_00011_subinterval
    {a b u v : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    f ∈ TINT_NOT_00002_RiemannSet huv := by
  obtain ⟨m, M, hbd⟩ := hf.1
  have hf_ub : f ∈ TINT_NOT_00002_RiemannSet (lt_of_lt_of_le huv hvb) := by
    rcases eq_or_lt_of_le hau with rfl | hau_lt
    · exact hf
    · exact ((TINT_PRO_00011_interval_additivity hau_lt (lt_of_lt_of_le huv hvb) hbd).1.mp hf).2
  rcases eq_or_lt_of_le hvb with rfl | hvb_lt
  · exact hf_ub
  · have hbd_ub : ∀ x ∈ Set.Icc u b, m ≤ f x ∧ f x ≤ M := fun x hx =>
      hbd x ⟨le_trans hau hx.1, hx.2⟩
    exact ((TINT_PRO_00011_interval_additivity huv hvb_lt hbd_ub).1.mp hf_ub).1

/-! ## `TINT-CNV-00001` — Convención 2.4.4: Intervalos degenerados e inversión de extremos -/

/-- `TINT-CNV-00001` (Convención 2.4.4 — Integral orientada `∫_u^v f`):
vale `0` si `u = v`, `∫_u^v f` si `u < v` y `-∫_v^u f` si `v < u`. -/
noncomputable def TINT_CNV_00001_orientedIntegral (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if h : u < v then TINT_NOT_00002_integral h f
  else if h' : v < u then -TINT_NOT_00002_integral h' f
  else 0

lemma TINT_CNV_00001_self (f : ℝ → ℝ) (u : ℝ) :
    TINT_CNV_00001_orientedIntegral f u u = 0 := by
  unfold TINT_CNV_00001_orientedIntegral
  simp

lemma TINT_CNV_00001_of_lt (f : ℝ → ℝ) {u v : ℝ} (huv : u < v) :
    TINT_CNV_00001_orientedIntegral f u v = TINT_NOT_00002_integral huv f := by
  unfold TINT_CNV_00001_orientedIntegral
  rw [dif_pos huv]

lemma TINT_CNV_00001_swap (f : ℝ → ℝ) (u v : ℝ) :
    TINT_CNV_00001_orientedIntegral f u v = -TINT_CNV_00001_orientedIntegral f v u := by
  unfold TINT_CNV_00001_orientedIntegral
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [dif_pos hlt, dif_neg (not_lt.mpr (le_of_lt hlt)), dif_pos hlt, neg_neg]
  · simp
  · rw [dif_neg (not_lt.mpr (le_of_lt hgt)), dif_pos hgt, dif_pos hgt]

/-! ## `TINT-COR-00003` — Corolario 2.4.5: Aditividad orientada y carácter admisible -/

/-- `TINT-COR-00003` Parte (1) — Aditividad orientada (relación de Chasles) para cualesquiera
tres puntos `u, v, w ∈ [a, b]` en cualquier orden relativo. -/
theorem TINT_COR_00003_oriented_add
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    {u v w : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (hw : w ∈ Set.Icc a b) :
    TINT_CNV_00001_orientedIntegral f u w =
      TINT_CNV_00001_orientedIntegral f u v + TINT_CNV_00001_orientedIntegral f v w := by
  obtain ⟨m, M, hbd⟩ := hf.1
  have hord_add : ∀ x y z : ℝ, x ∈ Set.Icc a b → z ∈ Set.Icc a b → x < y → y < z →
      TINT_CNV_00001_orientedIntegral f x z =
        TINT_CNV_00001_orientedIntegral f x y + TINT_CNV_00001_orientedIntegral f y z := by
    intro x y z hx hz hxy hyz
    have hxz : x < z := lt_trans hxy hyz
    have hfxz : f ∈ TINT_NOT_00002_RiemannSet hxz := TINT_PRO_00011_subinterval hf hx.1 hxz hz.2
    have hbd_xz : ∀ t ∈ Set.Icc x z, m ≤ f t ∧ f t ≤ M := fun t ht =>
      hbd t ⟨le_trans hx.1 ht.1, le_trans ht.2 hz.2⟩
    rw [TINT_CNV_00001_of_lt f hxz, TINT_CNV_00001_of_lt f hxy, TINT_CNV_00001_of_lt f hyz]
    exact (TINT_PRO_00011_interval_additivity hxy hyz hbd_xz).2 hfxz
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rcases lt_trichotomy v w with hvw | rfl | hwv
    · -- u < v < w
      exact hord_add u v w hu hw huv hvw
    · -- u < v = w
      rw [TINT_CNV_00001_self, add_zero]
    · rcases lt_trichotomy u w with huw | rfl | hwu
      · -- u < w < v
        have h := hord_add u w v hu hv huw hwv
        rw [TINT_CNV_00001_swap f v w]
        linarith
      · -- u = w < v
        rw [TINT_CNV_00001_self, TINT_CNV_00001_swap f v u]
        ring
      · -- w < u < v
        have h := hord_add w u v hw hv hwu huv
        rw [TINT_CNV_00001_swap f u w, TINT_CNV_00001_swap f v w]
        linarith
  · -- u = v
    rw [TINT_CNV_00001_self, zero_add]
  · rcases lt_trichotomy v w with hvw | rfl | hwv
    · rcases lt_trichotomy u w with huw | rfl | hwu
      · -- v < u < w
        have h := hord_add v u w hv hw hvu huw
        rw [TINT_CNV_00001_swap f u v]
        linarith
      · -- v < u = w
        rw [TINT_CNV_00001_self, TINT_CNV_00001_swap f u v]
        ring
      · -- v < w < u
        have h := hord_add v w u hv hu hvw hwu
        rw [TINT_CNV_00001_swap f u w, TINT_CNV_00001_swap f u v]
        linarith
    · -- w = v < u
      rw [TINT_CNV_00001_self, add_zero]
    · -- w < v < u
      have h := hord_add w v u hw hu hwv hvu
      rw [TINT_CNV_00001_swap f u w, TINT_CNV_00001_swap f u v, TINT_CNV_00001_swap f v w]
      linarith

/-- `TINT-COR-00003` Parte (2) — Realización de la integral de Riemann–Darboux como
familia aditiva de funcionales de área admisibles (A1)–(A4) sobre `ℛ([a, b])`. -/
noncomputable def TINT_COR_00003_riemannAreaFamily {a b : ℝ} (hab : a < b) :
    TINT_DEF_00001_AdditiveAreaFamily a b hab (TINT_NOT_00002_RiemannSet hab) where
  area := TINT_CNV_00001_orientedIntegral
  A1_zero f _ u _ _ := TINT_CNV_00001_self f u
  A2_add f hf u v w hau huv hvw hwb :=
    TINT_COR_00003_oriented_add hf ⟨hau, le_trans (le_trans huv hvw) hwb⟩
      ⟨le_trans hau huv, le_trans hvw hwb⟩ ⟨le_trans hau (le_trans huv hvw), hwb⟩
  A3_bounds f hf u v m M hau huv hvb hbounds := by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · rw [TINT_CNV_00001_self, sub_self, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    · rw [TINT_CNV_00001_of_lt f huv_lt]
      have hfuv := TINT_PRO_00011_subinterval hf hau huv_lt hvb
      exact TINT_PRO_00010_bounds hfuv (fun t ht => hbounds t ht.1 ht.2)
  A4_add_fun f g hf hg _ u v hau huv hvb := by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp [TINT_CNV_00001_self]
    · rw [TINT_CNV_00001_of_lt _ huv_lt, TINT_CNV_00001_of_lt _ huv_lt,
          TINT_CNV_00001_of_lt _ huv_lt]
      have hfuv := TINT_PRO_00011_subinterval hf hau huv_lt hvb
      have hguv := TINT_PRO_00011_subinterval hg hau huv_lt hvb
      exact (TINT_PRO_00010_add hfuv hguv).2

end TratadoIntegracion.Chapter2.AlgebraProperties
