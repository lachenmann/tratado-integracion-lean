import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Capítulo 3, Sección 3.5 — La integral de Riemann–Stieltjes y las funciones de variación acotada

Certificación en nivel `lean-structural` de los ocho resultados de §3.5 de `TINT-C03 v1.0.0`
(`choice-use: none` en todos los nodos):

- `TINT-DEF-00010`: Integral de Riemann–Stieltjes (por refinamiento) y sumas de Darboux–Stieltjes.
- `TINT-PRO-00017`: Unicidad, bilinealidad, casos degenerados y criterio de Darboux–Stieltjes.
- `TINT-THM-00016`: Existencia para continuas, reducción a Riemann (`C¹`) y masas puntuales (`H_c`).
- `TINT-THM-00017`: Integración por partes para la integral de Riemann–Stieltjes.
- `TINT-DEF-00011`: Variación sobre una partición, variación total y espacio `BV([a, b])`.
- `TINT-PRO-00018`: Acotación, monotonía/Lipschitz, linealidad y aditividad de la variación total.
- `TINT-THM-00018`: Teorema de descomposición de Jordan y extensión de Riemann–Stieltjes a `BV`.
- `TINT-CEX-00009`: Discontinuidad común en `1/2` y contraste unilateral (refinamiento vs. malla).

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter3.RiemannStieltjes

open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties

/-! ### Lemas auxiliares telescópicos para cualquier función `α` sobre una partición -/

private lemma sum_filter_alpha_Ico {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (α : ℝ → ℝ) :
    ∀ (m l : ℕ), (hlm : l ≤ m) → (hm : m ≤ P.n) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m),
        (α (P.rightPt k) - α (P.leftPt k)) =
      α (P.pts ⟨m, by omega⟩) - α (P.pts ⟨l, by omega⟩) := by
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
      have hL : P.leftPt km = P.pts ⟨m, by omega⟩ := rfl
      have hR : P.rightPt km = P.pts ⟨m + 1, by omega⟩ := rfl
      rw [hL, hR]; ring
    · have hl_eq : l = m + 1 := by omega
      subst hl_eq
      have hemp : Finset.univ.filter (fun k : Fin P.n => m + 1 ≤ k.val ∧ k.val < m + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, sub_self]

private lemma sum_alpha_telescope {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (α : ℝ → ℝ) :
    ∑ k : Fin P.n, (α (P.rightPt k) - α (P.leftPt k)) = α b - α a := by
  have hall : (Finset.univ : Finset (Fin P.n)) =
      Finset.univ.filter (fun k : Fin P.n => 0 ≤ k.val ∧ k.val < P.n) := by
    ext k; simp
  rw [hall, sum_filter_alpha_Ico P α P.n 0 (Nat.zero_le _) le_rfl]
  have h0 : (⟨0, by omega⟩ : Fin (P.n + 1)) = 0 := rfl
  have hlast : (⟨P.n, by omega⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
  rw [h0, hlast, P.pts_zero, P.pts_last]

private lemma sum_alpha_fiber {a b : ℝ} {hab : a < b}
    {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P') (α : ℝ → ℝ) (k : Fin P.n) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin P'.n => TINT_LEM_00003_coverIdx hRef k' = k),
      (α (P'.rightPt k') - α (P'.leftPt k')) =
    α (P.rightPt k) - α (P.leftPt k) := by
  obtain ⟨il, hil⟩ := P'.exists_pts_eq (hRef (P.pts_mem k.castSucc))
  obtain ⟨ir, hir⟩ := P'.exists_pts_eq (hRef (P.pts_mem k.succ))
  have hilr : il < ir :=
    P'.pts_strictMono.lt_iff_lt.mp (by rw [hil, hir]; exact P.leftPt_lt_rightPt k)
  have hfilt :
      Finset.univ.filter (fun k' : Fin P'.n => TINT_LEM_00003_coverIdx hRef k' = k) =
      Finset.univ.filter (fun k' : Fin P'.n => il.val ≤ k'.val ∧ k'.val < ir.val) := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro heq
      have hspec := TINT_LEM_00003_coverIdx_spec hRef k'
      rw [heq] at hspec
      have h1 : P'.pts il ≤ P'.pts k'.castSucc := by rw [hil]; exact hspec.1
      have h2 : P'.pts k'.succ ≤ P'.pts ir := by rw [hir]; exact hspec.2
      exact ⟨P'.pts_strictMono.le_iff_le.mp h1, P'.pts_strictMono.le_iff_le.mp h2⟩
    · rintro ⟨h1, h2⟩
      refine TINT_LEM_00003_coverIdx_unique hRef k' k ?_ ?_
      · change P.pts k.castSucc ≤ P'.pts k'.castSucc
        rw [← hil]; exact P'.pts_strictMono.monotone (by simp [Fin.le_def]; exact h1)
      · change P'.pts k'.succ ≤ P.pts k.succ
        rw [← hir]; exact P'.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
  rw [hfilt, sum_filter_alpha_Ico P' α ir.val il.val (le_of_lt hilr) (Nat.le_of_lt_succ ir.isLt)]
  have h1 : P'.pts ⟨ir.val, by omega⟩ = P.rightPt k := hir
  have h2 : P'.pts ⟨il.val, by omega⟩ = P.leftPt k := hil
  rw [h1, h2]

/-! ### `TINT-DEF-00010` (§3.5.1): Integral de Riemann–Stieltjes y sumas de Darboux–Stieltjes -/

/-- Suma de Riemann–Stieltjes `R(f, α, P, ξ) = ∑_k f(ξ_k) (α(x_k) - α(x_{k-1}))`. -/
noncomputable def TINT_DEF_00010_rsSum {a b : ℝ} {hab : a < b}
    (f α : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) : ℝ :=
  ∑ k : Fin P.n, f (tag.ξ k) * (α (P.rightPt k) - α (P.leftPt k))

/-- Relación `∫_a^b f dα = I` en el sentido de refinamiento de Riemann–Stieltjes. -/
def TINT_DEF_00010_HasRSIntegral {a b : ℝ} (hab : a < b) (f α : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ ε > 0, ∃ P₀ : TINT_DEF_00003_Partition a b hab,
    ∀ (P : TINT_DEF_00003_Partition a b hab), P₀.Refines P →
      ∀ (tag : TINT_DEF_00003_Tag P), |TINT_DEF_00010_rsSum f α P tag - I| < ε

/-- Espacio `ℛ(α; [a, b])` de funciones Riemann–Stieltjes integrables respecto de `α`. -/
def TINT_DEF_00010_RSIntegrable {a b : ℝ} (hab : a < b) (f α : ℝ → ℝ) : Prop :=
  ∃ I : ℝ, TINT_DEF_00010_HasRSIntegral hab f α I

open Classical in
/-- Valor `∫_a^b f dα` de la integral de Riemann–Stieltjes. -/
noncomputable def TINT_DEF_00010_rsIntegral {a b : ℝ} (hab : a < b) (f α : ℝ → ℝ) : ℝ :=
  if h : TINT_DEF_00010_RSIntegrable hab f α then h.choose else 0

/-- Sumas inferior y superior de Darboux–Stieltjes `s(f, α, P)` y `S(f, α, P)`. -/
noncomputable def TINT_DEF_00010_dsLowerSum {a b : ℝ} {hab : a < b}
    (f α : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) : ℝ :=
  ∑ k : Fin P.n, TINT_DEF_00004_subInf f P k * (α (P.rightPt k) - α (P.leftPt k))

noncomputable def TINT_DEF_00010_dsUpperSum {a b : ℝ} {hab : a < b}
    (f α : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) : ℝ :=
  ∑ k : Fin P.n, TINT_DEF_00004_subSup f P k * (α (P.rightPt k) - α (P.leftPt k))

/-! ### `TINT-PRO-00017` (§3.5.2): Unicidad, bilinealidad, casos degenerados y Darboux–Stieltjes -/

/-- `TINT-PRO-00017` (Parte 1a): Unicidad de la integral de Riemann–Stieltjes. -/
theorem TINT_PRO_00017_unique {a b : ℝ} {hab : a < b} {f α : ℝ → ℝ} {I₁ I₂ : ℝ}
    (h₁ : TINT_DEF_00010_HasRSIntegral hab f α I₁)
    (h₂ : TINT_DEF_00010_HasRSIntegral hab f α I₂) : I₁ = I₂ := by
  by_contra hne
  have hpos : 0 < |I₁ - I₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨P₁, hP₁⟩ := h₁ (|I₁ - I₂| / 2) (by linarith)
  obtain ⟨P₂, hP₂⟩ := h₂ (|I₁ - I₂| / 2) (by linarith)
  let Pstar := TINT_LEM_00003_commonRefinement P₁ P₂
  let ξ := TINT_DEF_00003_leftTag Pstar
  have e1 := hP₁ Pstar Finset.subset_union_left ξ
  have e2 := hP₂ Pstar Finset.subset_union_right ξ
  have htri : |I₁ - I₂| ≤ |TINT_DEF_00010_rsSum f α Pstar ξ - I₁| +
      |TINT_DEF_00010_rsSum f α Pstar ξ - I₂| := by
    have : I₁ - I₂ = -(TINT_DEF_00010_rsSum f α Pstar ξ - I₁) +
        (TINT_DEF_00010_rsSum f α Pstar ξ - I₂) := by ring
    rw [this]
    calc |-(TINT_DEF_00010_rsSum f α Pstar ξ - I₁) + (TINT_DEF_00010_rsSum f α Pstar ξ - I₂)|
        ≤ |-(TINT_DEF_00010_rsSum f α Pstar ξ - I₁)| + |TINT_DEF_00010_rsSum f α Pstar ξ - I₂| :=
          abs_add_le _ _
      _ = |TINT_DEF_00010_rsSum f α Pstar ξ - I₁| + |TINT_DEF_00010_rsSum f α Pstar ξ - I₂| := by
          rw [abs_neg]
  linarith

lemma hasRSIntegral_iff_eq {a b : ℝ} {hab : a < b} {f α : ℝ → ℝ} {I : ℝ}
    (h : TINT_DEF_00010_HasRSIntegral hab f α I) :
    TINT_DEF_00010_rsIntegral hab f α = I := by
  have hint : TINT_DEF_00010_RSIntegrable hab f α := ⟨I, h⟩
  unfold TINT_DEF_00010_rsIntegral
  rw [dif_pos hint]
  exact TINT_PRO_00017_unique hint.choose_spec h

lemma rsIntegral_spec {a b : ℝ} {hab : a < b} {f α : ℝ → ℝ}
    (h : TINT_DEF_00010_RSIntegrable hab f α) :
    TINT_DEF_00010_HasRSIntegral hab f α (TINT_DEF_00010_rsIntegral hab f α) := by
  unfold TINT_DEF_00010_rsIntegral
  rw [dif_pos h]
  exact h.choose_spec

/-- `TINT-PRO-00017` (Parte 1b): Casos degenerados (`f ≡ 0` o `α` constante en `[a, b]`). -/
theorem TINT_PRO_00017_zero_fun {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf0 : ∀ x ∈ Set.Icc a b, f x = 0) :
    TINT_DEF_00010_RSIntegrable hab f α ∧ TINT_DEF_00010_rsIntegral hab f α = 0 := by
  have h : TINT_DEF_00010_HasRSIntegral hab f α 0 := by
    intro ε hε
    refine ⟨TINT_LEM_00003_equidistant hab 1 Nat.one_pos, fun P _ ξ => ?_⟩
    have hsum0 : TINT_DEF_00010_rsSum f α P ξ = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [hf0 (ξ.ξ k) (P.subinterval_subset_Icc k (ξ.mem_sub k)), zero_mul]
    rw [hsum0, sub_zero, abs_zero]; exact hε
  exact ⟨⟨0, h⟩, hasRSIntegral_iff_eq h⟩

theorem TINT_PRO_00017_const_integrator {a b c : ℝ} (hab : a < b) (f : ℝ → ℝ) {α : ℝ → ℝ}
    (hα : ∀ x ∈ Set.Icc a b, α x = c) :
    TINT_DEF_00010_RSIntegrable hab f α ∧ TINT_DEF_00010_rsIntegral hab f α = 0 := by
  have h : TINT_DEF_00010_HasRSIntegral hab f α 0 := by
    intro ε hε
    refine ⟨TINT_LEM_00003_equidistant hab 1 Nat.one_pos, fun P _ ξ => ?_⟩
    have hsum0 : TINT_DEF_00010_rsSum f α P ξ = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hL := hα (P.leftPt k) (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        have hR := hα (P.rightPt k) (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        rw [hL, hR, sub_self, mul_zero]
    rw [hsum0, sub_zero, abs_zero]; exact hε
  exact ⟨⟨0, h⟩, hasRSIntegral_iff_eq h⟩

/-- `TINT-PRO-00017` (Parte 2): Bilinealidad en `(f, α)`. -/
theorem TINT_PRO_00017_add_left {a b : ℝ} {hab : a < b} {f g α : ℝ → ℝ}
    (hf : TINT_DEF_00010_RSIntegrable hab f α) (hg : TINT_DEF_00010_RSIntegrable hab g α) :
    TINT_DEF_00010_RSIntegrable hab (fun x => f x + g x) α ∧
    TINT_DEF_00010_rsIntegral hab (fun x => f x + g x) α =
      TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab g α := by
  have h : TINT_DEF_00010_HasRSIntegral hab (fun x => f x + g x) α
      (TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab g α) := by
    intro ε hε
    obtain ⟨P₁, hP₁⟩ := rsIntegral_spec hf (ε / 2) (by linarith)
    obtain ⟨P₂, hP₂⟩ := rsIntegral_spec hg (ε / 2) (by linarith)
    refine ⟨TINT_LEM_00003_commonRefinement P₁ P₂, fun P hRef ξ => ?_⟩
    have hsum : TINT_DEF_00010_rsSum (fun x => f x + g x) α P ξ =
        TINT_DEF_00010_rsSum f α P ξ + TINT_DEF_00010_rsSum g α P ξ := by
      unfold TINT_DEF_00010_rsSum; simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsum]
    have e1 := hP₁ P (Finset.subset_union_left.trans hRef) ξ
    have e2 := hP₂ P (Finset.subset_union_right.trans hRef) ξ
    have hrew : (TINT_DEF_00010_rsSum f α P ξ + TINT_DEF_00010_rsSum g α P ξ) -
        (TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab g α) =
        (TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00010_rsIntegral hab f α) +
        (TINT_DEF_00010_rsSum g α P ξ - TINT_DEF_00010_rsIntegral hab g α) := by ring
    rw [hrew]
    linarith [abs_add_le (TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00010_rsIntegral hab f α)
      (TINT_DEF_00010_rsSum g α P ξ - TINT_DEF_00010_rsIntegral hab g α)]
  exact ⟨⟨_, h⟩, hasRSIntegral_iff_eq h⟩

theorem TINT_PRO_00017_smul_left {a b : ℝ} {hab : a < b} (c : ℝ) {f α : ℝ → ℝ}
    (hf : TINT_DEF_00010_RSIntegrable hab f α) :
    TINT_DEF_00010_RSIntegrable hab (fun x => c * f x) α ∧
    TINT_DEF_00010_rsIntegral hab (fun x => c * f x) α = c * TINT_DEF_00010_rsIntegral hab f α := by
  have h : TINT_DEF_00010_HasRSIntegral hab (fun x => c * f x) α (c * TINT_DEF_00010_rsIntegral hab f α) := by
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hf (ε / (|c| + 1)) (by positivity)
    refine ⟨P₀, fun P hRef ξ => ?_⟩
    have hsum : TINT_DEF_00010_rsSum (fun x => c * f x) α P ξ = c * TINT_DEF_00010_rsSum f α P ξ := by
      unfold TINT_DEF_00010_rsSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, ← mul_sub, abs_mul]
    have e1 := hP₀ P hRef ξ
    have h1 : |c| * |TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00010_rsIntegral hab f α| ≤
        |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (le_of_lt e1) (abs_nonneg c)
    have h2 : |c| * (ε / (|c| + 1)) < ε := by
      have hpos : 0 < |c| + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  exact ⟨⟨_, h⟩, hasRSIntegral_iff_eq h⟩

theorem TINT_PRO_00017_add_right {a b : ℝ} {hab : a < b} {f α β : ℝ → ℝ}
    (hα : TINT_DEF_00010_RSIntegrable hab f α) (hβ : TINT_DEF_00010_RSIntegrable hab f β) :
    TINT_DEF_00010_RSIntegrable hab f (fun x => α x + β x) ∧
    TINT_DEF_00010_rsIntegral hab f (fun x => α x + β x) =
      TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab f β := by
  have h : TINT_DEF_00010_HasRSIntegral hab f (fun x => α x + β x)
      (TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab f β) := by
    intro ε hε
    obtain ⟨P₁, hP₁⟩ := rsIntegral_spec hα (ε / 2) (by linarith)
    obtain ⟨P₂, hP₂⟩ := rsIntegral_spec hβ (ε / 2) (by linarith)
    refine ⟨TINT_LEM_00003_commonRefinement P₁ P₂, fun P hRef ξ => ?_⟩
    have hsum : TINT_DEF_00010_rsSum f (fun x => α x + β x) P ξ =
        TINT_DEF_00010_rsSum f α P ξ + TINT_DEF_00010_rsSum f β P ξ := by
      unfold TINT_DEF_00010_rsSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have e1 := hP₁ P (Finset.subset_union_left.trans hRef) ξ
    have e2 := hP₂ P (Finset.subset_union_right.trans hRef) ξ
    have hrew : (TINT_DEF_00010_rsSum f α P ξ + TINT_DEF_00010_rsSum f β P ξ) -
        (TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab f β) =
        (TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00010_rsIntegral hab f α) +
        (TINT_DEF_00010_rsSum f β P ξ - TINT_DEF_00010_rsIntegral hab f β) := by ring
    rw [hrew]
    linarith [abs_add_le (TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00010_rsIntegral hab f α)
      (TINT_DEF_00010_rsSum f β P ξ - TINT_DEF_00010_rsIntegral hab f β)]
  exact ⟨⟨_, h⟩, hasRSIntegral_iff_eq h⟩

theorem TINT_PRO_00017_smul_right {a b : ℝ} {hab : a < b} (c : ℝ) {f α : ℝ → ℝ}
    (hα : TINT_DEF_00010_RSIntegrable hab f α) :
    TINT_DEF_00010_RSIntegrable hab f (fun x => c * α x) ∧
    TINT_DEF_00010_rsIntegral hab f (fun x => c * α x) = c * TINT_DEF_00010_rsIntegral hab f α := by
  have h : TINT_DEF_00010_HasRSIntegral hab f (fun x => c * α x) (c * TINT_DEF_00010_rsIntegral hab f α) := by
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hα (ε / (|c| + 1)) (by positivity)
    refine ⟨P₀, fun P hRef ξ => ?_⟩
    have hsum : TINT_DEF_00010_rsSum f (fun x => c * α x) P ξ = c * TINT_DEF_00010_rsSum f α P ξ := by
      unfold TINT_DEF_00010_rsSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, ← mul_sub, abs_mul]
    have e1 := hP₀ P hRef ξ
    have h1 : |c| * |TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00010_rsIntegral hab f α| ≤
        |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (le_of_lt e1) (abs_nonneg c)
    have h2 : |c| * (ε / (|c| + 1)) < ε := by
      have hpos : 0 < |c| + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  exact ⟨⟨_, h⟩, hasRSIntegral_iff_eq h⟩

/-- `TINT-PRO-00017` (Parte 3): Encierro, monotonía bajo refinamiento y criterio de
Darboux–Stieltjes para `α` no decreciente. -/
theorem TINT_PRO_00017_ds_criterion {a b m M : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    (∀ (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P),
      TINT_DEF_00010_dsLowerSum f α P ≤ TINT_DEF_00010_rsSum f α P ξ ∧
      TINT_DEF_00010_rsSum f α P ξ ≤ TINT_DEF_00010_dsUpperSum f α P) ∧
    (∀ {P P' : TINT_DEF_00003_Partition a b hab}, P.Refines P' →
      TINT_DEF_00010_dsLowerSum f α P ≤ TINT_DEF_00010_dsLowerSum f α P' ∧
      TINT_DEF_00010_dsLowerSum f α P' ≤ TINT_DEF_00010_dsUpperSum f α P' ∧
      TINT_DEF_00010_dsUpperSum f α P' ≤ TINT_DEF_00010_dsUpperSum f α P) ∧
    (TINT_DEF_00010_RSIntegrable hab f α ↔
      ∀ ε > 0, ∃ P : TINT_DEF_00003_Partition a b hab,
        TINT_DEF_00010_dsUpperSum f α P - TINT_DEF_00010_dsLowerSum f α P < ε) ∧
    (TINT_DEF_00010_RSIntegrable hab f α →
      TINT_DEF_00010_rsIntegral hab f α = sSup (Set.range (TINT_DEF_00010_dsLowerSum (hab := hab) f α)) ∧
      TINT_DEF_00010_rsIntegral hab f α = sInf (Set.range (TINT_DEF_00010_dsUpperSum (hab := hab) f α))) := by
  have hΔ_nonneg : ∀ (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n),
      0 ≤ α (P.rightPt k) - α (P.leftPt k) := fun P k =>
    sub_nonneg.mpr (hα
      (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
      (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
      (le_of_lt (P.leftPt_lt_rightPt k)))
  have hsand : ∀ (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P),
      TINT_DEF_00010_dsLowerSum f α P ≤ TINT_DEF_00010_rsSum f α P ξ ∧
      TINT_DEF_00010_rsSum f α P ξ ≤ TINT_DEF_00010_dsUpperSum f α P := by
    intro P ξ
    constructor
    · refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hΔ_nonneg P k)
      have hbb : BddBelow (f '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).1⟩
      exact csInf_le hbb ⟨ξ.ξ k, ξ.mem_sub k, rfl⟩
    · refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hΔ_nonneg P k)
      have hba : BddAbove (f '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).2⟩
      exact le_csSup hba ⟨ξ.ξ k, ξ.mem_sub k, rfl⟩
  have hmono : ∀ {P P' : TINT_DEF_00003_Partition a b hab}, P.Refines P' →
      TINT_DEF_00010_dsLowerSum f α P ≤ TINT_DEF_00010_dsLowerSum f α P' ∧
      TINT_DEF_00010_dsLowerSum f α P' ≤ TINT_DEF_00010_dsUpperSum f α P' ∧
      TINT_DEF_00010_dsUpperSum f α P' ≤ TINT_DEF_00010_dsUpperSum f α P := by
    intro P P' hRef
    classical
    have hlow : TINT_DEF_00010_dsLowerSum f α P ≤ TINT_DEF_00010_dsLowerSum f α P' := by
      unfold TINT_DEF_00010_dsLowerSum
      rw [← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRef) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← sum_alpha_fiber hRef α k, Finset.mul_sum]
      refine Finset.sum_le_sum fun k' hk' => ?_
      have hck : TINT_LEM_00003_coverIdx hRef k' = k := (Finset.mem_filter.mp hk').2
      refine mul_le_mul_of_nonneg_right ?_ (hΔ_nonneg P' k')
      have hbb : BddBelow (f '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).1⟩
      have hne' : (f '' Set.Icc (P'.leftPt k') (P'.rightPt k')).Nonempty :=
        ⟨f (P'.leftPt k'), P'.leftPt k', ⟨le_rfl, le_of_lt (P'.leftPt_lt_rightPt k')⟩, rfl⟩
      have hspec := TINT_LEM_00003_coverIdx_spec hRef k'
      rw [hck] at hspec
      exact csInf_le_csInf hbb hne' (Set.image_mono (Set.Icc_subset_Icc hspec.1 hspec.2))
    have hup : TINT_DEF_00010_dsUpperSum f α P' ≤ TINT_DEF_00010_dsUpperSum f α P := by
      unfold TINT_DEF_00010_dsUpperSum
      rw [← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRef) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← sum_alpha_fiber hRef α k, Finset.mul_sum]
      refine Finset.sum_le_sum fun k' hk' => ?_
      have hck : TINT_LEM_00003_coverIdx hRef k' = k := (Finset.mem_filter.mp hk').2
      refine mul_le_mul_of_nonneg_right ?_ (hΔ_nonneg P' k')
      have hba : BddAbove (f '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).2⟩
      have hne' : (f '' Set.Icc (P'.leftPt k') (P'.rightPt k')).Nonempty :=
        ⟨f (P'.leftPt k'), P'.leftPt k', ⟨le_rfl, le_of_lt (P'.leftPt_lt_rightPt k')⟩, rfl⟩
      have hspec := TINT_LEM_00003_coverIdx_spec hRef k'
      rw [hck] at hspec
      exact csSup_le_csSup hba hne' (Set.image_mono (Set.Icc_subset_Icc hspec.1 hspec.2))
    have hmid := hsand P' (TINT_DEF_00003_leftTag P')
    exact ⟨hlow, le_trans hmid.1 hmid.2, hup⟩
  have hsep : ∀ P₁ P₂ : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00010_dsLowerSum f α P₁ ≤ TINT_DEF_00010_dsUpperSum f α P₂ := by
    intro P₁ P₂
    let Pstar := TINT_LEM_00003_commonRefinement P₁ P₂
    have h1 := hmono (P := P₁) (P' := Pstar) Finset.subset_union_left
    have h2 := hmono (P := P₂) (P' := Pstar) Finset.subset_union_right
    linarith [h1.1, h1.2.1, h2.2.2]
  let Pdef := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
  have hbaL : BddAbove (Set.range (TINT_DEF_00010_dsLowerSum (hab := hab) f α)) :=
    ⟨TINT_DEF_00010_dsUpperSum f α Pdef, by rintro _ ⟨P, rfl⟩; exact hsep P Pdef⟩
  have hbbU : BddBelow (Set.range (TINT_DEF_00010_dsUpperSum (hab := hab) f α)) :=
    ⟨TINT_DEF_00010_dsLowerSum f α Pdef, by rintro _ ⟨P, rfl⟩; exact hsep Pdef P⟩
  set IL := sSup (Set.range (TINT_DEF_00010_dsLowerSum (hab := hab) f α))
  set IU := sInf (Set.range (TINT_DEF_00010_dsUpperSum (hab := hab) f α))
  have hIL_le_IU : IL ≤ IU := by
    refine le_csInf ⟨_, Pdef, rfl⟩ ?_
    rintro _ ⟨P₂, rfl⟩
    refine csSup_le ⟨_, Pdef, rfl⟩ ?_
    rintro _ ⟨P₁, rfl⟩
    exact hsep P₁ P₂
  -- Aproximación por etiquetas en cada partición `P`
  have htag_approx : ∀ (P : TINT_DEF_00003_Partition a b hab) {δ : ℝ}, 0 < δ →
      ∃ ξL ξU : TINT_DEF_00003_Tag P,
        TINT_DEF_00010_rsSum f α P ξL < TINT_DEF_00010_dsLowerSum f α P + δ ∧
        TINT_DEF_00010_dsUpperSum f α P - δ < TINT_DEF_00010_rsSum f α P ξU := by
    intro P δ hδ
    have hn_pos : (0 : ℝ) < P.n := by exact_mod_cast P.n_pos
    have hexL : ∀ k : Fin P.n, ∃ t ∈ Set.Icc (P.leftPt k) (P.rightPt k),
        f t * (α (P.rightPt k) - α (P.leftPt k)) <
          TINT_DEF_00004_subInf f P k * (α (P.rightPt k) - α (P.leftPt k)) + δ / (P.n : ℝ) := by
      intro k
      by_cases hΔ0 : α (P.rightPt k) - α (P.leftPt k) = 0
      · exact ⟨P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, by rw [hΔ0]; simp; positivity⟩
      · have hΔpos : 0 < α (P.rightPt k) - α (P.leftPt k) :=
          lt_of_le_of_ne (hΔ_nonneg P k) (Ne.symm hΔ0)
        have hne : (f '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
          ⟨f (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
        obtain ⟨_, ⟨t, ht, rfl⟩, hft⟩ := exists_lt_of_csInf_lt hne
          (by have : 0 < δ / ((P.n : ℝ) * (α (P.rightPt k) - α (P.leftPt k))) := by positivity
              linarith : TINT_DEF_00004_subInf f P k < TINT_DEF_00004_subInf f P k +
                δ / ((P.n : ℝ) * (α (P.rightPt k) - α (P.leftPt k))))
        refine ⟨t, ht, ?_⟩
        have h1 := mul_lt_mul_of_pos_right hft hΔpos
        have h2 : (TINT_DEF_00004_subInf f P k + δ / ((P.n : ℝ) * (α (P.rightPt k) - α (P.leftPt k)))) *
            (α (P.rightPt k) - α (P.leftPt k)) =
            TINT_DEF_00004_subInf f P k * (α (P.rightPt k) - α (P.leftPt k)) + δ / (P.n : ℝ) := by
          field_simp
        linarith
    have hexU : ∀ k : Fin P.n, ∃ t ∈ Set.Icc (P.leftPt k) (P.rightPt k),
        TINT_DEF_00004_subSup f P k * (α (P.rightPt k) - α (P.leftPt k)) - δ / (P.n : ℝ) <
          f t * (α (P.rightPt k) - α (P.leftPt k)) := by
      intro k
      by_cases hΔ0 : α (P.rightPt k) - α (P.leftPt k) = 0
      · exact ⟨P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, by rw [hΔ0]; simp; positivity⟩
      · have hΔpos : 0 < α (P.rightPt k) - α (P.leftPt k) :=
          lt_of_le_of_ne (hΔ_nonneg P k) (Ne.symm hΔ0)
        have hne : (f '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
          ⟨f (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
        obtain ⟨_, ⟨t, ht, rfl⟩, hft⟩ := exists_lt_of_lt_csSup hne
          (by have : 0 < δ / ((P.n : ℝ) * (α (P.rightPt k) - α (P.leftPt k))) := by positivity
              linarith : TINT_DEF_00004_subSup f P k -
                δ / ((P.n : ℝ) * (α (P.rightPt k) - α (P.leftPt k))) < TINT_DEF_00004_subSup f P k)
        refine ⟨t, ht, ?_⟩
        have h1 := mul_lt_mul_of_pos_right hft hΔpos
        have h2 : (TINT_DEF_00004_subSup f P k - δ / ((P.n : ℝ) * (α (P.rightPt k) - α (P.leftPt k)))) *
            (α (P.rightPt k) - α (P.leftPt k)) =
            TINT_DEF_00004_subSup f P k * (α (P.rightPt k) - α (P.leftPt k)) - δ / (P.n : ℝ) := by
          field_simp
        linarith
    let ξL : TINT_DEF_00003_Tag P := ⟨fun k => (hexL k).choose, fun k => (hexL k).choose_spec.1⟩
    let ξU : TINT_DEF_00003_Tag P := ⟨fun k => (hexU k).choose, fun k => (hexU k).choose_spec.1⟩
    have hne_fin : (Finset.univ : Finset (Fin P.n)).Nonempty := ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩
    have hsum_δ : ∑ _k : Fin P.n, (δ / (P.n : ℝ)) = δ := by
      simp [Finset.sum_const, nsmul_eq_mul]; field_simp
    refine ⟨ξL, ξU, ?_, ?_⟩
    · calc TINT_DEF_00010_rsSum f α P ξL
          < ∑ k : Fin P.n, (TINT_DEF_00004_subInf f P k * (α (P.rightPt k) - α (P.leftPt k)) + δ / (P.n : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hne_fin fun k _ => (hexL k).choose_spec.2
        _ = TINT_DEF_00010_dsLowerSum f α P + δ := by rw [Finset.sum_add_distrib, hsum_δ]; rfl
    · calc TINT_DEF_00010_dsUpperSum f α P - δ
          = ∑ k : Fin P.n, (TINT_DEF_00004_subSup f P k * (α (P.rightPt k) - α (P.leftPt k)) - δ / (P.n : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_δ]; rfl
        _ < TINT_DEF_00010_rsSum f α P ξU :=
            Finset.sum_lt_sum_of_nonempty hne_fin fun k _ => (hexU k).choose_spec.2
  have hiff : TINT_DEF_00010_RSIntegrable hab f α ↔
      ∀ ε > 0, ∃ P : TINT_DEF_00003_Partition a b hab,
        TINT_DEF_00010_dsUpperSum f α P - TINT_DEF_00010_dsLowerSum f α P < ε := by
    constructor
    · rintro ⟨I, hI⟩ ε hε
      obtain ⟨P₀, hP₀⟩ := hI (ε / 4) (by linarith)
      obtain ⟨ξL, ξU, hL, hU⟩ := htag_approx P₀ (δ := ε / 4) (by linarith)
      have eL := abs_lt.mp (hP₀ P₀ (Finset.Subset.refl _) ξL)
      have eU := abs_lt.mp (hP₀ P₀ (Finset.Subset.refl _) ξU)
      exact ⟨P₀, by linarith⟩
    · intro hcrit
      have hIL_eq_IU : IL = IU := by
        apply le_antisymm hIL_le_IU
        by_contra hlt; push Not at hlt
        obtain ⟨P, hP⟩ := hcrit (IU - IL) (by linarith)
        have h1 : TINT_DEF_00010_dsLowerSum f α P ≤ IL := le_csSup hbaL ⟨P, rfl⟩
        have h2 : IU ≤ TINT_DEF_00010_dsUpperSum f α P := csInf_le hbbU ⟨P, rfl⟩
        linarith
      refine ⟨IL, fun ε hε => ?_⟩
      obtain ⟨P₀, hP₀⟩ := hcrit ε hε
      refine ⟨P₀, fun P hRef ξ => ?_⟩
      have hm := hmono hRef
      have hs := hsand P ξ
      have h1 : TINT_DEF_00010_dsLowerSum f α P ≤ IL := le_csSup hbaL ⟨P, rfl⟩
      have h2 : IL ≤ TINT_DEF_00010_dsUpperSum f α P := hIL_eq_IU ▸ csInf_le hbbU ⟨P, rfl⟩
      rw [abs_lt]; constructor <;> linarith
  refine ⟨hsand, hmono, hiff, fun hint => ?_⟩
  have hcrit := hiff.mp hint
  have hIL_eq_IU : IL = IU := by
    apply le_antisymm hIL_le_IU
    by_contra hlt; push Not at hlt
    obtain ⟨P, hP⟩ := hcrit (IU - IL) (by linarith)
    have h1 : TINT_DEF_00010_dsLowerSum f α P ≤ IL := le_csSup hbaL ⟨P, rfl⟩
    have h2 : IU ≤ TINT_DEF_00010_dsUpperSum f α P := csInf_le hbbU ⟨P, rfl⟩
    linarith
  have hHasIL : TINT_DEF_00010_HasRSIntegral hab f α IL := by
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := hcrit ε hε
    refine ⟨P₀, fun P hRef ξ => ?_⟩
    have hm := hmono hRef
    have hs := hsand P ξ
    have h1 : TINT_DEF_00010_dsLowerSum f α P ≤ IL := le_csSup hbaL ⟨P, rfl⟩
    have h2 : IL ≤ TINT_DEF_00010_dsUpperSum f α P := hIL_eq_IU ▸ csInf_le hbbU ⟨P, rfl⟩
    rw [abs_lt]; constructor <;> linarith
  have heq := hasRSIntegral_iff_eq hHasIL
  exact ⟨heq, heq.trans hIL_eq_IU⟩

/-- `TINT-PRO-00017` (Caso `α = id`): Recuperación exacta de la integral de Riemann `ℛ([a, b])`. -/
theorem TINT_PRO_00017_id_eq_riemann {a b m M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hbd : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    (TINT_DEF_00010_RSIntegrable hab f id ↔ f ∈ TINT_NOT_00002_RiemannSet hab) ∧
    (f ∈ TINT_NOT_00002_RiemannSet hab →
      TINT_DEF_00010_rsIntegral hab f id = TINT_NOT_00002_integral hab f) := by
  have hcrit := TINT_PRO_00017_ds_criterion hab (α := id) (fun _ _ _ _ h => h) hbd
  have hlow_eq : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00010_dsLowerSum f id P = TINT_DEF_00004_lowerSum f P := fun _ => rfl
  have hup_eq : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00010_dsUpperSum f id P = TINT_DEF_00004_upperSum f P := fun _ => rfl
  have hiff : TINT_DEF_00010_RSIntegrable hab f id ↔ f ∈ TINT_NOT_00002_RiemannSet hab := by
    rw [hcrit.2.2.1, TINT_THM_00006_darboux_criterion hab hbd]
    simp_rw [hlow_eq, hup_eq]
  refine ⟨hiff, fun hf => ?_⟩
  have h1 := (hcrit.2.2.2 (hiff.mpr hf)).1
  exact h1

/-! ### `TINT-THM-00016` (§3.5.3): Existencia para continuas, reducción `C¹` y masas puntuales -/

/-- `TINT-THM-00016` (Parte 1): Toda función continua en `[a, b]` es Riemann–Stieltjes integrable
respecto de todo integrador no decreciente `α`. -/
theorem TINT_THM_00016_continuous_integrable {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    TINT_DEF_00010_RSIntegrable hab f α := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hf).isBounded.subset_closedBall (0 : ℝ)
  have hbd : ∀ x ∈ Set.Icc a b, -R ≤ f x ∧ f x ≤ R := fun x hx =>
    abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨x, hx, rfl⟩)
  by_cases hconst : α b = α a
  · refine (TINT_PRO_00017_const_integrator hab f (c := α a) ?_).1
    intro x hx
    have h1 := hα ⟨le_rfl, le_of_lt hab⟩ hx hx.1
    have h2 := hα hx ⟨le_of_lt hab, le_rfl⟩ hx.2
    linarith
  · have hα_pos : 0 < α b - α a :=
      lt_of_le_of_ne (sub_nonneg.mpr (hα ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))
        (Ne.symm (sub_ne_zero.mpr hconst))
    rw [(TINT_PRO_00017_ds_criterion hab hα hbd).2.2.1]
    intro ε hε
    have hunif : UniformContinuousOn f (Set.Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ, hδspec⟩ := hunif (ε / (2 * (α b - α a))) (by positivity)
    obtain ⟨m, hm, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt hab hδ
    let P := TINT_LEM_00003_equidistant hab m hm
    refine ⟨P, ?_⟩
    have hosc : ∀ k : Fin P.n,
        TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k ≤ ε / (2 * (α b - α a)) := by
      intro k
      have hne : (f '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
        ⟨f (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
      have hbb : BddBelow (f '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨-R, by rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).1⟩
      have hle_diff : ∀ x ∈ Set.Icc (P.leftPt k) (P.rightPt k),
          ∀ y ∈ Set.Icc (P.leftPt k) (P.rightPt k), f x - f y ≤ ε / (2 * (α b - α a)) := by
        intro x hx y hy
        have hdist : dist x y < δ := by
          rw [Real.dist_eq, abs_lt]
          have hw : P.width k < δ := lt_of_le_of_lt (P.width_le_mesh k) hmesh
          dsimp only [TINT_DEF_00003_Partition.width] at hw
          exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        have hfdist := hδspec x (P.subinterval_subset_Icc k hx) y (P.subinterval_subset_Icc k hy) hdist
        rw [Real.dist_eq] at hfdist
        exact le_of_lt (lt_of_le_of_lt (le_abs_self _) hfdist)
      have hsup_le : TINT_DEF_00004_subSup f P k ≤ TINT_DEF_00004_subInf f P k + ε / (2 * (α b - α a)) := by
        refine csSup_le hne ?_
        rintro _ ⟨x, hx, rfl⟩
        have hsub : f x - ε / (2 * (α b - α a)) ≤ TINT_DEF_00004_subInf f P k := by
          refine le_csInf hne ?_
          rintro _ ⟨y, hy, rfl⟩
          linarith [hle_diff x hx y hy]
        linarith
      linarith
    have hΔ_nn : ∀ k : Fin P.n, 0 ≤ α (P.rightPt k) - α (P.leftPt k) := fun k =>
      sub_nonneg.mpr (hα
        (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        (le_of_lt (P.leftPt_lt_rightPt k)))
    have hcalc : TINT_DEF_00010_dsUpperSum f α P - TINT_DEF_00010_dsLowerSum f α P ≤
        (ε / (2 * (α b - α a))) * (α b - α a) := by
      calc TINT_DEF_00010_dsUpperSum f α P - TINT_DEF_00010_dsLowerSum f α P
          = ∑ k : Fin P.n, (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) *
              (α (P.rightPt k) - α (P.leftPt k)) := by
            unfold TINT_DEF_00010_dsUpperSum TINT_DEF_00010_dsLowerSum
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin P.n, (ε / (2 * (α b - α a))) * (α (P.rightPt k) - α (P.leftPt k)) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hosc k) (hΔ_nn k)
        _ = (ε / (2 * (α b - α a))) * (α b - α a) := by
            rw [← Finset.mul_sum, sum_alpha_telescope P α]
    have hsimp : (ε / (2 * (α b - α a))) * (α b - α a) = ε / 2 := by
      have hne : α b - α a ≠ 0 := ne_of_gt hα_pos
      field_simp
    linarith

/-- `TINT-THM-00016` (Parte 2): Reducción a Riemann `∫_a^b f dα = ∫_a^b f(x) α'(x) dx` cuando
`α` es derivable en `[a, b]` con derivada `α'` continua en `[a, b]`. -/
theorem TINT_THM_00016_reduction_C1 {a b : ℝ} (hab : a < b) {f α α' : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt α (α' x) (Set.Icc a b) x)
    (hcont' : ContinuousOn α' (Set.Icc a b)) :
    TINT_DEF_00010_RSIntegrable hab f α ∧
    (fun x => f x * α' x) ∈ TINT_NOT_00002_RiemannSet hab ∧
    TINT_DEF_00010_rsIntegral hab f α = TINT_NOT_00002_integral hab (fun x => f x * α' x) := by
  have ⟨⟨m, M, hbd⟩, _⟩ := hf
  let K : ℝ := max |m| |M|
  have hK_nn : 0 ≤ K := le_trans (abs_nonneg m) (le_max_left _ _)
  have hfK : ∀ x ∈ Set.Icc a b, |f x| ≤ K := fun x hx => by
    have h1 := hbd x hx; rw [abs_le]
    exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
           by linarith [le_abs_self M, le_max_right |m| |M|]⟩
  have hα'_int : α' ∈ TINT_NOT_00002_RiemannSet hab :=
    (TINT_THM_00008_continuous_integrable hab hcont').1
  have hprod_int : (fun x => f x * α' x) ∈ TINT_NOT_00002_RiemannSet hab :=
    TINT_PRO_00010_mul hf hα'_int
  have hα_cont : ContinuousOn α (Set.Icc a b) := fun x hx => (hderiv x hx).continuousWithinAt
  have hHas : TINT_DEF_00010_HasRSIntegral hab f α (TINT_NOT_00002_integral hab (fun x => f x * α' x)) := by
    intro ε hε
    have hunif : UniformContinuousOn α' (Set.Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at hunif
    have hba : 0 < b - a := sub_pos.mpr hab
    obtain ⟨δ₁, hδ₁, hδ₁spec⟩ := hunif (ε / (2 * (K + 1) * (b - a))) (by positivity)
    have hprod_riem := (TINT_THM_00007_darboux_iff_riemann hab (fun x => f x * α' x)
      (TINT_NOT_00002_integral hab (fun x => f x * α' x))).mp ⟨hprod_int, rfl⟩
    obtain ⟨δ₂, hδ₂, hδ₂spec⟩ := hprod_riem (ε / 2) (by linarith)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨n0, hn0, _, hmesh0⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt hab hδ
    let P₀ := TINT_LEM_00003_equidistant hab n0 hn0
    refine ⟨P₀, fun P hRef ξ => ?_⟩
    have hPmesh : P.mesh < δ := lt_of_le_of_lt (TINT_LEM_00003_mesh_le_of_refines hRef) hmesh0
    have hPmesh1 : P.mesh < δ₁ := lt_of_lt_of_le hPmesh (min_le_left _ _)
    have hPmesh2 : P.mesh < δ₂ := lt_of_lt_of_le hPmesh (min_le_right _ _)
    have hRiem := hδ₂spec P ξ hPmesh2
    -- En cada subintervalo aplicamos Lagrange (teorema del valor medio)
    have hmvt : ∀ k : Fin P.n, ∃ ζ ∈ Set.Ioo (P.leftPt k) (P.rightPt k),
        α (P.rightPt k) - α (P.leftPt k) = α' ζ * P.width k := by
      intro k
      have hLR := P.leftPt_lt_rightPt k
      have hsub := P.subinterval_subset_Icc k
      have hcont_k : ContinuousOn α (Set.Icc (P.leftPt k) (P.rightPt k)) := hα_cont.mono hsub
      have hderiv_k : ∀ x ∈ Set.Ioo (P.leftPt k) (P.rightPt k), HasDerivAt α (α' x) x := by
        intro x hx
        have hx_ab : x ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_lt (hsub (Set.left_mem_Icc.mpr (le_of_lt hLR))).1 hx.1,
           lt_of_lt_of_le hx.2 (hsub (Set.right_mem_Icc.mpr (le_of_lt hLR))).2⟩
        exact (hderiv x (Set.Ioo_subset_Icc_self hx_ab)).hasDerivAt (Icc_mem_nhds hx_ab.1 hx_ab.2)
      obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope α α' hLR hcont_k hderiv_k
      have hw_ne : P.width k ≠ 0 := ne_of_gt (P.width_pos k)
      refine ⟨ζ, hζ, ?_⟩
      dsimp only [TINT_DEF_00003_Partition.width] at hw_ne ⊢
      have := (eq_div_iff hw_ne).mp hslope
      linarith
    have hdiff : |TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00003_riemannSum (fun x => f x * α' x) P ξ| < ε / 2 := by
      unfold TINT_DEF_00010_rsSum TINT_DEF_00003_riemannSum
      rw [← Finset.sum_sub_distrib]
      calc |∑ k : Fin P.n, (f (ξ.ξ k) * (α (P.rightPt k) - α (P.leftPt k)) - f (ξ.ξ k) * α' (ξ.ξ k) * P.width k)|
          ≤ ∑ k : Fin P.n, |f (ξ.ξ k) * (α (P.rightPt k) - α (P.leftPt k)) - f (ξ.ξ k) * α' (ξ.ξ k) * P.width k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin P.n, (K * (ε / (2 * (K + 1) * (b - a)))) * P.width k := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨ζ, hζ, hΔ⟩ := hmvt k
            rw [hΔ]
            have hfac : f (ξ.ξ k) * (α' ζ * P.width k) - f (ξ.ξ k) * α' (ξ.ξ k) * P.width k =
                f (ξ.ξ k) * (α' ζ - α' (ξ.ξ k)) * P.width k := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (P.width_pos k)]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (P.width_pos k))
            have hξ_mem := ξ.mem_sub k
            have hdist : dist ζ (ξ.ξ k) < δ₁ := by
              rw [Real.dist_eq, abs_lt]
              have hw : P.width k < δ₁ := lt_of_le_of_lt (P.width_le_mesh k) hPmesh1
              dsimp only [TINT_DEF_00003_Partition.width] at hw
              exact ⟨by linarith [hζ.1, hξ_mem.2], by linarith [hζ.2, hξ_mem.1]⟩
            have hα'd := hδ₁spec ζ (P.subinterval_subset_Icc k (Set.Ioo_subset_Icc_self hζ))
              (ξ.ξ k) (P.subinterval_subset_Icc k hξ_mem) hdist
            rw [Real.dist_eq] at hα'd
            exact mul_le_mul (hfK (ξ.ξ k) (P.subinterval_subset_Icc k hξ_mem)) (le_of_lt hα'd)
              (abs_nonneg _) hK_nn
        _ = K * (ε / (2 * (K + 1) * (b - a))) * (b - a) := by
            rw [← Finset.mul_sum, TINT_LEM_00003_sum_widths P]
        _ < ε / 2 := by
            have h1 : K * (ε / (2 * (K + 1) * (b - a))) * (b - a) = (K / (K + 1)) * (ε / 2) := by
              have hK1 : K + 1 ≠ 0 := by positivity
              have hba_ne : b - a ≠ 0 := ne_of_gt hba
              field_simp
            rw [h1]
            have hlt1 : K / (K + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            nlinarith
    have htri : TINT_DEF_00010_rsSum f α P ξ - TINT_NOT_00002_integral hab (fun x => f x * α' x) =
        (TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00003_riemannSum (fun x => f x * α' x) P ξ) +
        (TINT_DEF_00003_riemannSum (fun x => f x * α' x) P ξ - TINT_NOT_00002_integral hab (fun x => f x * α' x)) := by ring
    rw [htri]
    linarith [abs_add_le
      (TINT_DEF_00010_rsSum f α P ξ - TINT_DEF_00003_riemannSum (fun x => f x * α' x) P ξ)
      (TINT_DEF_00003_riemannSum (fun x => f x * α' x) P ξ - TINT_NOT_00002_integral hab (fun x => f x * α' x))]
  exact ⟨⟨_, hHas⟩, hprod_int, hasRSIntegral_iff_eq hHas⟩

/-- Escalón de salto `H_c` de altura `h` en el punto `c`. -/
noncomputable def TINT_THM_00016_stepIntegrator (c h : ℝ) (x : ℝ) : ℝ :=
  if x < c then 0 else h

/-- `TINT-THM-00016` (Parte 3): Evaluación exacta sobre un escalón `H_c` (masa puntual en `c`). -/
theorem TINT_THM_00016_step_mass {a b c h : ℝ} (hab : a < b) (hac : a < c) (hcb : c < b)
    {f : ℝ → ℝ} (hfc : ContinuousWithinAt f (Set.Icc a b) c) :
    TINT_DEF_00010_RSIntegrable hab f (TINT_THM_00016_stepIntegrator c h) ∧
    TINT_DEF_00010_rsIntegral hab f (TINT_THM_00016_stepIntegrator c h) = h * f c := by
  have hHas : TINT_DEF_00010_HasRSIntegral hab f (TINT_THM_00016_stepIntegrator c h) (h * f c) := by
    intro ε hε
    rw [Metric.continuousWithinAt_iff] at hfc
    obtain ⟨δ₀, hδ₀, hδ₀spec⟩ := hfc (ε / (|h| + 1)) (by positivity)
    let δ : ℝ := min (δ₀ / 2) ((c - a) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have ha_lt : a < c - δ := by
      have : δ ≤ (c - a) / 2 := min_le_right _ _
      linarith
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let P₀ : TINT_DEF_00003_Partition a b hab :=
      { nodes := {a, c - δ, c, b}
        left_mem := by simp
        right_mem := by simp
        subset_Icc := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩ }
    refine ⟨P₀, fun P hRef ξ => ?_⟩
    have hc_in : c ∈ P.nodes := hRef (by simp [P₀])
    have hcd_in : c - δ ∈ P.nodes := hRef (by simp [P₀])
    obtain ⟨ic, hic⟩ := P.exists_pts_eq hc_in
    have hic_pos : 0 < ic.val := by
      by_contra h0
      have hi0 : ic = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hi0, P.pts_zero] at hic; linarith
    let j : Fin P.n := ⟨ic.val - 1, by have := ic.isLt; omega⟩
    have hjR : P.rightPt j = c := by
      have hsucc : j.succ = ic := Fin.ext (by dsimp [j]; omega)
      rw [TINT_DEF_00003_Partition.rightPt, hsucc, hic]
    have hjL_lt : P.leftPt j < c := by rw [← hjR]; exact P.leftPt_lt_rightPt j
    have hjL_ge : c - δ ≤ P.leftPt j := by
      by_contra hlt; push Not at hlt
      exact P.no_node_strictly_between j hcd_in ⟨hlt, by linarith [hjR]⟩
    -- Sólo el término `k = j` aporta un incremento no nulo `h`
    have hsum_eq : TINT_DEF_00010_rsSum f (TINT_THM_00016_stepIntegrator c h) P ξ = h * f (ξ.ξ j) := by
      unfold TINT_DEF_00010_rsSum
      rw [Finset.sum_eq_single j]
      · simp only [TINT_THM_00016_stepIntegrator, hjR, lt_irrefl, ↓reduceIte, if_pos hjL_lt, sub_zero]
        ring
      · intro k _ hkj
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
        · have hkR_lt : P.rightPt k < c := by
            have hle : k.succ ≤ j.castSucc := by simp [Fin.le_def]; omega
            exact lt_of_le_of_lt (P.pts_strictMono.monotone hle) hjL_lt
          have hkL_lt : P.leftPt k < c := lt_trans (P.leftPt_lt_rightPt k) hkR_lt
          simp [TINT_THM_00016_stepIntegrator, if_pos hkR_lt, if_pos hkL_lt]
        · have hkL_ge : c ≤ P.leftPt k := by
            have hle : j.succ ≤ k.castSucc := by simp [Fin.le_def]; omega
            rw [← hjR]; exact P.pts_strictMono.monotone hle
          have hkR_ge : c ≤ P.rightPt k := le_trans hkL_ge (le_of_lt (P.leftPt_lt_rightPt k))
          have h1 : ¬ (P.leftPt k < c) := not_lt.mpr hkL_ge
          have h2 : ¬ (P.rightPt k < c) := not_lt.mpr hkR_ge
          simp [TINT_THM_00016_stepIntegrator, if_neg h1, if_neg h2]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hsum_eq, ← mul_sub, abs_mul]
    have hξj := ξ.mem_sub j
    have hdist : dist (ξ.ξ j) c < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hξj.1, hjL_ge, hδ_lt_δ₀], by linarith [hξj.2, hjR, hδ₀]⟩
    have hfdist := hδ₀spec (P.subinterval_subset_Icc j hξj) hdist
    rw [Real.dist_eq] at hfdist
    have h1 : |h| * |f (ξ.ξ j) - f c| ≤ |h| * (ε / (|h| + 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hfdist) (abs_nonneg h)
    have h2 : |h| * (ε / (|h| + 1)) < ε := by
      have hpos : 0 < |h| + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  exact ⟨⟨_, hHas⟩, hasRSIntegral_iff_eq hHas⟩

/-! ### `TINT-THM-00017` (§3.5.4): Integración por partes para Riemann–Stieltjes -/

/-- `TINT-THM-00017`: Si `f ∈ ℛ(α; [a, b])`, entonces `α ∈ ℛ(f; [a, b])` y
`∫_a^b f dα + ∫_a^b α df = f(b)α(b) - f(a)α(a)`. -/
theorem TINT_THM_00017_integration_by_parts {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : TINT_DEF_00010_RSIntegrable hab f α) :
    TINT_DEF_00010_RSIntegrable hab α f ∧
    TINT_DEF_00010_rsIntegral hab f α + TINT_DEF_00010_rsIntegral hab α f =
      TINT_NOT_00001_evalBar (fun x => f x * α x) a b := by
  classical
  set I := TINT_DEF_00010_rsIntegral hab f α
  have hHas : TINT_DEF_00010_HasRSIntegral hab α f (f b * α b - f a * α a - I) := by
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hf ε hε
    refine ⟨P₀, fun P hRef ξ => ?_⟩
    -- Insertamos en `P` las etiquetas `{ξ.pt k}` para formar `Q ⪰ P ⪰ P₀`
    let Q : TINT_DEF_00003_Partition a b hab :=
      { nodes := P.nodes ∪ Finset.univ.image ξ.ξ
        left_mem := Finset.mem_union_left _ P.left_mem
        right_mem := Finset.mem_union_left _ P.right_mem
        subset_Icc := fun x hx => by
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact P.subset_Icc x h1
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
            exact P.subinterval_subset_Icc k (ξ.mem_sub k) }
    have hPQ : P.Refines Q := Finset.subset_union_left
    have hP₀Q : P₀.Refines Q := hRef.trans hPQ
    -- Etiquetas `η` sobre `Q`: si `Q.rightPt r ≤ ξ.ξ (cov r)`, elegimos `Q.leftPt r`; si no, `Q.rightPt r`
    let cov := TINT_LEM_00003_coverIdx hPQ
    let η : TINT_DEF_00003_Tag Q :=
      { ξ := fun r => if Q.rightPt r ≤ ξ.ξ (cov r) then Q.leftPt r else Q.rightPt r
        mem_sub := fun r => by
          have hLR := Q.leftPt_lt_rightPt r
          split_ifs
          · exact ⟨le_rfl, le_of_lt hLR⟩
          · exact ⟨le_of_lt hLR, le_rfl⟩ }
    -- Ningún nodo de `Q` distinto de `ξ.ξ k` cae en `(P.leftPt k, P.rightPt k)`
    have hQ_in_open : ∀ (k : Fin P.n) {z : ℝ}, z ∈ Q.nodes →
        P.leftPt k < z → z < P.rightPt k → z = ξ.ξ k := by
      intro k z hz h1 h2
      rcases Finset.mem_union.mp hz with hP | hξ
      · exfalso; exact P.no_node_strictly_between k hP ⟨h1, h2⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hξ
        by_cases hjk : j = k
        · subst hjk; rfl
        · exfalso
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
          · have hle : P.rightPt j ≤ P.leftPt k :=
              P.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
            linarith [(ξ.mem_sub j).2]
          · have hle : P.rightPt k ≤ P.leftPt j :=
              P.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
            linarith [(ξ.mem_sub j).1]
    -- Identidad exacta de fibra sobre cada `k : Fin P.n`
    have hfiber : ∀ k : Fin P.n,
        ∑ r ∈ Finset.univ.filter (fun r : Fin Q.n => cov r = k),
          f (η.ξ r) * (α (Q.rightPt r) - α (Q.leftPt r)) =
        f (P.leftPt k) * (α (ξ.ξ k) - α (P.leftPt k)) +
        f (P.rightPt k) * (α (P.rightPt k) - α (ξ.ξ k)) := by
      intro k
      let S := Finset.univ.filter (fun r : Fin Q.n => cov r = k)
      have hξk := ξ.mem_sub k
      have hS_sub : ∀ r ∈ S, P.leftPt k ≤ Q.leftPt r ∧ Q.rightPt r ≤ P.rightPt k := by
        intro r hr
        have hck : TINT_LEM_00003_coverIdx hPQ r = k := (Finset.mem_filter.mp hr).2
        have hspec := TINT_LEM_00003_coverIdx_spec hPQ r
        rwa [hck] at hspec
      have hQ_pts_case : ∀ r ∈ S,
          (Q.rightPt r ≤ ξ.ξ k → Q.leftPt r = P.leftPt k) ∧
          (¬ Q.rightPt r ≤ ξ.ξ k → Q.rightPt r = P.rightPt k) := by
        intro r hr
        have hsub := hS_sub r hr
        have hLR := Q.leftPt_lt_rightPt r
        constructor
        · intro hle
          by_contra hne
          have hgt : P.leftPt k < Q.leftPt r := lt_of_le_of_ne hsub.1 (Ne.symm hne)
          have hlt : Q.leftPt r < P.rightPt k := lt_of_lt_of_le hLR hsub.2
          have heq : Q.leftPt r = ξ.ξ k := hQ_in_open k (Q.pts_mem r.castSucc) hgt hlt
          linarith
        · intro hnot
          push Not at hnot
          by_contra hne
          have hlt : Q.rightPt r < P.rightPt k := lt_of_le_of_ne hsub.2 hne
          have hgt : P.leftPt k < Q.rightPt r := lt_of_le_of_lt hsub.1 hLR
          have heq : Q.rightPt r = ξ.ξ k := hQ_in_open k (Q.pts_mem r.succ) hgt hlt
          linarith
      -- Dividimos `S` en `SL := {r ∈ S | Q.rightPt r ≤ ξ.ξ k}` y `SR := S \ SL`
      let SL := S.filter (fun r => Q.rightPt r ≤ ξ.ξ k)
      let SR := S \ SL
      have hSL_sub : SL ⊆ S := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hSL_sub, add_comm]
      have hξk_in_Q : ξ.ξ k ∈ Q.nodes := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hL_in_Q : P.leftPt k ∈ Q.nodes := hPQ (P.pts_mem k.castSucc)
      have hR_in_Q : P.rightPt k ∈ Q.nodes := hPQ (P.pts_mem k.succ)
      obtain ⟨iL, hiL⟩ := Q.exists_pts_eq hL_in_Q
      obtain ⟨iξ, hiξ⟩ := Q.exists_pts_eq hξk_in_Q
      obtain ⟨iR, hiR⟩ := Q.exists_pts_eq hR_in_Q
      have hiL_le_iξ : iL.val ≤ iξ.val :=
        Q.pts_strictMono.le_iff_le.mp (by rw [hiL, hiξ]; exact hξk.1)
      have hiξ_le_iR : iξ.val ≤ iR.val :=
        Q.pts_strictMono.le_iff_le.mp (by rw [hiξ, hiR]; exact hξk.2)
      have hSL_eq : SL = Finset.univ.filter (fun r : Fin Q.n => iL.val ≤ r.val ∧ r.val < iξ.val) := by
        ext r
        simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hcov, hle⟩
          have hspec := TINT_LEM_00003_coverIdx_spec hPQ r; dsimp only [cov] at hcov; rw [hcov] at hspec
          have h1 : Q.pts iL ≤ Q.pts r.castSucc := by rw [hiL]; exact hspec.1
          have h2 : Q.pts r.succ ≤ Q.pts iξ := by rw [hiξ]; exact hle
          exact ⟨Q.pts_strictMono.le_iff_le.mp h1, Q.pts_strictMono.le_iff_le.mp h2⟩
        · rintro ⟨h1, h2⟩
          have hL_le : P.leftPt k ≤ Q.leftPt r := by
            change P.leftPt k ≤ Q.pts r.castSucc
            rw [← hiL]; exact Q.pts_strictMono.monotone (by simp [Fin.le_def]; exact h1)
          have hR_le_ξ : Q.rightPt r ≤ ξ.ξ k := by
            change Q.pts r.succ ≤ ξ.ξ k
            rw [← hiξ]; exact Q.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
          exact ⟨TINT_LEM_00003_coverIdx_unique hPQ r k hL_le (le_trans hR_le_ξ hξk.2), hR_le_ξ⟩
      have hSR_eq : SR = Finset.univ.filter (fun r : Fin Q.n => iξ.val ≤ r.val ∧ r.val < iR.val) := by
        ext r
        simp only [SR, SL, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        constructor
        · rintro ⟨hcov, hnot⟩
          have hgt : ξ.ξ k < Q.rightPt r := lt_of_not_ge (hnot hcov)
          have hspec := TINT_LEM_00003_coverIdx_spec hPQ r; dsimp only [cov] at hcov; rw [hcov] at hspec
          have hL_ge : ξ.ξ k ≤ Q.leftPt r := by
            by_contra hlt; push Not at hlt
            exact Q.no_node_strictly_between r hξk_in_Q ⟨hlt, hgt⟩
          have h1 : Q.pts iξ ≤ Q.pts r.castSucc := by rw [hiξ]; exact hL_ge
          have h2 : Q.pts r.succ ≤ Q.pts iR := by rw [hiR]; exact hspec.2
          exact ⟨Q.pts_strictMono.le_iff_le.mp h1, Q.pts_strictMono.le_iff_le.mp h2⟩
        · rintro ⟨h1, h2⟩
          have hξ_le_L : ξ.ξ k ≤ Q.leftPt r := by
            change ξ.ξ k ≤ Q.pts r.castSucc
            rw [← hiξ]; exact Q.pts_strictMono.monotone (by simp [Fin.le_def]; exact h1)
          have hR_le : Q.rightPt r ≤ P.rightPt k := by
            change Q.pts r.succ ≤ P.rightPt k
            rw [← hiR]; exact Q.pts_strictMono.monotone (by simp [Fin.le_def]; omega)
          refine ⟨TINT_LEM_00003_coverIdx_unique hPQ r k (le_trans hξk.1 hξ_le_L) hR_le, fun _ => ?_⟩
          linarith [Q.leftPt_lt_rightPt r]
      have hSL_sum : ∑ r ∈ SL, f (η.ξ r) * (α (Q.rightPt r) - α (Q.leftPt r)) =
          f (P.leftPt k) * (α (ξ.ξ k) - α (P.leftPt k)) := by
        have hcongr : ∑ r ∈ SL, f (η.ξ r) * (α (Q.rightPt r) - α (Q.leftPt r)) =
            ∑ r ∈ SL, f (P.leftPt k) * (α (Q.rightPt r) - α (Q.leftPt r)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrS : r ∈ S := hSL_sub hr
          have hck : cov r = k := (Finset.mem_filter.mp hrS).2
          have hle : Q.rightPt r ≤ ξ.ξ k := (Finset.mem_filter.mp hr).2
          have hη : η.ξ r = P.leftPt k := by
            dsimp only [η]; rw [if_pos (by rwa [hck])]
            exact (hQ_pts_case r hrS).1 hle
          rw [hη]
        rw [hcongr, ← Finset.mul_sum, hSL_eq,
          sum_filter_alpha_Ico Q α iξ.val iL.val hiL_le_iξ (Nat.le_of_lt_succ iξ.isLt)]
        have h1 : Q.pts ⟨iξ.val, by omega⟩ = ξ.ξ k := hiξ
        have h2 : Q.pts ⟨iL.val, by omega⟩ = P.leftPt k := hiL
        rw [h1, h2]
      have hSR_sum : ∑ r ∈ SR, f (η.ξ r) * (α (Q.rightPt r) - α (Q.leftPt r)) =
          f (P.rightPt k) * (α (P.rightPt k) - α (ξ.ξ k)) := by
        have hcongr : ∑ r ∈ SR, f (η.ξ r) * (α (Q.rightPt r) - α (Q.leftPt r)) =
            ∑ r ∈ SR, f (P.rightPt k) * (α (Q.rightPt r) - α (Q.leftPt r)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrS : r ∈ S := (Finset.mem_sdiff.mp hr).1
          have hck : cov r = k := (Finset.mem_filter.mp hrS).2
          have hnot : ¬ Q.rightPt r ≤ ξ.ξ k := fun hle =>
            (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrS, hle⟩)
          have hη : η.ξ r = P.rightPt k := by
            dsimp only [η]; rw [if_neg (by rwa [hck])]
            exact (hQ_pts_case r hrS).2 hnot
          rw [hη]
        rw [hcongr, ← Finset.mul_sum, hSR_eq,
          sum_filter_alpha_Ico Q α iR.val iξ.val hiξ_le_iR (Nat.le_of_lt_succ iR.isLt)]
        have h1 : Q.pts ⟨iR.val, by omega⟩ = P.rightPt k := hiR
        have h2 : Q.pts ⟨iξ.val, by omega⟩ = ξ.ξ k := hiξ
        rw [h1, h2]
      rw [hSL_sum, hSR_sum]
    -- Identidad global: `f(b)α(b) - f(a)α(a) - R(α, f, P, ξ) = R(f, α, Q, η)`
    have hglobal : f b * α b - f a * α a - TINT_DEF_00010_rsSum α f P ξ =
        TINT_DEF_00010_rsSum f α Q η := by
      have hQ_eq : TINT_DEF_00010_rsSum f α Q η =
          ∑ k : Fin P.n, (f (P.leftPt k) * (α (ξ.ξ k) - α (P.leftPt k)) +
            f (P.rightPt k) * (α (P.rightPt k) - α (ξ.ξ k))) := by
        unfold TINT_DEF_00010_rsSum
        rw [← Finset.sum_fiberwise_of_maps_to (g := cov) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun k _ => hfiber k
      have htel := sum_alpha_telescope P (fun x => f x * α x)
      rw [hQ_eq, ← htel]
      unfold TINT_DEF_00010_rsSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have heq : TINT_DEF_00010_rsSum α f P ξ - (f b * α b - f a * α a - I) =
        -(TINT_DEF_00010_rsSum f α Q η - I) := by linarith
    rw [heq, abs_neg]
    exact hP₀ Q hP₀Q η
  refine ⟨⟨_, hHas⟩, ?_⟩
  rw [hasRSIntegral_iff_eq hHas]
  unfold TINT_NOT_00001_evalBar
  ring

/-! ### `TINT-DEF-00011` (§3.5.5): Variación total y espacio `BV([a, b])` -/

/-- Variación de `α` sobre una partición `P`: `V(α; P) = ∑_k |α(x_k) - α(x_{k-1})|`. -/
noncomputable def TINT_DEF_00011_partitionVar {a b : ℝ} {hab : a < b}
    (α : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) : ℝ :=
  ∑ k : Fin P.n, |α (P.rightPt k) - α (P.leftPt k)|

/-- Predicado `α ∈ BV([a, b])` (variación acotada sobre `[a, b]`). -/
def TINT_DEF_00011_IsBV {a b : ℝ} (hab : a < b) (α : ℝ → ℝ) : Prop :=
  BddAbove (Set.range (TINT_DEF_00011_partitionVar (hab := hab) α))

open Classical in
/-- Variación total `V_a^b(α)` (con convención `V_a^a(α) = 0`). -/
noncomputable def TINT_DEF_00011_totalVar (a b : ℝ) (α : ℝ → ℝ) : ℝ :=
  if h : a < b then sSup (Set.range (TINT_DEF_00011_partitionVar (hab := h) α)) else 0

lemma TINT_DEF_00011_totalVar_self (a : ℝ) (α : ℝ → ℝ) :
    TINT_DEF_00011_totalVar a a α = 0 := by
  simp [TINT_DEF_00011_totalVar]

lemma partitionVar_nonneg {a b : ℝ} {hab : a < b}
    (α : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) :
    0 ≤ TINT_DEF_00011_partitionVar α P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma totalVar_nonneg {a b : ℝ} (hab : a < b) {α : ℝ → ℝ} (hα : TINT_DEF_00011_IsBV hab α) :
    0 ≤ TINT_DEF_00011_totalVar a b α := by
  unfold TINT_DEF_00011_totalVar
  rw [dif_pos hab]
  let P₀ := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
  exact le_trans (partitionVar_nonneg α P₀) (le_csSup hα ⟨P₀, rfl⟩)

lemma partitionVar_le_totalVar {a b : ℝ} {hab : a < b} {α : ℝ → ℝ}
    (hα : TINT_DEF_00011_IsBV hab α) (P : TINT_DEF_00003_Partition a b hab) :
    TINT_DEF_00011_partitionVar α P ≤ TINT_DEF_00011_totalVar a b α := by
  unfold TINT_DEF_00011_totalVar
  rw [dif_pos hab]
  exact le_csSup hα ⟨P, rfl⟩

/-! ### `TINT-PRO-00018` (§3.5.6): Acotación, monotonía/Lipschitz, linealidad y aditividad de `V_a^b` -/

private lemma partitionVar_refinement_mono {a b : ℝ} {hab : a < b}
    (α : ℝ → ℝ) {P P' : TINT_DEF_00003_Partition a b hab} (hRef : P.Refines P') :
    TINT_DEF_00011_partitionVar α P ≤ TINT_DEF_00011_partitionVar α P' := by
  classical
  unfold TINT_DEF_00011_partitionVar
  rw [← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRef) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← sum_alpha_fiber hRef α k]
  exact Finset.abs_sum_le_sum_abs _ _

/-- `TINT-PRO-00018` (Parte 1): Toda función `α ∈ BV([a, b])` está acotada con
`|α(x) - α(a)| ≤ V_a^b(α)` y `|α(x)| ≤ |α(a)| + V_a^b(α)`. -/
theorem TINT_PRO_00018_bounded {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : TINT_DEF_00011_IsBV hab α) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |α x - α a| ≤ TINT_DEF_00011_totalVar a b α ∧
    |α x| ≤ |α a| + TINT_DEF_00011_totalVar a b α := by
  have h1 : |α x - α a| ≤ TINT_DEF_00011_totalVar a b α := by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · rw [sub_self, abs_zero]; exact totalVar_nonneg hab hα
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · subst hxb_eq
        let P : TINT_DEF_00003_Partition a x hab :=
          { nodes := {a, x}, left_mem := by simp, right_mem := by simp
            subset_Icc := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact ⟨by linarith, by linarith⟩ }
        have hle := partitionVar_le_totalVar hα P
        have habs : |α x - α a| ≤ TINT_DEF_00011_partitionVar α P := by
          rw [← sum_alpha_telescope P α]
          exact Finset.abs_sum_le_sum_abs _ _
        linarith
      · let P : TINT_DEF_00003_Partition a b hab :=
          { nodes := {a, x, b}, left_mem := by simp, right_mem := by simp
            subset_Icc := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩ }
        have hle := partitionVar_le_totalVar hα P
        have hxP : x ∈ P.nodes := by simp [P]
        have hsplit := TINT_LEM_00003_sum_split_at_node hax hxb P hxP (fun u v => |α v - α u|)
        have hvar_eq : TINT_DEF_00011_partitionVar α P =
            TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictLeft hax P hxP) +
            TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictRight hxb P hxP) := hsplit.2.2
        have hleft_ge : |α x - α a| ≤
            TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictLeft hax P hxP) := by
          rw [← sum_alpha_telescope (TINT_LEM_00003_restrictLeft hax P hxP) α]
          exact Finset.abs_sum_le_sum_abs _ _
        have hright_nn := partitionVar_nonneg α (TINT_LEM_00003_restrictRight hxb P hxP)
        linarith
  refine ⟨h1, ?_⟩
  have htri : |α x| ≤ |α a| + |α x - α a| := by
    have hEq : α x = α a + (α x - α a) := by ring
    calc |α x| = |α a + (α x - α a)| := by rw [← hEq]
      _ ≤ |α a| + |α x - α a| := abs_add_le _ _
  linarith

/-- `TINT-PRO-00018` (Parte 2): Monótonas (no decrecientes / no crecientes) y Lipschitz pertenecen
a `BV([a, b])`. -/
theorem TINT_PRO_00018_monotone_bv {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) :
    TINT_DEF_00011_IsBV hab α ∧ TINT_DEF_00011_totalVar a b α = |α b - α a| := by
  have hconst : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_partitionVar α P = α b - α a := by
    intro P
    unfold TINT_DEF_00011_partitionVar
    have hcongr : ∑ k : Fin P.n, |α (P.rightPt k) - α (P.leftPt k)| =
        ∑ k : Fin P.n, (α (P.rightPt k) - α (P.leftPt k)) :=
      Finset.sum_congr rfl fun k _ => abs_of_nonneg (sub_nonneg.mpr (hα
        (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        (le_of_lt (P.leftPt_lt_rightPt k))))
    rw [hcongr, sum_alpha_telescope P α]
  have hnn : 0 ≤ α b - α a :=
    sub_nonneg.mpr (hα ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))
  have hbv : TINT_DEF_00011_IsBV hab α := ⟨α b - α a, by rintro _ ⟨P, rfl⟩; rw [hconst P]⟩
  refine ⟨hbv, ?_⟩
  unfold TINT_DEF_00011_totalVar
  rw [dif_pos hab, abs_of_nonneg hnn]
  have hrg : Set.range (TINT_DEF_00011_partitionVar (hab := hab) α) = {α b - α a} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨P, rfl⟩; exact hconst P,
           by rintro rfl; exact ⟨TINT_LEM_00003_equidistant hab 1 Nat.one_pos, hconst _⟩⟩
  rw [hrg, csSup_singleton]

theorem TINT_PRO_00018_antitone_bv {a b : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hα : AntitoneOn α (Set.Icc a b)) :
    TINT_DEF_00011_IsBV hab α ∧ TINT_DEF_00011_totalVar a b α = |α b - α a| := by
  have hconst : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_partitionVar α P = α a - α b := by
    intro P
    unfold TINT_DEF_00011_partitionVar
    have hcongr : ∑ k : Fin P.n, |α (P.rightPt k) - α (P.leftPt k)| =
        ∑ k : Fin P.n, -(α (P.rightPt k) - α (P.leftPt k)) :=
      Finset.sum_congr rfl fun k _ => abs_of_nonpos (sub_nonpos.mpr (hα
        (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        (le_of_lt (P.leftPt_lt_rightPt k))))
    rw [hcongr, Finset.sum_neg_distrib, sum_alpha_telescope P α]; ring
  have hnp : α b - α a ≤ 0 :=
    sub_nonpos.mpr (hα ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))
  have hbv : TINT_DEF_00011_IsBV hab α := ⟨α a - α b, by rintro _ ⟨P, rfl⟩; rw [hconst P]⟩
  refine ⟨hbv, ?_⟩
  unfold TINT_DEF_00011_totalVar
  rw [dif_pos hab, abs_of_nonpos hnp]
  have hrg : Set.range (TINT_DEF_00011_partitionVar (hab := hab) α) = {α a - α b} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨P, rfl⟩; exact hconst P,
           by rintro rfl; exact ⟨TINT_LEM_00003_equidistant hab 1 Nat.one_pos, hconst _⟩⟩
  rw [hrg, csSup_singleton]; ring

theorem TINT_PRO_00018_lipschitz_bv {a b L : ℝ} (hab : a < b) {α : ℝ → ℝ}
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |α x - α y| ≤ L * |x - y|) :
    TINT_DEF_00011_IsBV hab α ∧ TINT_DEF_00011_totalVar a b α ≤ L * (b - a) := by
  have hle : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_partitionVar α P ≤ L * (b - a) := by
    intro P
    calc TINT_DEF_00011_partitionVar α P
        ≤ ∑ k : Fin P.n, L * P.width k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := hlip (P.rightPt k) (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
            (P.leftPt k) (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
          have habs : |P.rightPt k - P.leftPt k| = P.width k := abs_of_pos (P.width_pos k)
          rwa [habs] at h1
      _ = L * (b - a) := by rw [← Finset.mul_sum, TINT_LEM_00003_sum_widths P]
  have hbv : TINT_DEF_00011_IsBV hab α := ⟨L * (b - a), by rintro _ ⟨P, rfl⟩; exact hle P⟩
  refine ⟨hbv, ?_⟩
  unfold TINT_DEF_00011_totalVar
  rw [dif_pos hab]
  refine csSup_le ⟨_, TINT_LEM_00003_equidistant hab 1 Nat.one_pos, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩; exact hle P

/-- `TINT-PRO-00018` (Parte 3): Linealidad (espacio vectorial) de `BV([a, b])`. -/
theorem TINT_PRO_00018_add {a b : ℝ} (hab : a < b) {α β : ℝ → ℝ}
    (hα : TINT_DEF_00011_IsBV hab α) (hβ : TINT_DEF_00011_IsBV hab β) :
    TINT_DEF_00011_IsBV hab (fun x => α x + β x) ∧
    TINT_DEF_00011_totalVar a b (fun x => α x + β x) ≤
      TINT_DEF_00011_totalVar a b α + TINT_DEF_00011_totalVar a b β := by
  have hle : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_partitionVar (fun x => α x + β x) P ≤
        TINT_DEF_00011_totalVar a b α + TINT_DEF_00011_totalVar a b β := by
    intro P
    have htri : TINT_DEF_00011_partitionVar (fun x => α x + β x) P ≤
        TINT_DEF_00011_partitionVar α P + TINT_DEF_00011_partitionVar β P := by
      unfold TINT_DEF_00011_partitionVar
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have : α (P.rightPt k) + β (P.rightPt k) - (α (P.leftPt k) + β (P.leftPt k)) =
          (α (P.rightPt k) - α (P.leftPt k)) + (β (P.rightPt k) - β (P.leftPt k)) := by ring
      rw [this]; exact abs_add_le _ _
    linarith [partitionVar_le_totalVar hα P, partitionVar_le_totalVar hβ P]
  have hbv : TINT_DEF_00011_IsBV hab (fun x => α x + β x) :=
    ⟨TINT_DEF_00011_totalVar a b α + TINT_DEF_00011_totalVar a b β, by rintro _ ⟨P, rfl⟩; exact hle P⟩
  refine ⟨hbv, ?_⟩
  unfold TINT_DEF_00011_totalVar; rw [dif_pos hab, dif_pos hab, dif_pos hab]
  refine csSup_le ⟨_, TINT_LEM_00003_equidistant hab 1 Nat.one_pos, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  have h1 := hle P
  unfold TINT_DEF_00011_totalVar at h1
  rw [dif_pos hab, dif_pos hab] at h1
  exact h1

theorem TINT_PRO_00018_smul {a b : ℝ} (hab : a < b) (c : ℝ) {α : ℝ → ℝ}
    (hα : TINT_DEF_00011_IsBV hab α) :
    TINT_DEF_00011_IsBV hab (fun x => c * α x) ∧
    TINT_DEF_00011_totalVar a b (fun x => c * α x) = |c| * TINT_DEF_00011_totalVar a b α := by
  have hsc : ∀ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_partitionVar (fun x => c * α x) P = |c| * TINT_DEF_00011_partitionVar α P := by
    intro P
    unfold TINT_DEF_00011_partitionVar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [← mul_sub, abs_mul]
  have hbv : TINT_DEF_00011_IsBV hab (fun x => c * α x) :=
    ⟨|c| * TINT_DEF_00011_totalVar a b α, by
      rintro _ ⟨P, rfl⟩; rw [hsc P]
      exact mul_le_mul_of_nonneg_left (partitionVar_le_totalVar hα P) (abs_nonneg c)⟩
  refine ⟨hbv, ?_⟩
  apply le_antisymm
  · unfold TINT_DEF_00011_totalVar; rw [dif_pos hab, dif_pos hab]
    refine csSup_le ⟨_, TINT_LEM_00003_equidistant hab 1 Nat.one_pos, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩; rw [hsc P]
    exact mul_le_mul_of_nonneg_left (le_csSup hα ⟨P, rfl⟩) (abs_nonneg c)
  · by_cases hc0 : c = 0
    · subst hc0; rw [abs_zero, zero_mul]; exact totalVar_nonneg hab hbv
    · have hcpos : 0 < |c| := abs_pos.mpr hc0
      rw [← le_div_iff₀' hcpos]
      unfold TINT_DEF_00011_totalVar; rw [dif_pos hab, dif_pos hab]
      refine csSup_le ⟨_, TINT_LEM_00003_equidistant hab 1 Nat.one_pos, rfl⟩ ?_
      rintro _ ⟨P, rfl⟩
      rw [le_div_iff₀' hcpos, ← hsc P]
      exact le_csSup hbv ⟨P, rfl⟩

/-- `TINT-PRO-00018` (Parte 4): Aditividad de la variación total por intervalos
`V_a^b(α) = V_a^c(α) + V_c^b(α)`. -/
theorem TINT_PRO_00018_interval_additivity {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {α : ℝ → ℝ} (hα : TINT_DEF_00011_IsBV (lt_trans hac hcb) α) :
    TINT_DEF_00011_IsBV hac α ∧
    TINT_DEF_00011_IsBV hcb α ∧
    TINT_DEF_00011_totalVar a b α =
      TINT_DEF_00011_totalVar a c α + TINT_DEF_00011_totalVar c b α := by
  have hab : a < b := lt_trans hac hcb
  -- Concatenación de `P₁ ∈ 𝒫[a, c]` y `P₂ ∈ 𝒫[c, b]` en `P ∈ 𝒫[a, b]`
  have hconcat : ∀ (P₁ : TINT_DEF_00003_Partition a c hac) (P₂ : TINT_DEF_00003_Partition c b hcb),
      TINT_DEF_00011_partitionVar α P₁ + TINT_DEF_00011_partitionVar α P₂ ≤
        TINT_DEF_00011_totalVar a b α := by
    intro P₁ P₂
    let P : TINT_DEF_00003_Partition a b hab :=
      { nodes := P₁.nodes ∪ P₂.nodes
        left_mem := Finset.mem_union_left _ P₁.left_mem
        right_mem := Finset.mem_union_right _ P₂.right_mem
        subset_Icc := fun x hx => by
          rcases Finset.mem_union.mp hx with h1 | h2
          · have := P₁.subset_Icc x h1; exact ⟨this.1, le_trans this.2 (le_of_lt hcb)⟩
          · have := P₂.subset_Icc x h2; exact ⟨le_trans (le_of_lt hac) this.1, this.2⟩ }
    have hcP : c ∈ P.nodes := Finset.mem_union_left _ P₁.right_mem
    have hsplit := TINT_LEM_00003_sum_split_at_node hac hcb P hcP (fun u v => |α v - α u|)
    have hL_eq : (TINT_LEM_00003_restrictLeft hac P hcP).nodes = P₁.nodes := by
      ext x; simp only [TINT_LEM_00003_restrictLeft, Finset.mem_filter, P, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hxc⟩
        · exact h1
        · have hx_ge : c ≤ x := (P₂.subset_Icc x h2).1
          have hEq : x = c := le_antisymm hxc hx_ge
          rw [hEq]; exact P₁.right_mem
      · intro h1; exact ⟨Or.inl h1, (P₁.subset_Icc x h1).2⟩
    have hR_eq : (TINT_LEM_00003_restrictRight hcb P hcP).nodes = P₂.nodes := by
      ext x; simp only [TINT_LEM_00003_restrictRight, Finset.mem_filter, P, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hcx⟩
        · have hx_le : x ≤ c := (P₁.subset_Icc x h1).2
          have hEq : x = c := le_antisymm hx_le hcx
          rw [hEq]; exact P₂.left_mem
        · exact h2
      · intro h2; exact ⟨Or.inr h2, (P₂.subset_Icc x h2).1⟩
    have hRefL : P₁.Refines (TINT_LEM_00003_restrictLeft hac P hcP) := by
      unfold TINT_DEF_00003_Partition.Refines; rw [hL_eq]
    have hRefR : P₂.Refines (TINT_LEM_00003_restrictRight hcb P hcP) := by
      unfold TINT_DEF_00003_Partition.Refines; rw [hR_eq]
    have hmL := partitionVar_refinement_mono α hRefL
    have hmR := partitionVar_refinement_mono α hRefR
    have hP_le := partitionVar_le_totalVar hα P
    have hvarP : TINT_DEF_00011_partitionVar α P =
        TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictLeft hac P hcP) +
        TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictRight hcb P hcP) := hsplit.2.2
    linarith
  let P₁0 := TINT_LEM_00003_equidistant hac 1 Nat.one_pos
  let P₂0 := TINT_LEM_00003_equidistant hcb 1 Nat.one_pos
  have hbv1 : TINT_DEF_00011_IsBV hac α :=
    ⟨TINT_DEF_00011_totalVar a b α, by
      rintro _ ⟨P₁, rfl⟩; linarith [hconcat P₁ P₂0, partitionVar_nonneg α P₂0]⟩
  have hbv2 : TINT_DEF_00011_IsBV hcb α :=
    ⟨TINT_DEF_00011_totalVar a b α, by
      rintro _ ⟨P₂, rfl⟩; linarith [hconcat P₁0 P₂, partitionVar_nonneg α P₁0]⟩
  refine ⟨hbv1, hbv2, le_antisymm ?_ ?_⟩
  · unfold TINT_DEF_00011_totalVar; rw [dif_pos hab, dif_pos hac, dif_pos hcb]
    refine csSup_le ⟨_, TINT_LEM_00003_equidistant hab 1 Nat.one_pos, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    let P' := TINT_LEM_00003_insertNode P hac hcb
    have hcP' : c ∈ P'.nodes := Finset.mem_insert_self c P.nodes
    have hRef : P.Refines P' := Finset.subset_insert c P.nodes
    have h1 := partitionVar_refinement_mono α hRef
    have hsplit := TINT_LEM_00003_sum_split_at_node hac hcb P' hcP' (fun u v => |α v - α u|)
    have hL_le := le_csSup hbv1 ⟨TINT_LEM_00003_restrictLeft hac P' hcP', rfl⟩
    have hR_le := le_csSup hbv2 ⟨TINT_LEM_00003_restrictRight hcb P' hcP', rfl⟩
    have hvarP' : TINT_DEF_00011_partitionVar α P' =
        TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictLeft hac P' hcP') +
        TINT_DEF_00011_partitionVar α (TINT_LEM_00003_restrictRight hcb P' hcP') := hsplit.2.2
    linarith
  · have hstep1 : ∀ P₂ : TINT_DEF_00003_Partition c b hcb,
        TINT_DEF_00011_totalVar a c α + TINT_DEF_00011_partitionVar α P₂ ≤
          TINT_DEF_00011_totalVar a b α := by
      intro P₂
      have hle : TINT_DEF_00011_totalVar a c α ≤
          TINT_DEF_00011_totalVar a b α - TINT_DEF_00011_partitionVar α P₂ := by
        unfold TINT_DEF_00011_totalVar; rw [dif_pos hac]
        refine csSup_le ⟨_, P₁0, rfl⟩ ?_
        rintro _ ⟨P₁, rfl⟩
        have hc := hconcat P₁ P₂
        unfold TINT_DEF_00011_totalVar at hc
        linarith
      linarith
    have hstep2 : TINT_DEF_00011_totalVar c b α ≤
        TINT_DEF_00011_totalVar a b α - TINT_DEF_00011_totalVar a c α := by
      unfold TINT_DEF_00011_totalVar; rw [dif_pos hcb]
      refine csSup_le ⟨_, P₂0, rfl⟩ ?_
      rintro _ ⟨P₂, rfl⟩
      have h1 := hstep1 P₂
      unfold TINT_DEF_00011_totalVar at h1
      linarith
    linarith

/-! ### `TINT-THM-00018` (§3.5.7): Descomposición de Jordan y extensión de Riemann–Stieltjes a `BV` -/

/-- `TINT-THM-00018` (Parte 1): Teorema de descomposición de Jordan (1881):
`α ∈ BV([a, b]) ↔ ∃ α₁ α₂` no decrecientes en `[a, b]` con `α = α₁ - α₂` en `[a, b]`. -/
theorem TINT_THM_00018_jordan_decomposition {a b : ℝ} (hab : a < b) {α : ℝ → ℝ} :
    TINT_DEF_00011_IsBV hab α ↔
      ∃ α₁ α₂ : ℝ → ℝ,
        MonotoneOn α₁ (Set.Icc a b) ∧
        MonotoneOn α₂ (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x := by
  constructor
  · intro hα
    let α₁ : ℝ → ℝ := fun x => TINT_DEF_00011_totalVar a x α
    let α₂ : ℝ → ℝ := fun x => α₁ x - α x
    have hdiff_eq : ∀ (x y : ℝ), a ≤ x → (hxy : x < y) → y ≤ b →
        TINT_DEF_00011_IsBV hxy α ∧
        α₁ y - α₁ x = TINT_DEF_00011_totalVar x y α := by
      intro x y hax hxy hyb
      rcases eq_or_lt_of_le hax with rfl | hax_lt
      · rcases eq_or_lt_of_le hyb with rfl | hyb_lt
        · exact ⟨hα, by dsimp only [α₁]; rw [TINT_DEF_00011_totalVar_self, sub_zero]⟩
        · have h1 := TINT_PRO_00018_interval_additivity hxy hyb_lt hα
          exact ⟨h1.1, by dsimp only [α₁]; rw [TINT_DEF_00011_totalVar_self, sub_zero]⟩
      · rcases eq_or_lt_of_le hyb with rfl | hyb_lt
        · have h1 := TINT_PRO_00018_interval_additivity hax_lt hxy hα
          exact ⟨h1.2.1, by dsimp only [α₁]; linarith [h1.2.2]⟩
        · have h1 := TINT_PRO_00018_interval_additivity (lt_trans hax_lt hxy) hyb_lt hα
          have h2 := TINT_PRO_00018_interval_additivity hax_lt hxy h1.1
          exact ⟨h2.2.1, by dsimp only [α₁]; linarith [h2.2.2]⟩
    refine ⟨α₁, α₂, ?_, ?_, fun x _ => by dsimp only [α₂]; ring⟩
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · obtain ⟨hbv_xy, heq⟩ := hdiff_eq x y hx.1 hlt hy.2
        linarith [totalVar_nonneg hlt hbv_xy]
    · intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · obtain ⟨hbv_xy, heq⟩ := hdiff_eq x y hx.1 hlt hy.2
        have hbd_y := (TINT_PRO_00018_bounded hlt hbv_xy (Set.right_mem_Icc.mpr (le_of_lt hlt))).1
        have hle_abs : α y - α x ≤ |α y - α x| := le_abs_self _
        dsimp only [α₂]; linarith
  · rintro ⟨α₁, α₂, h₁, h₂, hEq⟩
    have hbv1 := (TINT_PRO_00018_monotone_bv hab h₁).1
    have hbv2 := (TINT_PRO_00018_monotone_bv hab h₂).1
    have hbv_neg2 := (TINT_PRO_00018_smul hab (-1) hbv2).1
    have hbv_diff := (TINT_PRO_00018_add hab hbv1 hbv_neg2).1
    obtain ⟨B, hB⟩ := hbv_diff
    refine ⟨B, ?_⟩
    rintro _ ⟨P, rfl⟩
    have hP_eq : TINT_DEF_00011_partitionVar α P =
        TINT_DEF_00011_partitionVar (fun x => α₁ x + (-1) * α₂ x) P := by
      unfold TINT_DEF_00011_partitionVar
      refine Finset.sum_congr rfl fun k _ => ?_
      have hL := hEq (P.leftPt k) (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
      have hR := hEq (P.rightPt k) (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
      rw [hL, hR]; ring_nf
    rw [hP_eq]
    exact hB ⟨P, rfl⟩

/-- `TINT-THM-00018` (Parte 2): Integrabilidad de toda función continua respecto de `α ∈ BV([a, b])`,
fórmula por descomposición de Jordan y estimación `|∫ f dα| ≤ (sup |f|) · V_a^b(α)`. -/
theorem TINT_THM_00018_continuous_bv_integrable {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hα : TINT_DEF_00011_IsBV hab α) :
    TINT_DEF_00010_RSIntegrable hab f α ∧
    (∀ α₁ α₂ : ℝ → ℝ, MonotoneOn α₁ (Set.Icc a b) → MonotoneOn α₂ (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) →
      TINT_DEF_00010_rsIntegral hab f α =
        TINT_DEF_00010_rsIntegral hab f α₁ - TINT_DEF_00010_rsIntegral hab f α₂) ∧
    |TINT_DEF_00010_rsIntegral hab f α| ≤
      sSup ((fun x => |f x|) '' Set.Icc a b) * TINT_DEF_00011_totalVar a b α := by
  have hcongr_int : ∀ {β : ℝ → ℝ}, (∀ x ∈ Set.Icc a b, α x = β x) →
      TINT_DEF_00010_RSIntegrable hab f β →
      TINT_DEF_00010_RSIntegrable hab f α ∧
      TINT_DEF_00010_rsIntegral hab f α = TINT_DEF_00010_rsIntegral hab f β := by
    intro β hEq hβ
    have hHas : TINT_DEF_00010_HasRSIntegral hab f α (TINT_DEF_00010_rsIntegral hab f β) := by
      intro ε hε
      obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hβ ε hε
      refine ⟨P₀, fun P hRef ξ => ?_⟩
      have hsum : TINT_DEF_00010_rsSum f α P ξ = TINT_DEF_00010_rsSum f β P ξ := by
        unfold TINT_DEF_00010_rsSum
        refine Finset.sum_congr rfl fun k _ => ?_
        have hL := hEq (P.leftPt k) (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        have hR := hEq (P.rightPt k) (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt (P.leftPt_lt_rightPt k))))
        rw [hL, hR]
      rw [hsum]; exact hP₀ P hRef ξ
    exact ⟨⟨_, hHas⟩, hasRSIntegral_iff_eq hHas⟩
  have hdecomp_eq : ∀ α₁ α₂ : ℝ → ℝ, MonotoneOn α₁ (Set.Icc a b) → MonotoneOn α₂ (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) →
      TINT_DEF_00010_RSIntegrable hab f α ∧
      TINT_DEF_00010_rsIntegral hab f α =
        TINT_DEF_00010_rsIntegral hab f α₁ - TINT_DEF_00010_rsIntegral hab f α₂ := by
    intro α₁ α₂ h₁ h₂ hEq
    have hint1 := TINT_THM_00016_continuous_integrable hab hf h₁
    have hint2 := TINT_THM_00016_continuous_integrable hab hf h₂
    have hneg2 := TINT_PRO_00017_smul_right (-1) hint2
    have hdiff := TINT_PRO_00017_add_right hint1 hneg2.1
    have hcon := hcongr_int (β := fun x => α₁ x + (-1) * α₂ x)
      (fun x hx => by rw [hEq x hx]; ring) hdiff.1
    refine ⟨hcon.1, ?_⟩
    rw [hcon.2, hdiff.2, hneg2.2]; ring
  obtain ⟨α₁, α₂, h₁, h₂, hEq⟩ := (TINT_THM_00018_jordan_decomposition hab).mp hα
  have hint : TINT_DEF_00010_RSIntegrable hab f α := (hdecomp_eq α₁ α₂ h₁ h₂ hEq).1
  refine ⟨hint, fun β₁ β₂ hb₁ hb₂ hEq' => (hdecomp_eq β₁ β₂ hb₁ hb₂ hEq').2, ?_⟩
  set M := sSup ((fun x => |f x|) '' Set.Icc a b)
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hf).isBounded.subset_closedBall (0 : ℝ)
  have hbaM : BddAbove ((fun x => |f x|) '' Set.Icc a b) :=
    ⟨R, by rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨x, hx, rfl⟩⟩
  have hM_ge : ∀ x ∈ Set.Icc a b, |f x| ≤ M := fun x hx => le_csSup hbaM ⟨x, hx, rfl⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (f a)) (hM_ge a ⟨le_rfl, le_of_lt hab⟩)
  by_contra hlt; push Not at hlt
  set ε := |TINT_DEF_00010_rsIntegral hab f α| - M * TINT_DEF_00011_totalVar a b α
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨P₀, hP₀⟩ := rsIntegral_spec hint ε hε
  let ξ := TINT_DEF_00003_leftTag P₀
  have hdist := hP₀ P₀ (Finset.Subset.refl _) ξ
  have hsum_le : |TINT_DEF_00010_rsSum f α P₀ ξ| ≤ M * TINT_DEF_00011_totalVar a b α := by
    calc |TINT_DEF_00010_rsSum f α P₀ ξ|
        ≤ ∑ k : Fin P₀.n, |f (ξ.ξ k) * (α (P₀.rightPt k) - α (P₀.leftPt k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin P₀.n, M * |α (P₀.rightPt k) - α (P₀.leftPt k)| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (hM_ge (ξ.ξ k) (P₀.subinterval_subset_Icc k (ξ.mem_sub k))) (abs_nonneg _)
      _ = M * TINT_DEF_00011_partitionVar α P₀ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * TINT_DEF_00011_totalVar a b α :=
          mul_le_mul_of_nonneg_left (partitionVar_le_totalVar hα P₀) hM_nn
  have htri : |TINT_DEF_00010_rsIntegral hab f α| ≤
      |TINT_DEF_00010_rsSum f α P₀ ξ| + |TINT_DEF_00010_rsSum f α P₀ ξ - TINT_DEF_00010_rsIntegral hab f α| := by
    have hEq : TINT_DEF_00010_rsIntegral hab f α =
        TINT_DEF_00010_rsSum f α P₀ ξ - (TINT_DEF_00010_rsSum f α P₀ ξ - TINT_DEF_00010_rsIntegral hab f α) := by ring
    calc |TINT_DEF_00010_rsIntegral hab f α|
        = |TINT_DEF_00010_rsSum f α P₀ ξ - (TINT_DEF_00010_rsSum f α P₀ ξ - TINT_DEF_00010_rsIntegral hab f α)| := by rw [← hEq]
      _ ≤ |TINT_DEF_00010_rsSum f α P₀ ξ| + |TINT_DEF_00010_rsSum f α P₀ ξ - TINT_DEF_00010_rsIntegral hab f α| :=
          abs_sub _ _
  dsimp only [ε] at hdist
  linarith

/-! ### `TINT-CEX-00009` (§3.5.8): Discontinuidad común en `1/2` y contraste unilateral -/

/-- Función escalón `α = f₁` continua por la derecha en `1/2`. -/
noncomputable def TINT_CEX_00009_stepRight (x : ℝ) : ℝ :=
  if x < 1 / 2 then 0 else 1

/-- Función escalón `f₂` continua por la izquierda en `1/2`. -/
noncomputable def TINT_CEX_00009_stepLeft (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0 else 1

/-- `TINT-CEX-00009`: Fracaso de `∫_0^1 f₁ dα` ante discontinuidad común del mismo lado en `1/2`
y contraste con `f₂ ∈ ℛ(α; [0, 1])` (integral `0` por refinamiento, pero sin límite por malla). -/
theorem TINT_CEX_00009_common_discontinuity_and_contrast :
    let h01 : (0 : ℝ) < 1 := zero_lt_one
    (∀ P : TINT_DEF_00003_Partition 0 1 h01,
      TINT_DEF_00010_dsLowerSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P = 0 ∧
      TINT_DEF_00010_dsUpperSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P = 1 ∧
      ∃ ξ₀ ξ₁ : TINT_DEF_00003_Tag P,
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P ξ₀ = 0 ∧
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P ξ₁ = 1) ∧
    ¬ TINT_DEF_00010_RSIntegrable h01 TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight ∧
    (TINT_DEF_00010_RSIntegrable h01 TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight ∧
     TINT_DEF_00010_rsIntegral h01 TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight = 0) ∧
    (∀ m : ℕ, 1 ≤ m →
      let E := TINT_LEM_00003_equidistant h01 (2 * m + 1) (by omega)
      ∃ ξ₀ ξ₁ : TINT_DEF_00003_Tag E,
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight E ξ₀ = 0 ∧
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight E ξ₁ = 1) := by
  intro h01
  -- Lema de índice único `j` con `x_{j-1} < 1/2 ≤ x_j`
  have hjump : ∀ P : TINT_DEF_00003_Partition 0 1 h01,
      ∃ j : Fin P.n, P.leftPt j < 1 / 2 ∧ (1 / 2 : ℝ) ≤ P.rightPt j ∧
        (∀ (f : ℝ → ℝ) (ξ : TINT_DEF_00003_Tag P),
          TINT_DEF_00010_rsSum f TINT_CEX_00009_stepRight P ξ = f (ξ.ξ j)) ∧
        (∀ f : ℝ → ℝ,
          TINT_DEF_00010_dsLowerSum f TINT_CEX_00009_stepRight P = TINT_DEF_00004_subInf f P j ∧
          TINT_DEF_00010_dsUpperSum f TINT_CEX_00009_stepRight P = TINT_DEF_00004_subSup f P j) := by
    intro P
    classical
    let S : Finset (Fin P.n) := Finset.univ.filter (fun k : Fin P.n => (1 / 2 : ℝ) ≤ P.rightPt k)
    have hSne : S.Nonempty := by
      refine ⟨⟨P.n - 1, by have := P.n_pos; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hsucc : (⟨P.n - 1, by have := P.n_pos; omega⟩ : Fin P.n).succ = Fin.last P.n := by
        ext; simp; have := P.n_pos; omega
      rw [TINT_DEF_00003_Partition.rightPt, hsucc, P.pts_last]; norm_num
    let j : Fin P.n := S.min' hSne
    have hjR : (1 / 2 : ℝ) ≤ P.rightPt j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hjL : P.leftPt j < 1 / 2 := by
      by_cases hj0 : j.val = 0
      · have h0 : j.castSucc = 0 := Fin.ext hj0
        rw [TINT_DEF_00003_Partition.leftPt, h0, P.pts_zero]; norm_num
      · let jprev : Fin P.n := ⟨j.val - 1, by omega⟩
        have hlt : jprev < j := by simp [Fin.lt_def, jprev]; omega
        have hnotS : jprev ∉ S := fun hmem => not_le_of_gt hlt (Finset.min'_le S jprev hmem)
        have hlt2 : P.rightPt jprev < 1 / 2 := by
          by_contra hge; push Not at hge
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        have heq : P.rightPt jprev = P.leftPt j := by
          unfold TINT_DEF_00003_Partition.rightPt TINT_DEF_00003_Partition.leftPt
          congr 1; ext; simp [jprev]; omega
        linarith
    have hΔj : TINT_CEX_00009_stepRight (P.rightPt j) - TINT_CEX_00009_stepRight (P.leftPt j) = 1 := by
      have h1 : ¬ (P.rightPt j < 1 / 2) := not_lt.mpr hjR
      dsimp only [TINT_CEX_00009_stepRight]; rw [if_neg h1, if_pos hjL]; norm_num
    have hΔother : ∀ k : Fin P.n, k ≠ j →
        TINT_CEX_00009_stepRight (P.rightPt k) - TINT_CEX_00009_stepRight (P.leftPt k) = 0 := by
      intro k hkj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
      · have hkR : P.rightPt k < 1 / 2 := by
          have hle : k.succ ≤ j.castSucc := by simp [Fin.le_def]; omega
          exact lt_of_le_of_lt (P.pts_strictMono.monotone hle) hjL
        have hkL : P.leftPt k < 1 / 2 := lt_trans (P.leftPt_lt_rightPt k) hkR
        dsimp only [TINT_CEX_00009_stepRight]; rw [if_pos hkR, if_pos hkL]; norm_num
      · have hkL : (1 / 2 : ℝ) ≤ P.leftPt k := by
          have hle : j.succ ≤ k.castSucc := by simp [Fin.le_def]; omega
          exact le_trans hjR (P.pts_strictMono.monotone hle)
        have hkR : (1 / 2 : ℝ) ≤ P.rightPt k := le_trans hkL (le_of_lt (P.leftPt_lt_rightPt k))
        dsimp only [TINT_CEX_00009_stepRight]; rw [if_neg (not_lt.mpr hkL), if_neg (not_lt.mpr hkR)]; norm_num
    refine ⟨j, hjL, hjR, ?_, ?_⟩
    · intro f ξ
      unfold TINT_DEF_00010_rsSum
      rw [Finset.sum_eq_single j (fun k _ hkj => by rw [hΔother k hkj, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), hΔj, mul_one]
    · intro f
      constructor
      · unfold TINT_DEF_00010_dsLowerSum
        rw [Finset.sum_eq_single j (fun k _ hkj => by rw [hΔother k hkj, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h), hΔj, mul_one]
      · unfold TINT_DEF_00010_dsUpperSum
        rw [Finset.sum_eq_single j (fun k _ hkj => by rw [hΔother k hkj, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h), hΔj, mul_one]
  -- Parte 1: `f₁ = α`
  have hpart1 : ∀ P : TINT_DEF_00003_Partition 0 1 h01,
      TINT_DEF_00010_dsLowerSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P = 0 ∧
      TINT_DEF_00010_dsUpperSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P = 1 ∧
      ∃ ξ₀ ξ₁ : TINT_DEF_00003_Tag P,
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P ξ₀ = 0 ∧
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight P ξ₁ = 1 := by
    intro P
    obtain ⟨j, hjL, hjR, hrs, hds⟩ := hjump P
    have hbd : ∀ x : ℝ, (0 : ℝ) ≤ TINT_CEX_00009_stepRight x ∧ TINT_CEX_00009_stepRight x ≤ 1 := fun x => by
      dsimp [TINT_CEX_00009_stepRight]; split_ifs <;> norm_num
    have hinf0 : TINT_DEF_00004_subInf TINT_CEX_00009_stepRight P j = 0 := by
      have hne : (TINT_CEX_00009_stepRight '' Set.Icc (P.leftPt j) (P.rightPt j)).Nonempty :=
        ⟨_, P.leftPt j, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt j)⟩, rfl⟩
      have hbb : BddBelow (TINT_CEX_00009_stepRight '' Set.Icc (P.leftPt j) (P.rightPt j)) :=
        ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (hbd x).1⟩
      apply le_antisymm
      · have hle := csInf_le hbb ⟨P.leftPt j, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt j)⟩, rfl⟩
        have h0 : TINT_CEX_00009_stepRight (P.leftPt j) = 0 := if_pos hjL
        change sInf (TINT_CEX_00009_stepRight '' Set.Icc (P.leftPt j) (P.rightPt j)) ≤ 0
        linarith
      · refine le_csInf hne ?_; rintro _ ⟨x, _, rfl⟩; exact (hbd x).1
    have hsup1 : TINT_DEF_00004_subSup TINT_CEX_00009_stepRight P j = 1 := by
      have hne : (TINT_CEX_00009_stepRight '' Set.Icc (P.leftPt j) (P.rightPt j)).Nonempty :=
        ⟨_, P.rightPt j, ⟨le_of_lt (P.leftPt_lt_rightPt j), le_rfl⟩, rfl⟩
      have hba : BddAbove (TINT_CEX_00009_stepRight '' Set.Icc (P.leftPt j) (P.rightPt j)) :=
        ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (hbd x).2⟩
      apply le_antisymm
      · refine csSup_le hne ?_; rintro _ ⟨x, _, rfl⟩; exact (hbd x).2
      · have hge := le_csSup hba ⟨P.rightPt j, ⟨le_of_lt (P.leftPt_lt_rightPt j), le_rfl⟩, rfl⟩
        have h1 : TINT_CEX_00009_stepRight (P.rightPt j) = 1 := if_neg (not_lt.mpr hjR)
        change 1 ≤ sSup (TINT_CEX_00009_stepRight '' Set.Icc (P.leftPt j) (P.rightPt j))
        linarith
    let ξ₀ : TINT_DEF_00003_Tag P := TINT_DEF_00003_leftTag P
    let ξ₁ : TINT_DEF_00003_Tag P := ⟨fun k => P.rightPt k, fun k => ⟨le_of_lt (P.leftPt_lt_rightPt k), le_rfl⟩⟩
    refine ⟨(hds _).1.trans hinf0, (hds _).2.trans hsup1, ξ₀, ξ₁, ?_, ?_⟩
    · rw [hrs]; exact if_pos hjL
    · rw [hrs]; exact if_neg (not_lt.mpr hjR)
  have hnot1 : ¬ TINT_DEF_00010_RSIntegrable h01 TINT_CEX_00009_stepRight TINT_CEX_00009_stepRight := by
    have hα_mono : MonotoneOn TINT_CEX_00009_stepRight (Set.Icc 0 1) := by
      intro x _ y _ hxy
      dsimp only [TINT_CEX_00009_stepRight]
      split_ifs with h1 h2
      · exact le_rfl
      · norm_num
      · linarith
      · exact le_rfl
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ TINT_CEX_00009_stepRight x ∧ TINT_CEX_00009_stepRight x ≤ 1 :=
      fun x _ => by dsimp [TINT_CEX_00009_stepRight]; split_ifs <;> norm_num
    rw [(TINT_PRO_00017_ds_criterion h01 hα_mono hbd).2.2.1]
    intro hall
    obtain ⟨P, hP⟩ := hall (1 / 2) (by norm_num)
    have h1 := hpart1 P
    linarith [h1.1, h1.2.1]
  -- Parte 2: `f₂ ∈ ℛ(α; [0, 1])` con integral `0`
  have hpart2 : TINT_DEF_00010_RSIntegrable h01 TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight ∧
      TINT_DEF_00010_rsIntegral h01 TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight = 0 := by
    have hHas : TINT_DEF_00010_HasRSIntegral h01 TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight 0 := by
      intro ε hε
      let P₀ : TINT_DEF_00003_Partition 0 1 h01 :=
        { nodes := {0, 1 / 2, 1}, left_mem := by simp, right_mem := by simp
          subset_Icc := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> norm_num }
      refine ⟨P₀, fun P hRef ξ => ?_⟩
      obtain ⟨j, hjL, hjR, hrs, _⟩ := hjump P
      have hhalf_in : (1 / 2 : ℝ) ∈ P.nodes := hRef (by simp [P₀])
      have hjR_eq : P.rightPt j = 1 / 2 := by
        apply le_antisymm _ hjR
        by_contra hgt; push Not at hgt
        exact P.no_node_strictly_between j hhalf_in ⟨hjL, hgt⟩
      have hξle : ξ.ξ j ≤ 1 / 2 := hjR_eq ▸ (ξ.mem_sub j).2
      rw [hrs, TINT_CEX_00009_stepLeft, if_pos hξle, sub_zero, abs_zero]
      exact hε
    exact ⟨⟨0, hHas⟩, hasRSIntegral_iff_eq hHas⟩
  -- Contraste por malla en particiones equidistantes impares `E_{2m+1}`
  have hodd : ∀ m : ℕ, 1 ≤ m →
      let E := TINT_LEM_00003_equidistant h01 (2 * m + 1) (by omega)
      ∃ ξ₀ ξ₁ : TINT_DEF_00003_Tag E,
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight E ξ₀ = 0 ∧
        TINT_DEF_00010_rsSum TINT_CEX_00009_stepLeft TINT_CEX_00009_stepRight E ξ₁ = 1 := by
    intro m _ E
    obtain ⟨j, hjL, hjR, hrs, _⟩ := hjump E
    have hnot_half : (1 / 2 : ℝ) ∉ E.nodes := by
      intro hmem
      -- Los nodos de `E_{2m+1}` son `k / (2m+1)`, ninguno igual a `1/2` pues `2k ≠ 2m+1`
      simp only [E, TINT_LEM_00003_equidistant, Finset.mem_image, Finset.mem_range] at hmem
      obtain ⟨k, _, hk⟩ := hmem
      have hden : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      have hk' : (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) = 1 / 2 := by
        simpa using hk
      have h2k : (2 : ℝ) * (k : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by
        field_simp at hk'; linarith
      have h2k_nat : 2 * k = 2 * m + 1 := by exact_mod_cast h2k
      omega
    have hjR_gt : (1 / 2 : ℝ) < E.rightPt j :=
      lt_of_le_of_ne hjR (fun heq => hnot_half (heq ▸ E.pts_mem j.succ))
    let ξ₀ : TINT_DEF_00003_Tag E := TINT_DEF_00003_leftTag E
    let ξ₁ : TINT_DEF_00003_Tag E := ⟨fun k => E.rightPt k, fun k => ⟨le_of_lt (E.leftPt_lt_rightPt k), le_rfl⟩⟩
    refine ⟨ξ₀, ξ₁, ?_, ?_⟩
    · rw [hrs]; exact if_pos (le_of_lt hjL)
    · rw [hrs]; exact if_neg (not_le.mpr hjR_gt)
  exact ⟨hpart1, hnot1, hpart2, hodd⟩

end TratadoIntegracion.Chapter3.RiemannStieltjes
