import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capítulo 1 (§1.3) — Principio de exhaución en `ℝ` y funcional de área admisible

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cinco
resultados de la Sección 1.3 del *Tratado de integración* (`TINT-C01 v1.0.0`):

- `TINT-THM-00001` (`Teorema 1.3.1`): principio de exhaución en `ℝ` (unicidad,
  convergencia y existencia en el caso monótono);
- `TINT-LEM-00001` (`Lema 1.3.2`): principio de Eudoxo–Arquímedes de reducción
  iterada;
- `TINT-CEX-00001` (`Contraejemplo 1.3.3`): fracaso de la exhaución sin brecha
  nula o sin cota bilateral;
- `TINT-DEF-00001` (`Definición 1.3.4`): funcional de área admisible sobre un
  intervalo (A1)–(A4);
- `TINT-PRO-00004` (`Proposición 1.3.5`): aditividad finita, acotación,
  constantes y localidad.

Conforme a `DQA-14`, no se importa teoría de la medida ni integración de
Mathlib: todas las definiciones y teoremas se construyen y demuestran desde
cero sobre el cuerpo ordenado completo arquimediano `ℝ`.
-/

namespace TratadoIntegracion.Chapter1.Exhaustion

open Filter Topology Finset

/-! ## `TINT-THM-00001` — Teorema 1.3.1: Principio de exhaución en `ℝ` -/

/-- `TINT-THM-00001` Parte (1) — Unicidad por compresión bilateral. -/
theorem TINT_THM_00001_exhaustion_unique
    {I C : ℕ → ℝ} {A B : ℝ}
    (hGap : Tendsto (fun n => C n - I n) atTop (nhds 0))
    (hA : ∀ n, 1 ≤ n → I n ≤ A ∧ A ≤ C n)
    (hB : ∀ n, 1 ≤ n → I n ≤ B ∧ B ≤ C n) :
    A = B := by
  by_contra hne
  have hε : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hGap |A - B| hε
  let n : ℕ := max N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hAn := hA n hn1
  have hBn := hB n hn1
  have habs : |A - B| ≤ C n - I n := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hdist : dist (C n - I n) 0 < |A - B| := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ C n - I n)] at hdist
  linarith

/-- `TINT-THM-00001` Parte (2) — Convergencia hacia el valor atrapado. -/
theorem TINT_THM_00001_exhaustion_tendsto
    {I C : ℕ → ℝ} {A : ℝ}
    (hGap : Tendsto (fun n => C n - I n) atTop (nhds 0))
    (hA : ∀ n, 1 ≤ n → I n ≤ A ∧ A ≤ C n) :
    Tendsto I atTop (nhds A) ∧ Tendsto C atTop (nhds A) := by
  have hAI : Tendsto (fun n => A - I n) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hGap
    · exact eventually_atTop.mpr ⟨1, fun n hn => by linarith [(hA n hn).1]⟩
    · exact eventually_atTop.mpr ⟨1, fun n hn => by linarith [(hA n hn).2]⟩
  have hCA : Tendsto (fun n => C n - A) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hGap
    · exact eventually_atTop.mpr ⟨1, fun n hn => by linarith [(hA n hn).2]⟩
    · exact eventually_atTop.mpr ⟨1, fun n hn => by linarith [(hA n hn).1]⟩
  have hI : Tendsto I atTop (nhds A) := by
    have hsub : Tendsto (fun n => A - (A - I n)) atTop (nhds (A - 0)) :=
      tendsto_const_nhds.sub hAI
    simpa [sub_sub_cancel] using hsub
  have hC : Tendsto C atTop (nhds A) := by
    have hadd : Tendsto (fun n => A + (C n - A)) atTop (nhds (A + 0)) :=
      tendsto_const_nhds.add hCA
    simpa [add_sub_cancel] using hadd
  exact ⟨hI, hC⟩

/-- `TINT-THM-00001` Parte (3) — Existencia y determinación en el caso monótono. -/
theorem TINT_THM_00001_exhaustion_monotone
    {I C : ℕ → ℝ}
    (hIC : ∀ n, 1 ≤ n → I n ≤ C n)
    (hGap : Tendsto (fun n => C n - I n) atTop (nhds 0))
    (hI_mono : ∀ m n, 1 ≤ m → m ≤ n → I m ≤ I n)
    (hC_anti : ∀ m n, 1 ≤ m → m ≤ n → C n ≤ C m) :
    ∃! A : ℝ,
      (∀ n, 1 ≤ n → I n ≤ A ∧ A ≤ C n) ∧
      A = sSup (Set.range (fun k : ℕ => I (k + 1))) ∧
      A = sInf (Set.range (fun k : ℕ => C (k + 1))) ∧
      Tendsto I atTop (nhds A) ∧
      Tendsto C atTop (nhds A) := by
  let I' : ℕ → ℝ := fun k => I (k + 1)
  let C' : ℕ → ℝ := fun k => C (k + 1)
  have hI'_mono : Monotone I' := fun a b hab =>
    hI_mono (a + 1) (b + 1) (Nat.succ_le_succ (Nat.zero_le a)) (Nat.succ_le_succ hab)
  have hC'_anti : Antitone C' := fun a b hab =>
    hC_anti (a + 1) (b + 1) (Nat.succ_le_succ (Nat.zero_le a)) (Nat.succ_le_succ hab)
  have hcross : ∀ m n, 1 ≤ m → 1 ≤ n → I m ≤ C n := by
    intro m n hm hn
    let k : ℕ := max m n
    have hmk : m ≤ k := le_max_left m n
    have hnk : n ≤ k := le_max_right m n
    have hk1 : 1 ≤ k := le_trans hm hmk
    exact le_trans (hI_mono m k hm hmk) (le_trans (hIC k hk1) (hC_anti n k hn hnk))
  have hI'_bdd : BddAbove (Set.range I') := by
    refine ⟨C 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hcross (k + 1) 1 (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
  have hC'_bdd : BddBelow (Set.range C') := by
    refine ⟨I 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hcross 1 (k + 1) le_rfl (Nat.succ_le_succ (Nat.zero_le k))
  have hI'_tendsto : Tendsto I' atTop (nhds (sSup (Set.range I'))) := by
    simpa [sSup_range] using tendsto_atTop_ciSup hI'_mono hI'_bdd
  have hC'_tendsto : Tendsto C' atTop (nhds (sInf (Set.range C'))) := by
    simpa [sInf_range] using tendsto_atTop_ciInf hC'_anti hC'_bdd
  have hI_tendsto : Tendsto I atTop (nhds (sSup (Set.range I'))) :=
    (tendsto_add_atTop_iff_nat 1).mp hI'_tendsto
  have hC_tendsto : Tendsto C atTop (nhds (sInf (Set.range C'))) :=
    (tendsto_add_atTop_iff_nat 1).mp hC'_tendsto
  have hsub_tendsto :
      Tendsto (fun n => C n - I n) atTop
        (nhds (sInf (Set.range C') - sSup (Set.range I'))) :=
    hC_tendsto.sub hI_tendsto
  have hdiff_zero : sInf (Set.range C') - sSup (Set.range I') = 0 :=
    tendsto_nhds_unique hsub_tendsto hGap
  have hSup_eq_Inf : sSup (Set.range I') = sInf (Set.range C') := by linarith
  refine ⟨sSup (Set.range I'), ?_, ?_⟩
  · refine ⟨?_, rfl, hSup_eq_Inf, hI_tendsto, ?_⟩
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      constructor
      · exact le_csSup hI'_bdd ⟨k, rfl⟩
      · rw [hSup_eq_Inf]
        exact csInf_le hC'_bdd ⟨k, rfl⟩
    · rwa [← hSup_eq_Inf] at hC_tendsto
  · intro B hB
    have hA_bounds : ∀ n, 1 ≤ n → I n ≤ sSup (Set.range I') ∧ sSup (Set.range I') ≤ C n := by
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨le_csSup hI'_bdd ⟨k, rfl⟩, by rw [hSup_eq_Inf]; exact csInf_le hC'_bdd ⟨k, rfl⟩⟩
    exact TINT_THM_00001_exhaustion_unique hGap hB.1 hA_bounds

/-! ## `TINT-LEM-00001` — Lema 1.3.2: Principio de Eudoxo–Arquímedes de reducción iterada -/

/-- Desigualdad de Bernoulli por inducción directa sobre `ℕ`. -/
private lemma bernoulli_ineq {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    1 + (n : ℝ) * h ≤ (1 + h) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have h1 : 0 ≤ 1 + h := by linarith
    have hmul : (1 + (n : ℝ) * h) * (1 + h) ≤ (1 + h) ^ n * (1 + h) :=
      mul_le_mul_of_nonneg_right ih h1
    have hpow : (1 + h) ^ (n + 1) = (1 + h) ^ n * (1 + h) := pow_succ (1 + h) n
    have hsq : 0 ≤ (n : ℝ) * h ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg h)
    push_cast
    nlinarith

/-- `TINT-LEM-00001` (Lema 1.3.2 — Principio de Eudoxo–Arquímedes de reducción iterada).
Para cualesquiera `M > 0`, `ε > 0` y `0 < q < 1`, existe `N ≥ 1` tal que `M * q ^ N < ε`. -/
theorem TINT_LEM_00001_eudoxus_archimedes
    {M ε q : ℝ} (hM : 0 < M) (hε : 0 < ε) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ M * q ^ N < ε := by
  let h : ℝ := (1 - q) / q
  have hh : 0 < h := div_pos (by linarith) hq0
  have h1h : 1 + h = 1 / q := by
    dsimp [h]
    field_simp
    ring
  have hq_eq : q = 1 / (1 + h) := by
    rw [h1h, one_div_one_div]
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (ε * h))
  let N : ℕ := max k 1
  have hN1 : 1 ≤ N := le_max_right k 1
  have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left k 1)
  have hN_gt : M / (ε * h) < (N : ℝ) := lt_of_lt_of_le hk hkN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hNh_pos : 0 < (N : ℝ) * h := mul_pos hN_pos hh
  have hbern : (N : ℝ) * h < (1 + h) ^ N := by
    have hb := bernoulli_ineq (le_of_lt hh) N
    linarith
  have hqN_lt : q ^ N < 1 / ((N : ℝ) * h) := by
    rw [hq_eq, one_div_pow]
    exact one_div_lt_one_div_of_lt hNh_pos hbern
  have hstep : M * (1 / ((N : ℝ) * h)) < ε := by
    have hεh : 0 < ε * h := mul_pos hε hh
    have hM_lt : M < (N : ℝ) * (ε * h) := (div_lt_iff₀ hεh).mp hN_gt
    rw [mul_one_div, div_lt_iff₀ hNh_pos]
    linarith
  refine ⟨N, hN1, ?_⟩
  exact lt_trans (mul_lt_mul_of_pos_left hqN_lt hM) hstep

/-! ## `TINT-CEX-00001` — Contraejemplo 1.3.3: Necesidad de brecha nula y cota bilateral -/

/-- `TINT-CEX-00001` (Contraejemplo 1.3.3 — Fracaso de la exhaución sin brecha nula
o sin cota bilateral). -/
theorem TINT_CEX_00001_exhaustion_necessity :
    let I : ℕ → ℝ := fun n => 1 - 1 / (n : ℝ)
    let C : ℕ → ℝ := fun n => 2 + 1 / (n : ℝ)
    ((∀ n, 1 ≤ n → I n < I (n + 1)) ∧
     (∀ n, 1 ≤ n → C (n + 1) < C n) ∧
     (∀ n, 1 ≤ n → I n < C n) ∧
     Tendsto (fun n => C n - I n) atTop (nhds 1) ∧
     (1 : ℝ) ≠ 0 ∧
     (∀ A : ℝ, 1 ≤ A → A ≤ 2 → ∀ n, 1 ≤ n → I n ≤ A ∧ A ≤ C n)) ∧
    (Tendsto I atTop (nhds 1) ∧
     (∀ A : ℝ, 1 ≤ A → ∀ n, 1 ≤ n → I n ≤ A) ∧
     (1 : ℝ) ≠ 2) := by
  dsimp only
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hlt : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN hNn
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn_pos)]
    exact (div_lt_iff₀ hn_pos).mpr (by
      have h1 : 1 < (n : ℝ) * ε := by
        have := (div_lt_iff₀ hε).mp hlt
        linarith
      linarith)
  have hinv_pos : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < 1 / (n : ℝ) := fun n hn =>
    one_div_pos.mpr (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hinv_dec : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact one_div_lt_one_div_of_lt hn_pos hlt
  refine ⟨⟨?_, ?_, ?_, ?_, one_ne_zero, ?_⟩, ⟨?_, ?_, by norm_num⟩⟩
  · intro n hn
    linarith [hinv_dec n hn]
  · intro n hn
    linarith [hinv_dec n hn]
  · intro n hn
    linarith [hinv_pos n hn]
  · have hgap : Tendsto (fun n : ℕ => (1 : ℝ) + 2 * (1 / (n : ℝ))) atTop (nhds (1 + 2 * 0)) :=
      tendsto_const_nhds.add (hinv_zero.const_mul 2)
    have heq : (fun n : ℕ => (2 + 1 / (n : ℝ)) - (1 - 1 / (n : ℝ))) =
        (fun n : ℕ => (1 : ℝ) + 2 * (1 / (n : ℝ))) := by
      funext n; ring
    rw [heq]
    simpa using hgap
  · intro A hA1 hA2 n hn
    have hp := hinv_pos n hn
    constructor <;> linarith
  · have hI : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv_zero
    simpa using hI
  · intro A hA1 n hn
    linarith [hinv_pos n hn]

/-! ## `TINT-DEF-00001` — Definición 1.3.4: Funcional de área admisible -/

/-- `TINT-DEF-00001` (Definición 1.3.4 — Funcional de área admisible sobre un intervalo).
Especificación axiomática provisional (A1)–(A3) para una función `f` sobre `[a, b]`. -/
structure TINT_DEF_00001_AdmissibleArea (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) where
  area : ℝ → ℝ → ℝ
  /-- (A1) Normalización degenerada. -/
  A1_zero : ∀ u, a ≤ u → u ≤ b → area u u = 0
  /-- (A2) Aditividad finita por intervalos. -/
  A2_add : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
    area u w = area u v + area v w
  /-- (A3) Encierro por cotas constantes. -/
  A3_bounds : ∀ u v m M, a ≤ u → u ≤ v → v ≤ b →
    (∀ t, u ≤ t → t ≤ v → m ≤ f t ∧ f t ≤ M) →
    m * (v - u) ≤ area u v ∧ area u v ≤ M * (v - u)

/-- `TINT-DEF-00001` (Definición 1.3.4 — Familia aditiva de funcionales de área, (A1)–(A4)). -/
structure TINT_DEF_00001_AdditiveAreaFamily (a b : ℝ) (hab : a < b)
    (F : Set (ℝ → ℝ)) where
  area : (ℝ → ℝ) → ℝ → ℝ → ℝ
  A1_zero : ∀ f ∈ F, ∀ u, a ≤ u → u ≤ b → area f u u = 0
  A2_add : ∀ f ∈ F, ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
    area f u w = area f u v + area f v w
  A3_bounds : ∀ f ∈ F, ∀ u v m M, a ≤ u → u ≤ v → v ≤ b →
    (∀ t, u ≤ t → t ≤ v → m ≤ f t ∧ f t ≤ M) →
    m * (v - u) ≤ area f u v ∧ area f u v ≤ M * (v - u)
  /-- (A4) Aditividad funcional en el integrando. -/
  A4_add_fun : ∀ f g, f ∈ F → g ∈ F → (fun t => f t + g t) ∈ F →
    ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      area (fun t => f t + g t) u v = area f u v + area g u v

/-- Proyección canónica de una familia aditiva a un funcional admisible individual. -/
def TINT_DEF_00001_AdditiveAreaFamily.toAdmissible
    {a b : ℝ} {hab : a < b} {F : Set (ℝ → ℝ)}
    (𝒜 : TINT_DEF_00001_AdditiveAreaFamily a b hab F)
    {f : ℝ → ℝ} (hf : f ∈ F) : TINT_DEF_00001_AdmissibleArea a b hab f where
  area := 𝒜.area f
  A1_zero := 𝒜.A1_zero f hf
  A2_add := 𝒜.A2_add f hf
  A3_bounds := 𝒜.A3_bounds f hf

/-! ## `TINT-PRO-00004` — Proposición 1.3.5: Aditividad finita, acotación, constantes y localidad -/

/-- Lema auxiliar de monotonía acumulada para nodos ordenados. -/
private lemma nodes_mono {x : ℕ → ℝ} {n : ℕ}
    (hstep : ∀ k, k < n → x k ≤ x (k + 1)) :
    ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
  intro i j hij hjn
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    rw [hi]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      have hj : j < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hjn
      exact le_trans (ih hij' (le_of_lt hj)) (hstep j hj)

/-- `TINT-PRO-00004` Parte (1) — Aditividad finita sobre cualquier subdivisión ordenada. -/
theorem TINT_PRO_00004_finite_additivity
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab f)
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ → ℝ)
    (h0 : a ≤ x 0) (hn_le : x n ≤ b)
    (hstep : ∀ k, k < n → x k ≤ x (k + 1)) :
    𝒜.area (x 0) (x n) = ∑ k ∈ Finset.Icc 1 n, 𝒜.area (x (k - 1)) (x k) := by
  induction n with
  | zero =>
    omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hstep_prev : ∀ k, k < m + 1 → x k ≤ x (k + 1) :=
        fun k hk => hstep k (Nat.lt_succ_of_lt hk)
      have hx0_le : x 0 ≤ x (m + 1) :=
        nodes_mono hstep 0 (m + 1) (Nat.zero_le _) (Nat.le_succ _)
      have hxm_le : x (m + 1) ≤ x (m + 2) :=
        hstep (m + 1) (Nat.lt_succ_self (m + 1))
      have hxm_le_b : x (m + 1) ≤ b := le_trans hxm_le hn_le
      have hsplit := 𝒜.A2_add (x 0) (x (m + 1)) (x (m + 2)) h0 hx0_le hxm_le hn_le
      have hprev := ih hm1 hxm_le_b hstep_prev
      rw [hsplit, hprev, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (m + 1)))]
      simp

/-- `TINT-PRO-00004` Parte (2) — Acotación lineal por cota uniforme `|f(t)| ≤ K`. -/
theorem TINT_PRO_00004_abs_bound
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab f)
    {K u v : ℝ} (hbound : ∀ t, a ≤ t → t ≤ b → |f t| ≤ K)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    |𝒜.area u v| ≤ K * (v - u) := by
  have hA3 := 𝒜.A3_bounds u v (-K) K hau huv hvb (fun t hut htv => by
    have hft := hbound t (le_trans hau hut) (le_trans htv hvb)
    exact abs_le.mp hft)
  rw [abs_le]
  constructor <;> linarith

/-- `TINT-PRO-00004` Parte (3) — Evaluación exacta de funciones constantes en `[u, v]`. -/
theorem TINT_PRO_00004_const
    {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (𝒜 : TINT_DEF_00001_AdmissibleArea a b hab f)
    {c u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hconst : ∀ t, u ≤ t → t ≤ v → f t = c) :
    𝒜.area u v = c * (v - u) := by
  have hA3 := 𝒜.A3_bounds u v c c hau huv hvb (fun t hut htv => by
    rw [hconst t hut htv]; exact ⟨le_rfl, le_rfl⟩)
  linarith

/-- `TINT-PRO-00004` Parte (4) — Localidad bajo aditividad en el integrando (A1)–(A4). -/
theorem TINT_PRO_00004_locality
    {a b : ℝ} {hab : a < b} {F : Set (ℝ → ℝ)}
    (𝒜 : TINT_DEF_00001_AdditiveAreaFamily a b hab F)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F)
    (hdiff : (fun t => f₁ t - f₂ t) ∈ F)
    {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (heq : ∀ t, u ≤ t → t ≤ v → f₁ t = f₂ t) :
    𝒜.area f₁ u v = 𝒜.area f₂ u v := by
  let d : ℝ → ℝ := fun t => f₁ t - f₂ t
  have hfun : (fun t => f₂ t + d t) = f₁ := by
    funext t
    dsimp [d]
    ring
  have hfsum : (fun t => f₂ t + d t) ∈ F := by
    rw [hfun]
    exact hf₁
  have hadd := 𝒜.A4_add_fun f₂ d hf₂ hdiff hfsum u v hau huv hvb
  rw [hfun] at hadd
  have hd_zero : 𝒜.area d u v = 0 := by
    have hconst := TINT_PRO_00004_const (𝒜.toAdmissible hdiff) hau huv hvb (c := 0) (fun t hut htv => by
      rw [heq t hut htv]
      ring)
    simpa [TINT_DEF_00001_AdditiveAreaFamily.toAdmissible] using hconst
  linarith

end TratadoIntegracion.Chapter1.Exhaustion
