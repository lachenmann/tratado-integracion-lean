import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter2.Pathologies
import TratadoIntegracion.Chapter2.FTC
import Mathlib.Data.Rat.Denumerable

/-!
# Capítulo 4, Sección 4.2 — Crisis I: Límites bajo el signo integral y convergencia uniforme

Certificación en nivel `lean-structural` de los tres resultados de §4.2 de `TINT-C04 v1.0.0`
(`choice-use: none` en todos los nodos):

- `TINT-THM-00019`: Estabilidad de `ℛ([a, b])` bajo convergencia uniforme y conmutación límite–integral.
- `TINT-CEX-00010`: Límite puntual monótono y uniformemente acotado fuera de `ℛ([0, 1])` (hacia Dirichlet).
- `TINT-CEX-00011`: Sucesión de picos triangulares continuos con límite puntual `0` pero integral constante `1`.

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter4.UniformLimits

open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.Pathologies
open TratadoIntegracion.Chapter2.FTC

/-! ### `TINT-THM-00019` (§4.2.1): Estabilidad bajo convergencia uniforme -/

/-- `TINT-THM-00019`: Si `(f_n)` es una sucesión en `ℛ([a, b])` que converge uniformemente a `f`
sobre `[a, b]`, entonces `f ∈ ℛ([a, b])` y `∫_a^b f_n → ∫_a^b f`. -/
theorem TINT_THM_00019_uniform_limit {a b : ℝ} (hab : a < b)
    (fseq : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hfseq : ∀ n : ℕ, fseq n ∈ TINT_NOT_00002_RiemannSet hab)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |fseq n x - f x| < ε) :
    f ∈ TINT_NOT_00002_RiemannSet hab ∧
    Filter.Tendsto (fun n => TINT_NOT_00002_integral hab (fseq n))
      Filter.atTop (nhds (TINT_NOT_00002_integral hab f)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  -- Acotación de `f` en `[a, b]`
  obtain ⟨N₀, hN₀⟩ := hunif 1 one_pos
  obtain ⟨m₀, M₀, hbd₀⟩ := (hfseq N₀).1
  have hbd_f : ∀ x ∈ Set.Icc a b, m₀ - 1 ≤ f x ∧ f x ≤ M₀ + 1 := by
    intro x hx
    have hdiff := abs_lt.mp (hN₀ N₀ le_rfl x hx)
    have h0 := hbd₀ x hx
    exact ⟨by linarith, by linarith⟩
  -- Integrabilidad de `f` mediante el criterio de Darboux (`TINT-THM-00006`)
  have hf_int : f ∈ TINT_NOT_00002_RiemannSet hab := by
    rw [TINT_THM_00006_darboux_criterion hab hbd_f]
    intro ε hε
    set η : ℝ := ε / (3 * (b - a))
    have hη : 0 < η := by positivity
    obtain ⟨N, hN⟩ := hunif η hη
    obtain ⟨mN, MN, hbdN⟩ := (hfseq N).1
    obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hbdN).mp (hfseq N) (ε / 3) (by linarith)
    refine ⟨P, ?_⟩
    have hosc_le : ∀ k : Fin P.n,
        TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k ≤
        (TINT_DEF_00004_subSup (fseq N) P k - TINT_DEF_00004_subInf (fseq N) P k) + 2 * η := by
      intro k
      have hne : (f '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
        ⟨f (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
      have hneN : (fseq N '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
        ⟨fseq N (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
      have hbdd_supN : BddAbove (fseq N '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨MN, by rintro _ ⟨x, hx, rfl⟩; exact (hbdN x (P.subinterval_subset_Icc k hx)).2⟩
      have hbdd_infN : BddBelow (fseq N '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
        ⟨mN, by rintro _ ⟨x, hx, rfl⟩; exact (hbdN x (P.subinterval_subset_Icc k hx)).1⟩
      have hsup : TINT_DEF_00004_subSup f P k ≤ TINT_DEF_00004_subSup (fseq N) P k + η := by
        unfold TINT_DEF_00004_subSup
        refine csSup_le hne ?_
        rintro _ ⟨x, hx, rfl⟩
        have hd := abs_lt.mp (hN N le_rfl x (P.subinterval_subset_Icc k hx))
        have hle := le_csSup hbdd_supN ⟨x, hx, rfl⟩
        linarith
      have hinf : TINT_DEF_00004_subInf (fseq N) P k - η ≤ TINT_DEF_00004_subInf f P k := by
        unfold TINT_DEF_00004_subInf
        refine le_csInf hne ?_
        rintro _ ⟨x, hx, rfl⟩
        have hd := abs_lt.mp (hN N le_rfl x (P.subinterval_subset_Icc k hx))
        have hge := csInf_le hbdd_infN ⟨x, hx, rfl⟩
        linarith
      linarith
    have hsum : TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P ≤
        (TINT_DEF_00004_upperSum (fseq N) P - TINT_DEF_00004_lowerSum (fseq N) P) + 2 * η * (b - a) := by
      unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      calc ∑ k : Fin P.n, (TINT_DEF_00004_subSup f P k * P.width k -
              TINT_DEF_00004_subInf f P k * P.width k)
          = ∑ k : Fin P.n, (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k := by
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin P.n, ((TINT_DEF_00004_subSup (fseq N) P k -
              TINT_DEF_00004_subInf (fseq N) P k) + 2 * η) * P.width k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hosc_le k) (le_of_lt (P.width_pos k))
        _ = (∑ k : Fin P.n, (TINT_DEF_00004_subSup (fseq N) P k * P.width k -
              TINT_DEF_00004_subInf (fseq N) P k * P.width k)) +
            2 * η * ∑ k : Fin P.n, P.width k := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin P.n, (TINT_DEF_00004_subSup (fseq N) P k * P.width k -
              TINT_DEF_00004_subInf (fseq N) P k * P.width k)) + 2 * η * (b - a) := by
            rw [TINT_LEM_00003_sum_widths P]
    have h2η : 2 * η * (b - a) = 2 * ε / 3 := by
      dsimp only [η]
      have hba_ne : b - a ≠ 0 := ne_of_gt hba
      field_simp
    linarith
  -- Convergencia de las integrales
  refine ⟨hf_int, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hunif (ε / (2 * (b - a))) (by positivity)
  refine ⟨N₁, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hneg := TINT_PRO_00010_smul hf_int (-1)
  have hdiff_int := TINT_PRO_00010_add (hfseq n) hneg.1
  have heq_sub : (fun x => fseq n x - f x) = (fun x => fseq n x + (-1) * f x) := by
    funext x; ring
  have hdiff_mem : (fun x => fseq n x - f x) ∈ TINT_NOT_00002_RiemannSet hab := by
    rw [heq_sub]; exact hdiff_int.1
  have hdiff_val : TINT_NOT_00002_integral hab (fun x => fseq n x - f x) =
      TINT_NOT_00002_integral hab (fseq n) - TINT_NOT_00002_integral hab f := by
    rw [heq_sub, hdiff_int.2, hneg.2]; ring
  have habs := TINT_PRO_00010_abs hdiff_mem
  have hbd_abs : ∀ x ∈ Set.Icc a b, (0 : ℝ) ≤ |fseq n x - f x| ∧
      |fseq n x - f x| ≤ ε / (2 * (b - a)) := fun x hx =>
    ⟨abs_nonneg _, le_of_lt (hN₁ n hn x hx)⟩
  have hbounds := TINT_PRO_00010_bounds habs.1 hbd_abs
  have hba_ne : b - a ≠ 0 := ne_of_gt hba
  have hcalc : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
  rw [← hdiff_val]
  linarith [habs.2, hbounds.2, hcalc]

/-! ### `TINT-CEX-00010` (§4.2.2): Límite puntual monótono y acotado fuera de `ℛ([0, 1])` -/

/-- Enumeración explícita `q_k ∈ [0, 1] ∩ ℚ` usando la codificación canónica de `ℚ`. -/
def TINT_CEX_00010_ratPt (k : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) k with
  | some q => if (0 : ℚ) ≤ q ∧ q ≤ 1 then (q : ℝ) else 0
  | none => 0

open Classical in
/-- Sucesión creciente de indicatrices finitas `f_n := 1_{q_0, ..., q_n}`. -/
noncomputable def TINT_CEX_00010_dirichletApprox (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ (Finset.range (n + 1)).image TINT_CEX_00010_ratPt then 1 else 0

/-- `TINT-CEX-00010`: La sucesión `(f_n)` está en `ℛ([0, 1])` con `∫_0^1 f_n = 0`, es creciente
y acotada en `[0, 1]`, y converge puntualmente en `[0, 1]` a la función de Dirichlet `D ∉ ℛ([0, 1])`. -/
theorem TINT_CEX_00010_monotone_pointwise_escape :
    (∀ n : ℕ,
      TINT_CEX_00010_dirichletApprox n ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00010_dirichletApprox n) = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ TINT_CEX_00010_dirichletApprox n x ∧
        TINT_CEX_00010_dirichletApprox n x ≤ TINT_CEX_00010_dirichletApprox (n + 1) x ∧
        TINT_CEX_00010_dirichletApprox (n + 1) x ≤ 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n => TINT_CEX_00010_dirichletApprox n x)
        Filter.atTop (nhds (TINT_EXA_00001_dirichlet x))) ∧
    TINT_EXA_00001_dirichlet ∉ TINT_NOT_00002_RiemannSet zero_lt_one := by
  classical
  have hzero_int : (fun _ : ℝ => (0 : ℝ)) ∈ TINT_NOT_00002_RiemannSet zero_lt_one :=
    (TINT_THM_00008_continuous_integrable zero_lt_one continuousOn_const).1
  have hzero_val : TINT_NOT_00002_integral zero_lt_one (fun _ : ℝ => (0 : ℝ)) = 0 := by
    have hb := TINT_PRO_00010_bounds hzero_int (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    linarith
  refine ⟨?_, ?_, TINT_CEX_00004_dirichlet_not_integrable.2.2.2⟩
  · intro n
    let E : Finset ℝ := (Finset.range (n + 1)).image TINT_CEX_00010_ratPt
    have hmod := TINT_PRO_00010_finite_mod hzero_int E (h := TINT_CEX_00010_dirichletApprox n)
      (fun x _ hxE => by simp [TINT_CEX_00010_dirichletApprox, E, hxE])
    refine ⟨hmod.1, by rw [hmod.2, hzero_val], fun x _ => ?_⟩
    unfold TINT_CEX_00010_dirichletApprox
    have hsub : (Finset.range (n + 1)).image TINT_CEX_00010_ratPt ⊆
        (Finset.range (n + 2)).image TINT_CEX_00010_ratPt :=
      Finset.image_subset_image (Finset.range_mono (Nat.le_succ _))
    split_ifs with h1 h2 h2
    · exact ⟨by norm_num, le_rfl, le_rfl⟩
    · exact absurd (hsub h1) h2
    · exact ⟨le_rfl, by norm_num, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, by norm_num⟩
  · intro x hx
    by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := hrat
      have hD : TINT_EXA_00001_dirichlet (q : ℝ) = 1 := by
        unfold TINT_EXA_00001_dirichlet; rw [if_pos ⟨q, rfl⟩]
      rw [hD]
      let k₀ : ℕ := Encodable.encode q
      have hqk₀ : TINT_CEX_00010_ratPt k₀ = (q : ℝ) := by
        unfold TINT_CEX_00010_ratPt
        rw [Encodable.encodek]
        dsimp only
        have hq_cc : (0 : ℚ) ≤ q ∧ q ≤ 1 := ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
        rw [if_pos hq_cc]
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨k₀, fun n hn => ?_⟩
      have hmem : (q : ℝ) ∈ (Finset.range (n + 1)).image TINT_CEX_00010_ratPt :=
        Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr (by omega), hqk₀⟩
      have hval : TINT_CEX_00010_dirichletApprox n (q : ℝ) = 1 := by
        unfold TINT_CEX_00010_dirichletApprox; rw [if_pos hmem]
      rw [hval, dist_self]; exact hε
    · have hD : TINT_EXA_00001_dirichlet x = 0 := by
        unfold TINT_EXA_00001_dirichlet; rw [if_neg hrat]
      rw [hD]
      have hnot_mem : ∀ n : ℕ, x ∉ (Finset.range (n + 1)).image TINT_CEX_00010_ratPt := by
        intro n hm
        obtain ⟨k, _, hkx⟩ := Finset.mem_image.mp hm
        apply hrat
        unfold TINT_CEX_00010_ratPt at hkx
        cases hdec : Encodable.decode (α := ℚ) k with
        | none =>
          rw [hdec] at hkx
          exact ⟨0, by simpa using hkx⟩
        | some q =>
          rw [hdec] at hkx
          dsimp only at hkx
          split_ifs at hkx
          · exact ⟨q, hkx⟩
          · exact ⟨0, by simpa using hkx⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨0, fun n _ => ?_⟩
      have hval : TINT_CEX_00010_dirichletApprox n x = 0 := by
        unfold TINT_CEX_00010_dirichletApprox; rw [if_neg (hnot_mem n)]
      rw [hval, dist_self]; exact hε

/-! ### `TINT-CEX-00011` (§4.2.3): Límite puntual integrable sin conmutación de límite e integral -/

/-- Pico triangular continuo `g_n` de base `2/n`, altura `n` y área `1` (`n ≥ 2`). -/
noncomputable def TINT_CEX_00011_trianglePeak (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / (n : ℝ) then (n : ℝ) ^ 2 * x
  else if x ≤ 2 / (n : ℝ) then (n : ℝ) * (2 - (n : ℝ) * x)
  else 0

/-- `TINT-CEX-00011`: Cada `g_n` (`n ≥ 2`) es continua y no negativa en `[0, 1]` con `∫_0^1 g_n = 1`,
`(g_n)` converge puntualmente a `0 ∈ ℛ([0, 1])` en `[0, 1]`, pero `lim ∫_0^1 g_n = 1 ≠ 0 = ∫_0^1 0`. -/
theorem TINT_CEX_00011_pointwise_no_commute :
    (∀ n : ℕ, 2 ≤ n →
      ContinuousOn (TINT_CEX_00011_trianglePeak n) (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_CEX_00011_trianglePeak n x) ∧
      TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00011_trianglePeak n) = 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n => TINT_CEX_00011_trianglePeak n x) Filter.atTop (nhds 0)) ∧
    ((fun _ : ℝ => (0 : ℝ)) ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      TINT_NOT_00002_integral zero_lt_one (fun _ : ℝ => (0 : ℝ)) = 0) ∧
    Filter.Tendsto (fun n => TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00011_trianglePeak (n + 2)))
      Filter.atTop (nhds 1) ∧
    (1 : ℝ) ≠ 0 := by
  have hmain : ∀ n : ℕ, 2 ≤ n →
      ContinuousOn (TINT_CEX_00011_trianglePeak n) (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_CEX_00011_trianglePeak n x) ∧
      TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet zero_lt_one ∧
      TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00011_trianglePeak n) = 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h01 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have h12 : 1 / (n : ℝ) < 2 / (n : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hn_pos]; norm_num
    have h21 : 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact hn_ge2
    -- Escritura continua cerrada: `g_n x = max 0 (min (n^2 * x) (n * (2 - n * x)))` en `[0, 1]`
    have heq_closed : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        TINT_CEX_00011_trianglePeak n x =
        max 0 (min ((n : ℝ) ^ 2 * x) ((n : ℝ) * (2 - (n : ℝ) * x))) := by
      intro x hx
      unfold TINT_CEX_00011_trianglePeak
      by_cases h1 : x ≤ 1 / (n : ℝ)
      · rw [if_pos h1]
        have hnx : (n : ℝ) * x ≤ 1 := (le_div_iff₀ hn_pos).mp h1 |> fun h => by linarith
        have hmin : (n : ℝ) ^ 2 * x ≤ (n : ℝ) * (2 - (n : ℝ) * x) := by nlinarith
        have hnn : 0 ≤ (n : ℝ) ^ 2 * x := mul_nonneg (sq_nonneg _) hx.1
        rw [min_eq_left hmin, max_eq_right hnn]
      · rw [if_neg h1]
        push Not at h1
        have hnx_gt : 1 < (n : ℝ) * x := (div_lt_iff₀ hn_pos).mp h1 |> fun h => by linarith
        have hmin : (n : ℝ) * (2 - (n : ℝ) * x) ≤ (n : ℝ) ^ 2 * x := by nlinarith
        rw [min_eq_right hmin]
        by_cases h2 : x ≤ 2 / (n : ℝ)
        · rw [if_pos h2]
          have hnx2 : (n : ℝ) * x ≤ 2 := (le_div_iff₀ hn_pos).mp h2 |> fun h => by linarith
          have hnn : 0 ≤ (n : ℝ) * (2 - (n : ℝ) * x) := mul_nonneg (le_of_lt hn_pos) (by linarith)
          rw [max_eq_right hnn]
        · rw [if_neg h2]
          push Not at h2
          have hnx2 : 2 < (n : ℝ) * x := (div_lt_iff₀ hn_pos).mp h2 |> fun h => by linarith
          have hnp : (n : ℝ) * (2 - (n : ℝ) * x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hn_pos) (by linarith)
          rw [max_eq_left hnp]
    have hcont_closed : Continuous (fun x : ℝ => max 0 (min ((n : ℝ) ^ 2 * x) ((n : ℝ) * (2 - (n : ℝ) * x)))) :=
      continuous_const.max ((continuous_const.mul continuous_id).min
        (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))))
    have hcont : ContinuousOn (TINT_CEX_00011_trianglePeak n) (Set.Icc 0 1) :=
      hcont_closed.continuousOn.congr heq_closed
    have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_CEX_00011_trianglePeak n x := by
      intro x hx; rw [heq_closed x hx]; exact le_max_left _ _
    have hint : TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet zero_lt_one :=
      (TINT_THM_00008_continuous_integrable zero_lt_one hcont).1
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ TINT_CEX_00011_trianglePeak n x ∧
        TINT_CEX_00011_trianglePeak n x ≤ (n : ℝ) := by
      intro x hx
      refine ⟨hnonneg x hx, ?_⟩
      rw [heq_closed x hx]
      refine max_le (le_of_lt hn_pos) ?_
      by_cases h1 : x ≤ 1 / (n : ℝ)
      · have hnx : (n : ℝ) * x ≤ 1 := by
          have := (le_div_iff₀ hn_pos).mp h1; linarith
        exact le_trans (min_le_left _ _) (by nlinarith)
      · push Not at h1
        have hnx : 1 < (n : ℝ) * x := by
          have := (div_lt_iff₀ hn_pos).mp h1; linarith
        exact le_trans (min_le_right _ _) (by nlinarith)
    -- Integral sobre `[0, 1/n]` = 1/2 vía TFC II
    have hint1 : TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet h01 :=
      (TINT_THM_00008_continuous_integrable h01
        (hcont.mono (Set.Icc_subset_Icc_right (le_trans (le_of_lt h12) h21)))).1
    have hI1 : TINT_NOT_00002_integral h01 (TINT_CEX_00011_trianglePeak n) = 1 / 2 := by
      let G₁ : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (n : ℝ) ^ 2 * x ^ 2
      have hG₁c : ContinuousOn G₁ (Set.Icc 0 (1 / (n : ℝ))) :=
        ((continuous_const.mul (continuous_pow 2)).continuousOn)
      have hG₁d : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ)),
          HasDerivAt G₁ (TINT_CEX_00011_trianglePeak n x) x := by
        intro x hx
        have hval : TINT_CEX_00011_trianglePeak n x = (n : ℝ) ^ 2 * x := by
          unfold TINT_CEX_00011_trianglePeak; rw [if_pos (le_of_lt hx.2)]
        rw [hval]
        have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (t * t))
            ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * (1 * x + x * 1)) x :=
          ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul _
        have hG₁_eq : G₁ = fun t : ℝ => (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (t * t) := by
          funext t; dsimp [G₁]; ring
        rw [hG₁_eq]
        convert hd using 1; ring
      rw [TINT_THM_00010_ftc2 hint1 hG₁c hG₁d]
      dsimp only [TINT_NOT_00001_evalBar, G₁]
      field_simp; ring
    -- Integral sobre `[1/n, 2/n]` = 1/2 vía TFC II
    have hint2 : TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet h12 :=
      (TINT_THM_00008_continuous_integrable h12
        (hcont.mono (Set.Icc_subset_Icc (le_of_lt h01) h21))).1
    have hI2 : TINT_NOT_00002_integral h12 (TINT_CEX_00011_trianglePeak n) = 1 / 2 := by
      let G₂ : ℝ → ℝ := fun x => 2 * (n : ℝ) * x - (1 / 2 : ℝ) * (n : ℝ) ^ 2 * x ^ 2
      have hG₂c : ContinuousOn G₂ (Set.Icc (1 / (n : ℝ)) (2 / (n : ℝ))) :=
        ((continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 2))).continuousOn
      have hG₂d : ∀ x ∈ Set.Ioo (1 / (n : ℝ)) (2 / (n : ℝ)),
          HasDerivAt G₂ (TINT_CEX_00011_trianglePeak n x) x := by
        intro x hx
        have hval : TINT_CEX_00011_trianglePeak n x = (n : ℝ) * (2 - (n : ℝ) * x) := by
          unfold TINT_CEX_00011_trianglePeak
          rw [if_neg (not_le.mpr hx.1), if_pos (le_of_lt hx.2)]
        rw [hval]
        have hd1 : HasDerivAt (fun t : ℝ => 2 * (n : ℝ) * t) (2 * (n : ℝ) * 1) x :=
          (hasDerivAt_id x).const_mul _
        have hd2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (t * t))
            ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * (1 * x + x * 1)) x :=
          ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul _
        have hG₂_eq : G₂ = fun t : ℝ => 2 * (n : ℝ) * t - (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (t * t) := by
          funext t; dsimp [G₂]; ring
        have hval_eq : (n : ℝ) * (2 - (n : ℝ) * x) =
            2 * (n : ℝ) * 1 - (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (1 * x + x * 1) := by ring
        rw [hG₂_eq, hval_eq]
        exact hd1.sub hd2
      rw [TINT_THM_00010_ftc2 hint2 hG₂c hG₂d]
      dsimp only [TINT_NOT_00001_evalBar, G₂]
      field_simp; ring
    -- Ensamblaje sobre `[0, 1]` distinguiendo `n = 2` (`2/n = 1`) y `n ≥ 3` (`2/n < 1`)
    have hI02 : TINT_NOT_00002_integral (lt_trans h01 h12) (TINT_CEX_00011_trianglePeak n) = 1 := by
      have hbd02 : ∀ x ∈ Set.Icc (0 : ℝ) (2 / (n : ℝ)),
          (0 : ℝ) ≤ TINT_CEX_00011_trianglePeak n x ∧ TINT_CEX_00011_trianglePeak n x ≤ (n : ℝ) :=
        fun x hx => hbd x ⟨hx.1, le_trans hx.2 h21⟩
      have hadd := TINT_PRO_00011_interval_additivity h01 h12 hbd02
      have hint02 : TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet (lt_trans h01 h12) :=
        hadd.1.mpr ⟨hint1, hint2⟩
      rw [hadd.2 hint02, hI1, hI2]; norm_num
    have hItotal : TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00011_trianglePeak n) = 1 := by
      rcases eq_or_lt_of_le h21 with h2eq | h2lt
      · have hcast : ∀ (u : ℝ) (hu : (0 : ℝ) < u) (heq : u = 1),
            TINT_NOT_00002_integral hu (TINT_CEX_00011_trianglePeak n) =
            TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00011_trianglePeak n) := by
          intro u hu heq; subst heq; rfl
        rw [← hcast (2 / (n : ℝ)) (lt_trans h01 h12) h2eq, hI02]
      · have hint3 : TINT_CEX_00011_trianglePeak n ∈ TINT_NOT_00002_RiemannSet h2lt :=
          (TINT_THM_00008_continuous_integrable h2lt
            (hcont.mono (Set.Icc_subset_Icc_left (le_of_lt (lt_trans h01 h12))))).1
        have hI3 : TINT_NOT_00002_integral h2lt (TINT_CEX_00011_trianglePeak n) = 0 := by
          have hbd3 : ∀ x ∈ Set.Icc (2 / (n : ℝ)) 1,
              (0 : ℝ) ≤ TINT_CEX_00011_trianglePeak n x ∧ TINT_CEX_00011_trianglePeak n x ≤ 0 := by
            intro x hx
            rcases eq_or_lt_of_le hx.1 with rfl | hgt
            · unfold TINT_CEX_00011_trianglePeak
              rw [if_neg (not_le.mpr h12), if_pos le_rfl]
              have : (n : ℝ) * (2 - (n : ℝ) * (2 / (n : ℝ))) = 0 := by field_simp; ring
              rw [this]; exact ⟨le_rfl, le_rfl⟩
            · unfold TINT_CEX_00011_trianglePeak
              rw [if_neg (not_le.mpr (lt_trans h12 hgt)), if_neg (not_le.mpr hgt)]
              exact ⟨le_rfl, le_rfl⟩
          have hb3 := TINT_PRO_00010_bounds hint3 hbd3
          linarith
        have hadd := TINT_PRO_00011_interval_additivity (lt_trans h01 h12) h2lt hbd
        rw [hadd.2 hint, hI02, hI3, add_zero]
    exact ⟨hcont, hnonneg, hint, hItotal⟩
  have hzero_int : (fun _ : ℝ => (0 : ℝ)) ∈ TINT_NOT_00002_RiemannSet zero_lt_one :=
    (TINT_THM_00008_continuous_integrable zero_lt_one continuousOn_const).1
  have hzero_val : TINT_NOT_00002_integral zero_lt_one (fun _ : ℝ => (0 : ℝ)) = 0 := by
    have hb := TINT_PRO_00010_bounds hzero_int (m := 0) (M := 0) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    linarith
  refine ⟨hmain, ?_, ⟨hzero_int, hzero_val⟩, ?_, one_ne_zero⟩
  · intro x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · refine ⟨2, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h0le : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hv : TINT_CEX_00011_trianglePeak n 0 = 0 := by
        unfold TINT_CEX_00011_trianglePeak; rw [if_pos h0le, mul_zero]
      rw [hv, dist_self]; exact hε
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 / x)
      refine ⟨max N 2, fun n hn => ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h2x : 2 / x < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
      have h2n_lt : 2 / (n : ℝ) < x := (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ hx_pos).mp h2x; linarith)
      have h1n_lt : 1 / (n : ℝ) < x := lt_trans
        ((div_lt_div_iff_of_pos_right hn_pos).mpr (by norm_num)) h2n_lt
      have hv : TINT_CEX_00011_trianglePeak n x = 0 := by
        unfold TINT_CEX_00011_trianglePeak
        rw [if_neg (not_le.mpr h1n_lt), if_neg (not_le.mpr h2n_lt)]
      rw [hv, dist_self]; exact hε
  · have hconst : (fun n : ℕ => TINT_NOT_00002_integral zero_lt_one (TINT_CEX_00011_trianglePeak (n + 2))) =
        fun _ => (1 : ℝ) := by
      funext n; exact (hmain (n + 2) (by omega)).2.2.2
    rw [hconst]
    exact tendsto_const_nhds

end TratadoIntegracion.Chapter4.UniformLimits
