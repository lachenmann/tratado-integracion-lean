import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties

/-!
# Capítulo 2 (§2.5) — La frontera de Riemann: Dirichlet, no acotadas, Thomae y composición

Certificación formal de nivel `lean-structural` sobre `ℝ` para los cinco
resultados de la Sección 2.5 del *Tratado de integración* (`TINT-C02 v1.0.0`):

- `TINT-CEX-00004` (`Contraejemplo 2.5.1`): la función de Dirichlet `D` sobre
  `[0, 1]` satisface `s(D, P) = 0`, `S(D, P) = 1`, `∫_inf D = 0 < 1 = ∫_sup D`,
  y por tanto `D ∉ ℛ([0, 1])`;
- `TINT-CEX-00005` (`Contraejemplo 2.5.2`): `f(x) = 1/√x` en `(0, 1]`, `f(0) = 0`
  no está acotada en `[0, 1]` y no admite integral de Darboux ni límite de sumas
  etiquetadas de Riemann;
- `TINT-EXA-00002` (`Ejemplo 2.5.3`): la función de Thomae `T : [0, 1] → ℝ`
  (`T(0) = 1`, `T(p/q) = 1/q` en racionales irreducibles de `(0, 1]`, `0` en
  irracionales);
- `TINT-PRO-00012` (`Proposición 2.5.4`): acotación `0 ≤ T ≤ 1`, discontinuidad
  en todo racional de `[0, 1]`, continuidad en todo irracional de `[0, 1]`,
  e integrabilidad `T ∈ ℛ([0, 1])` con `∫_0^1 T = 0`;
- `TINT-CEX-00006` (`Contraejemplo 2.5.5`): `g ∘ T = D` en `[0, 1]` con
  `T ∈ ℛ([0, 1])` y `g ∈ ℛ([0, 1])`, probando que `ℛ([0, 1])` no es cerrado
  bajo composición.
-/

namespace TratadoIntegracion.Chapter2.Pathologies

open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.RiemannEquiv
open TratadoIntegracion.Chapter2.AlgebraProperties

private lemma h01 : (0 : ℝ) < 1 := zero_lt_one

/-! ## `TINT-CEX-00004` — Contraejemplo 2.5.1: La función de Dirichlet no es Riemann-integrable -/

/-- `TINT-CEX-00004` (Contraejemplo 2.5.1 — La función de Dirichlet no es Riemann-integrable):
para toda partición `P ∈ 𝒫[0, 1]`, `s(D, P) = 0` y `S(D, P) = 1`; luego
`∫_inf D = 0 < 1 = ∫_sup D` y `D ∉ ℛ([0, 1])`. -/
theorem TINT_CEX_00004_dirichlet_not_integrable :
    (∀ P : TINT_DEF_00003_Partition 0 1 h01,
      TINT_DEF_00004_lowerSum TINT_EXA_00001_dirichlet P = 0 ∧
      TINT_DEF_00004_upperSum TINT_EXA_00001_dirichlet P = 1) ∧
    TINT_DEF_00005_lowerIntegral h01 TINT_EXA_00001_dirichlet = 0 ∧
    TINT_DEF_00005_upperIntegral h01 TINT_EXA_00001_dirichlet = 1 ∧
    TINT_EXA_00001_dirichlet ∉ TINT_NOT_00002_RiemannSet h01 := by
  have hD_bounds : ∀ x : ℝ, 0 ≤ TINT_EXA_00001_dirichlet x ∧ TINT_EXA_00001_dirichlet x ≤ 1 := by
    intro x
    unfold TINT_EXA_00001_dirichlet
    split_ifs <;> norm_num
  have hD_rat : ∀ q : ℚ, TINT_EXA_00001_dirichlet (q : ℝ) = 1 := by
    intro q
    unfold TINT_EXA_00001_dirichlet
    rw [if_pos (⟨q, rfl⟩ : ∃ r : ℚ, (r : ℝ) = (q : ℝ))]
  have hD_irr : ∀ w : ℝ, Irrational w → TINT_EXA_00001_dirichlet w = 0 := by
    intro w hw
    unfold TINT_EXA_00001_dirichlet
    rw [if_neg]
    rintro ⟨r, hr⟩
    exact hw ⟨r, hr⟩
  have hsums : ∀ P : TINT_DEF_00003_Partition 0 1 h01,
      TINT_DEF_00004_lowerSum TINT_EXA_00001_dirichlet P = 0 ∧
      TINT_DEF_00004_upperSum TINT_EXA_00001_dirichlet P = 1 := by
    intro P
    have hinf : ∀ k : Fin P.n, TINT_DEF_00004_subInf TINT_EXA_00001_dirichlet P k = 0 := by
      intro k
      obtain ⟨w, hw_irr, hLw, hwR⟩ := exists_irrational_btwn (P.leftPt_lt_rightPt k)
      apply le_antisymm
      · have hle : TINT_DEF_00004_subInf TINT_EXA_00001_dirichlet P k ≤ TINT_EXA_00001_dirichlet w := by
          refine csInf_le ⟨0, ?_⟩ ⟨w, ⟨le_of_lt hLw, le_of_lt hwR⟩, rfl⟩
          rintro _ ⟨x, _, rfl⟩; exact (hD_bounds x).1
        rw [hD_irr w hw_irr] at hle
        exact hle
      · refine le_csInf ⟨TINT_EXA_00001_dirichlet w, w, ⟨le_of_lt hLw, le_of_lt hwR⟩, rfl⟩ ?_
        rintro _ ⟨x, _, rfl⟩; exact (hD_bounds x).1
    have hsup : ∀ k : Fin P.n, TINT_DEF_00004_subSup TINT_EXA_00001_dirichlet P k = 1 := by
      intro k
      obtain ⟨q, hLq, hqR⟩ := exists_rat_btwn (P.leftPt_lt_rightPt k)
      apply le_antisymm
      · refine csSup_le ⟨TINT_EXA_00001_dirichlet (q : ℝ), (q : ℝ), ⟨le_of_lt hLq, le_of_lt hqR⟩, rfl⟩ ?_
        rintro _ ⟨x, _, rfl⟩; exact (hD_bounds x).2
      · have hge : TINT_EXA_00001_dirichlet (q : ℝ) ≤ TINT_DEF_00004_subSup TINT_EXA_00001_dirichlet P k := by
          refine le_csSup ⟨1, ?_⟩ ⟨(q : ℝ), ⟨le_of_lt hLq, le_of_lt hqR⟩, rfl⟩
          rintro _ ⟨x, _, rfl⟩; exact (hD_bounds x).2
        rw [hD_rat q] at hge
        exact hge
    constructor
    · unfold TINT_DEF_00004_lowerSum
      simp [hinf]
    · unfold TINT_DEF_00004_upperSum
      simp only [hsup, one_mul]
      rw [TINT_LEM_00003_sum_widths P]
      norm_num
  have hlo : TINT_DEF_00005_lowerIntegral h01 TINT_EXA_00001_dirichlet = 0 := by
    unfold TINT_DEF_00005_lowerIntegral
    have hrange : Set.range (fun P : TINT_DEF_00003_Partition 0 1 h01 =>
        TINT_DEF_00004_lowerSum TINT_EXA_00001_dirichlet P) = {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact (hsums P).1
      · rintro rfl; exact ⟨TINT_LEM_00003_equidistant h01 1 le_rfl, (hsums _).1⟩
    rw [hrange, csSup_singleton]
  have hhi : TINT_DEF_00005_upperIntegral h01 TINT_EXA_00001_dirichlet = 1 := by
    unfold TINT_DEF_00005_upperIntegral
    have hrange : Set.range (fun P : TINT_DEF_00003_Partition 0 1 h01 =>
        TINT_DEF_00004_upperSum TINT_EXA_00001_dirichlet P) = {1} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact (hsums P).2
      · rintro rfl; exact ⟨TINT_LEM_00003_equidistant h01 1 le_rfl, (hsums _).2⟩
    rw [hrange, csInf_singleton]
  have hnot : TINT_EXA_00001_dirichlet ∉ TINT_NOT_00002_RiemannSet h01 := by
    intro hf
    have heq := hf.2
    rw [hlo, hhi] at heq
    norm_num at heq
  exact ⟨hsums, hlo, hhi, hnot⟩

/-! ## `TINT-CEX-00005` — Contraejemplo 2.5.2: Una función no acotada queda fuera de `ℛ([0, 1])` -/

/-- Función no acotada `f(x) = 1/√x` en `(0, 1]` y `f(0) = 0`. -/
noncomputable def TINT_CEX_00005_invSqrt (x : ℝ) : ℝ :=
  if 0 < x then 1 / Real.sqrt x else 0

/-- `TINT-CEX-00005` (Contraejemplo 2.5.2 — Una función no acotada no admite integral de
Riemann–Darboux ni límite de sumas etiquetadas). -/
theorem TINT_CEX_00005_unbounded_not_integrable :
    (∀ M : ℝ, ∃ x ∈ Set.Icc (0 : ℝ) 1, M < TINT_CEX_00005_invSqrt x) ∧
    TINT_CEX_00005_invSqrt ∉ TINT_NOT_00002_RiemannSet h01 ∧
    ¬ ∃ I : ℝ, ∀ ε > 0, ∃ δ > 0,
        ∀ (P : TINT_DEF_00003_Partition 0 1 h01) (ξ : TINT_DEF_00003_Tag P),
          P.mesh < δ → |TINT_DEF_00003_riemannSum TINT_CEX_00005_invSqrt P ξ - I| < ε := by
  have hunb : ∀ M : ℝ, ∃ x ∈ Set.Icc (0 : ℝ) 1, M < TINT_CEX_00005_invSqrt x := by
    intro M
    let A : ℝ := max M 0 + 1
    have hA1 : 1 ≤ A := by dsimp only [A]; linarith [le_max_right M 0]
    have hA_pos : 0 < A := by linarith
    let x : ℝ := 1 / A ^ 2
    have hx_pos : 0 < x := by positivity
    have hx_le1 : x ≤ 1 := by
      dsimp only [x]
      rw [div_le_one (by positivity)]
      nlinarith
    have hsqrt : Real.sqrt x = 1 / A := by
      have hsq : (1 / A) ^ 2 = x := by dsimp only [x]; field_simp [ne_of_gt hA_pos]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    refine ⟨x, ⟨le_of_lt hx_pos, hx_le1⟩, ?_⟩
    unfold TINT_CEX_00005_invSqrt
    rw [if_pos hx_pos, hsqrt, one_div_one_div]
    dsimp only [A]
    linarith [le_max_left M 0]
  have hnot_R : TINT_CEX_00005_invSqrt ∉ TINT_NOT_00002_RiemannSet h01 := by
    intro hf
    obtain ⟨_, M, hbd⟩ := hf.1
    obtain ⟨x, hx, hgt⟩ := hunb M
    linarith [(hbd x hx).2]
  have hnot_lim : ¬ ∃ I : ℝ, ∀ ε > 0, ∃ δ > 0,
      ∀ (P : TINT_DEF_00003_Partition 0 1 h01) (ξ : TINT_DEF_00003_Tag P),
        P.mesh < δ → |TINT_DEF_00003_riemannSum TINT_CEX_00005_invSqrt P ξ - I| < ε := by
    rintro ⟨I, hI⟩
    have hf := ((TINT_THM_00007_darboux_iff_riemann h01 TINT_CEX_00005_invSqrt I).mpr hI).1
    exact hnot_R hf
  exact ⟨hunb, hnot_R, hnot_lim⟩

/-! ## `TINT-EXA-00002` y `TINT-PRO-00012` — La función de Thomae -/

open Classical in
/-- `TINT-EXA-00002` (Ejemplo 2.5.3 — La función de Thomae `T : [0, 1] → ℝ`):
`T(0) = 1`, `T(p/q) = 1/q` para racionales irreducibles en `(0, 1]`, `T(w) = 0` en irracionales. -/
noncomputable def TINT_EXA_00002_thomae (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then (1 : ℝ) / (h.choose.den : ℝ) else 0

lemma TINT_EXA_00002_thomae_rat (q : ℚ) :
    TINT_EXA_00002_thomae (q : ℝ) = (1 : ℝ) / (q.den : ℝ) := by
  unfold TINT_EXA_00002_thomae
  have hex : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  rw [dif_pos hex]
  have hchoose : hex.choose = q := Rat.cast_injective hex.choose_spec
  rw [hchoose]

lemma TINT_EXA_00002_thomae_zero : TINT_EXA_00002_thomae 0 = 1 := by
  have h := TINT_EXA_00002_thomae_rat 0
  norm_num at h
  exact h

lemma TINT_EXA_00002_thomae_irr {w : ℝ} (hw : Irrational w) :
    TINT_EXA_00002_thomae w = 0 := by
  unfold TINT_EXA_00002_thomae
  rw [dif_neg]
  rintro ⟨r, hr⟩
  exact hw ⟨r, hr⟩

/-- Minimalidad del denominador `q.den` respecto de representaciones `p/m` con `m ≥ 1`. -/
lemma TINT_EXA_00002_den_minimal {q : ℚ} (hq : 0 < q) {p m : ℕ} (hm : 1 ≤ m)
    (heq : (p : ℝ) / (m : ℝ) = (q : ℝ)) : q.den ≤ m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hq_eq : (((p : ℚ) / (m : ℚ) : ℚ) : ℝ) = (q : ℝ) := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]; exact heq
  have hrat : (p : ℚ) / (m : ℚ) = q := Rat.cast_injective hq_eq
  have hmul_q : (p : ℚ) = q * (m : ℚ) := (div_eq_iff (ne_of_gt hm_pos)).mp hrat
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_pos : 0 < q.den := q.pos
  have hEq_z : (p : ℤ) * (q.den : ℤ) = q.num * (m : ℤ) := by
    have h1 : (p : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (m : ℚ) := by
      rw [hmul_q, mul_right_comm, Rat.mul_den_eq_num]
    exact_mod_cast h1
  have hEq_n : p * q.den = q.num.natAbs * m := by
    have h1 : ((p * q.den : ℕ) : ℤ) = ((q.num.natAbs * m : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg (le_of_lt hnum_pos)]
      exact hEq_z
    exact_mod_cast h1
  have hdvd : q.den ∣ q.num.natAbs * m := ⟨p, by linarith⟩
  have hdvd_m : q.den ∣ m := (q.reduced.symm).dvd_of_dvd_mul_left hdvd
  exact Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) hdvd_m

/-- Lema de finitud de Thomae: para todo `η > 0`, `{x ∈ [0, 1] | η ≤ T(x)}` es finito. -/
private lemma thomae_level_finite {η : ℝ} (hη : 0 < η) :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ η ≤ TINT_EXA_00002_thomae x}.Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  let F : Finset ℝ :=
    (Finset.Icc 1 N).biUnion (fun m : ℕ => (Finset.Icc 0 m).image (fun p : ℕ => (p : ℝ) / (m : ℝ)))
  refine F.finite_toSet.subset ?_
  intro x ⟨hx_Icc, hx_ge⟩
  have hpos : 0 < TINT_EXA_00002_thomae x := lt_of_lt_of_le hη hx_ge
  have hex : ∃ q : ℚ, (q : ℝ) = x := by
    by_contra hnot
    unfold TINT_EXA_00002_thomae at hpos
    rw [dif_neg hnot] at hpos
    linarith
  obtain ⟨q, rfl⟩ := hex
  rw [TINT_EXA_00002_thomae_rat] at hx_ge
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hden_le_N : q.den ≤ N := by
    have h1 : (q.den : ℝ) ≤ 1 / η := by
      rw [le_div_iff₀ hη]
      have := (le_div_iff₀ hden_pos).mp hx_ge
      linarith
    have h2 : (q.den : ℝ) < (N : ℝ) := lt_of_le_of_lt h1 hN
    exact le_of_lt (by exact_mod_cast h2)
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hx_Icc.1
  have hq1 : q ≤ 1 := by exact_mod_cast hx_Icc.2
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hnum_le_den : q.num.natAbs ≤ q.den := by
    have h1 : q.num ≤ (q.den : ℤ) := by
      have : (q.num : ℚ) ≤ (q.den : ℚ) := by
        have hmul := mul_le_mul_of_nonneg_right hq1 (show (0 : ℚ) ≤ q.den by positivity)
        rw [Rat.mul_den_eq_num, one_mul] at hmul
        exact hmul
      exact_mod_cast this
    omega
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨q.den, Finset.mem_Icc.mpr ⟨q.pos, hden_le_N⟩, Finset.mem_image.mpr ?_⟩
  refine ⟨q.num.natAbs, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hnum_le_den⟩, ?_⟩
  have hq_cast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq_cast]
  have hnat : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
    have : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nonneg
    rw [← Int.cast_natCast, this]
  rw [hnat]

/-- `TINT-PRO-00012` (Proposición 2.5.4 — Continuidad e integrabilidad de la función de Thomae):
(1) `0 ≤ T(x) ≤ 1` en `[0, 1]`; (2) `T` es discontinua en todo racional de `[0, 1]` y continua
en todo irracional de `[0, 1]`; (3) `T ∈ ℛ([0, 1])` y `∫_0^1 T = 0`. -/
theorem TINT_PRO_00012_thomae_properties :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_EXA_00002_thomae x ∧ TINT_EXA_00002_thomae x ≤ 1) ∧
    (∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 →
      ¬ ContinuousWithinAt TINT_EXA_00002_thomae (Set.Icc 0 1) (q : ℝ)) ∧
    (∀ x₀ ∈ Set.Icc (0 : ℝ) 1, Irrational x₀ →
      ContinuousWithinAt TINT_EXA_00002_thomae (Set.Icc 0 1) x₀) ∧
    (TINT_EXA_00002_thomae ∈ TINT_NOT_00002_RiemannSet h01 ∧
      TINT_NOT_00002_integral h01 TINT_EXA_00002_thomae = 0) := by
  classical
  -- Parte (1): acotación 0 ≤ T ≤ 1
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ TINT_EXA_00002_thomae x ∧ TINT_EXA_00002_thomae x ≤ 1 := by
    intro x _
    unfold TINT_EXA_00002_thomae
    split_ifs with h
    · have hd1 : (1 : ℝ) ≤ (h.choose.den : ℝ) := by exact_mod_cast h.choose.pos
      have hd_pos : (0 : ℝ) < (h.choose.den : ℝ) := by linarith
      exact ⟨by positivity, (div_le_one hd_pos).mpr hd1⟩
    · norm_num
  -- Parte (2a): discontinuidad en todo racional de [0, 1]
  have hdisc : ∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 →
      ¬ ContinuousWithinAt TINT_EXA_00002_thomae (Set.Icc 0 1) (q : ℝ) := by
    intro q hq hcont
    have hTq : TINT_EXA_00002_thomae (q : ℝ) = (1 : ℝ) / (q.den : ℝ) :=
      TINT_EXA_00002_thomae_rat q
    have hTq_pos : 0 < TINT_EXA_00002_thomae (q : ℝ) := by
      rw [hTq]
      have : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
      positivity
    obtain ⟨δ, hδ, hδ_prop⟩ :=
      Metric.continuousWithinAt_iff.mp hcont (TINT_EXA_00002_thomae (q : ℝ) / 2) (half_pos hTq_pos)
    let L : ℝ := max 0 ((q : ℝ) - δ / 2)
    let R : ℝ := min 1 ((q : ℝ) + δ / 2)
    have hLR : L < R := by
      dsimp only [L, R]
      refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
      · norm_num
      · linarith [hq.1]
      · linarith [hq.2]
      · linarith
    obtain ⟨w, hw_irr, hLw, hwR⟩ := exists_irrational_btwn hLR
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLw),
       le_of_lt (lt_of_lt_of_le hwR (min_le_left _ _))⟩
    have hw_dist : dist w (q : ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : (q : ℝ) - δ / 2 < w := lt_of_le_of_lt (le_max_right _ _) hLw
      have h2 : w < (q : ℝ) + δ / 2 := lt_of_lt_of_le hwR (min_le_right _ _)
      constructor <;> linarith
    have hclose := hδ_prop hw_Icc hw_dist
    rw [TINT_EXA_00002_thomae_irr hw_irr, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos hTq_pos] at hclose
    linarith
  -- Parte (2b): continuidad en todo irracional de [0, 1]
  have hcont_irr : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, Irrational x₀ →
      ContinuousWithinAt TINT_EXA_00002_thomae (Set.Icc 0 1) x₀ := by
    intro x₀ _ hx₀_irr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let E : Finset ℝ := (thomae_level_finite hε).toFinset
    by_cases hE_ne : E.Nonempty
    · let δ : ℝ := (E.image (fun y => |x₀ - y|)).min' (hE_ne.image _)
      have hδ_pos : 0 < δ := by
        have hmem := Finset.min'_mem (E.image (fun y => |x₀ - y|)) (hE_ne.image _)
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨y, hyE, hy_eq⟩
        dsimp only [δ]
        rw [← hy_eq]
        have hy_ne : x₀ ≠ y := by
          rintro rfl
          have hy_ge : ε ≤ TINT_EXA_00002_thomae x₀ :=
            ((Set.Finite.mem_toFinset _).mp hyE).2
          rw [TINT_EXA_00002_thomae_irr hx₀_irr] at hy_ge
          linarith
        exact abs_pos.mpr (sub_ne_zero.mpr hy_ne)
      refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
      rw [TINT_EXA_00002_thomae_irr hx₀_irr, Real.dist_eq, sub_zero,
          abs_of_nonneg (hbd x hx).1]
      by_contra hge
      push Not at hge
      have hxE : x ∈ E := (Set.Finite.mem_toFinset _).mpr ⟨hx, hge⟩
      have hle : δ ≤ |x₀ - x| :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxE, rfl⟩)
      rw [Real.dist_eq, abs_sub_comm] at hdist
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hE_ne
      refine ⟨1, zero_lt_one, fun x hx _ => ?_⟩
      rw [TINT_EXA_00002_thomae_irr hx₀_irr, Real.dist_eq, sub_zero,
          abs_of_nonneg (hbd x hx).1]
      by_contra hge
      push Not at hge
      have hxE : x ∈ E := (Set.Finite.mem_toFinset _).mpr ⟨hx, hge⟩
      rw [hE_ne] at hxE
      exact Finset.notMem_empty _ hxE
  -- Parte (3): integrabilidad e integral 0
  have hlower_zero : ∀ P : TINT_DEF_00003_Partition 0 1 h01,
      TINT_DEF_00004_lowerSum TINT_EXA_00002_thomae P = 0 := by
    intro P
    have hinf : ∀ k : Fin P.n, TINT_DEF_00004_subInf TINT_EXA_00002_thomae P k = 0 := by
      intro k
      obtain ⟨w, hw_irr, hLw, hwR⟩ := exists_irrational_btwn (P.leftPt_lt_rightPt k)
      apply le_antisymm
      · have hle : TINT_DEF_00004_subInf TINT_EXA_00002_thomae P k ≤ TINT_EXA_00002_thomae w := by
          refine csInf_le ⟨0, ?_⟩ ⟨w, ⟨le_of_lt hLw, le_of_lt hwR⟩, rfl⟩
          rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).1
        rw [TINT_EXA_00002_thomae_irr hw_irr] at hle
        exact hle
      · refine le_csInf ⟨TINT_EXA_00002_thomae w, w, ⟨le_of_lt hLw, le_of_lt hwR⟩, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).1
    unfold TINT_DEF_00004_lowerSum
    simp [hinf]
  have hT_int : TINT_EXA_00002_thomae ∈ TINT_NOT_00002_RiemannSet h01 := by
    rw [TINT_THM_00006_darboux_criterion h01 hbd]
    intro ε hε
    let E : Finset ℝ := (thomae_level_finite (half_pos hε)).toFinset
    let M : ℕ := E.card + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    obtain ⟨n, hn, _, hmesh⟩ :=
      TINT_LEM_00003_exists_equidistant_mesh_lt h01 (show 0 < ε / (4 * (M : ℝ)) by positivity)
    let P := TINT_LEM_00003_equidistant h01 n hn
    refine ⟨P, ?_⟩
    rw [hlower_zero P, sub_zero]
    let B : Finset (Fin P.n) :=
      Finset.univ.filter (fun k => ∃ y ∈ E, P.leftPt k ≤ y ∧ y ≤ P.rightPt k)
    -- Acotar |B| ≤ 2 * E.card
    have hB_card : B.card ≤ 2 * E.card := by
      have hsub : B ⊆ E.biUnion (fun y =>
          Finset.univ.filter (fun k : Fin P.n => P.leftPt k ≤ y ∧ y ≤ P.rightPt k)) := by
        intro k hk
        obtain ⟨y, hyE, hyk⟩ := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_biUnion]
        exact ⟨y, hyE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩⟩
      have hper_y : ∀ y ∈ E,
          (Finset.univ.filter (fun k : Fin P.n => P.leftPt k ≤ y ∧ y ≤ P.rightPt k)).card ≤ 2 := by
        intro y _
        let H1 : Finset (Fin P.n) := Finset.univ.filter (fun k => P.rightPt k = y)
        let H2 : Finset (Fin P.n) := Finset.univ.filter (fun k => P.leftPt k ≤ y ∧ y < P.rightPt k)
        have hsuby : Finset.univ.filter (fun k : Fin P.n => P.leftPt k ≤ y ∧ y ≤ P.rightPt k) ⊆
            H1 ∪ H2 := by
          intro k hk
          have hmem := (Finset.mem_filter.mp hk).2
          rcases eq_or_lt_of_le hmem.2 with heq | hlt
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, hlt⟩)
        have h1 : H1.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro k₁ hk₁ k₂ hk₂
          have e1 : P.rightPt k₁ = y := (Finset.mem_filter.mp hk₁).2
          have e2 : P.rightPt k₂ = y := (Finset.mem_filter.mp hk₂).2
          exact Fin.succ_injective _ (P.pts_strictMono.injective (e1.trans e2.symm))
        have h2 : H2.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro k₁ hk₁ k₂ hk₂
          have e1 := (Finset.mem_filter.mp hk₁).2
          have e2 := (Finset.mem_filter.mp hk₂).2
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
          (Finset.univ.filter (fun k : Fin P.n => P.leftPt k ≤ y ∧ y ≤ P.rightPt k)).card
            ≤ (H1 ∪ H2).card := Finset.card_le_card hsuby
          _ ≤ H1.card + H2.card := Finset.card_union_le H1 H2
          _ ≤ 1 + 1 := Nat.add_le_add h1 h2
          _ = 2 := rfl
      calc
        B.card ≤ (E.biUnion (fun y =>
            Finset.univ.filter (fun k : Fin P.n => P.leftPt k ≤ y ∧ y ≤ P.rightPt k))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ y ∈ E, (Finset.univ.filter (fun k : Fin P.n => P.leftPt k ≤ y ∧ y ≤ P.rightPt k)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ E, 2 := Finset.sum_le_sum hper_y
        _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Descomponer S(T, P) en B y Bᶜ
    unfold TINT_DEF_00004_upperSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin P.n => k ∈ B)]
    have hsumB : (∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∈ B),
        TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k * P.width k) < ε / 2 := by
      have hle1 : (∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∈ B),
          TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k * P.width k) ≤
          ∑ _k ∈ Finset.univ.filter (fun k : Fin P.n => k ∈ B), P.mesh := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hsup_le1 : TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k ≤ 1 := by
          refine csSup_le ⟨TINT_EXA_00002_thomae (P.leftPt k), P.leftPt k,
            ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩; exact (hbd x (P.subinterval_subset_Icc k hx)).2
        have hw_pos := le_of_lt (P.width_pos k)
        have hw_le := P.width_le_mesh k
        nlinarith
      have hfilt_eq : Finset.univ.filter (fun k : Fin P.n => k ∈ B) = B := by
        ext k; simp
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul] at hle1
      have hcast : (B.card : ℝ) ≤ 2 * (M : ℝ) := by
        have h1 : B.card ≤ 2 * M := by dsimp only [M]; omega
        exact_mod_cast h1
      have hm0 := le_of_lt P.mesh_pos
      have h2 : (B.card : ℝ) * P.mesh < (2 * (M : ℝ)) * (ε / (4 * (M : ℝ))) := by
        have hstep1 : (B.card : ℝ) * P.mesh ≤ (2 * (M : ℝ)) * P.mesh :=
          mul_le_mul_of_nonneg_right hcast hm0
        have hstep2 : (2 * (M : ℝ)) * P.mesh < (2 * (M : ℝ)) * (ε / (4 * (M : ℝ))) :=
          mul_lt_mul_of_pos_left hmesh (by positivity)
        linarith
      have hcan : (2 * (M : ℝ)) * (ε / (4 * (M : ℝ))) = ε / 2 := by
        field_simp [ne_of_gt hM_pos]
        ring
      rw [hfilt_eq]
      linarith
    have hsumA : (∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∉ B),
        TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k * P.width k) ≤ ε / 2 := by
      have hle1 : (∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∉ B),
          TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k * P.width k) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∉ B), (ε / 2) * P.width k := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk_notB : k ∉ B := (Finset.mem_filter.mp hk).2
        have hsup_le : TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k ≤ ε / 2 := by
          refine csSup_le ⟨TINT_EXA_00002_thomae (P.leftPt k), P.leftPt k,
            ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          by_contra hgt; push Not at hgt
          have hxE : x ∈ E :=
            (Set.Finite.mem_toFinset _).mpr ⟨P.subinterval_subset_Icc k hx, le_of_lt hgt⟩
          exact hk_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxE, hx⟩)
        exact mul_le_mul_of_nonneg_right hsup_le (le_of_lt (P.width_pos k))
      calc
        (∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∉ B),
            TINT_DEF_00004_subSup TINT_EXA_00002_thomae P k * P.width k)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => k ∉ B), (ε / 2) * P.width k := hle1
        _ ≤ ∑ k : Fin P.n, (ε / 2) * P.width k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => mul_nonneg (le_of_lt (half_pos hε)) (le_of_lt (P.width_pos k)))
        _ = (ε / 2) * ∑ k : Fin P.n, P.width k := by rw [← Finset.mul_sum]
        _ = ε / 2 := by rw [TINT_LEM_00003_sum_widths P]; ring
    linarith
  have hT_val : TINT_NOT_00002_integral h01 TINT_EXA_00002_thomae = 0 := by
    unfold TINT_NOT_00002_integral TINT_DEF_00005_lowerIntegral
    have hrange : Set.range (fun P : TINT_DEF_00003_Partition 0 1 h01 =>
        TINT_DEF_00004_lowerSum TINT_EXA_00002_thomae P) = {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact hlower_zero P
      · rintro rfl; exact ⟨TINT_LEM_00003_equidistant h01 1 le_rfl, hlower_zero _⟩
    rw [hrange, csSup_singleton]
  exact ⟨hbd, hdisc, hcont_irr, hT_int, hT_val⟩

/-! ## `TINT-CEX-00006` — Contraejemplo 2.5.5: Composición de integrables no integrable -/

/-- Función escalón exterior `g(0) = 0`, `g(y) = 1` para `y ≠ 0`. -/
noncomputable def TINT_CEX_00006_stepFun (y : ℝ) : ℝ :=
  if y = 0 then 0 else 1

/-- `TINT-CEX-00006` (Contraejemplo 2.5.5 — `ℛ([0, 1])` no es cerrado bajo composición):
`T ∈ ℛ([0, 1])` y `g ∈ ℛ([0, 1])`, pero `g ∘ T = D` en todo `[0, 1]` y `g ∘ T ∉ ℛ([0, 1])`. -/
theorem TINT_CEX_00006_comp_not_integrable :
    TINT_EXA_00002_thomae ∈ TINT_NOT_00002_RiemannSet h01 ∧
    TINT_CEX_00006_stepFun ∈ TINT_NOT_00002_RiemannSet h01 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      TINT_CEX_00006_stepFun (TINT_EXA_00002_thomae x) = TINT_EXA_00001_dirichlet x) ∧
    (fun x => TINT_CEX_00006_stepFun (TINT_EXA_00002_thomae x)) ∉ TINT_NOT_00002_RiemannSet h01 := by
  have hT_int := TINT_PRO_00012_thomae_properties.2.2.2.1
  have hg_mono : MonotoneOn TINT_CEX_00006_stepFun (Set.Icc 0 1) := by
    intro y₁ hy₁ y₂ hy₂ hle
    unfold TINT_CEX_00006_stepFun
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exfalso; subst h2; exact h1 (le_antisymm hle hy₁.1)
    · exact le_rfl
  have hg_int : TINT_CEX_00006_stepFun ∈ TINT_NOT_00002_RiemannSet h01 :=
    TINT_THM_00008_monotone_integrable h01 hg_mono
  have hcomp_eq : ∀ x : ℝ,
      TINT_CEX_00006_stepFun (TINT_EXA_00002_thomae x) = TINT_EXA_00001_dirichlet x := by
    intro x
    by_cases hq : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := hq
      rw [TINT_EXA_00002_thomae_rat]
      have hpos : (1 : ℝ) / (q.den : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
        positivity
      unfold TINT_CEX_00006_stepFun TINT_EXA_00001_dirichlet
      rw [if_neg hpos, if_pos (⟨q, rfl⟩ : ∃ r : ℚ, (r : ℝ) = (q : ℝ))]
    · have hirr : Irrational x := hq
      rw [TINT_EXA_00002_thomae_irr hirr]
      unfold TINT_CEX_00006_stepFun TINT_EXA_00001_dirichlet
      rw [if_pos rfl, if_neg hq]
  have hfun_eq : (fun x => TINT_CEX_00006_stepFun (TINT_EXA_00002_thomae x)) =
      TINT_EXA_00001_dirichlet := funext hcomp_eq
  have hnot_int : (fun x => TINT_CEX_00006_stepFun (TINT_EXA_00002_thomae x)) ∉
      TINT_NOT_00002_RiemannSet h01 := by
    rw [hfun_eq]
    exact TINT_CEX_00004_dirichlet_not_integrable.2.2.2
  exact ⟨hT_int, hg_int, fun x _ => hcomp_eq x, hnot_int⟩

end TratadoIntegracion.Chapter2.Pathologies
