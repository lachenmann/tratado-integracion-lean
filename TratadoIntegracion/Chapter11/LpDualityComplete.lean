import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter8.RieszFischer
import TratadoIntegracion.Chapter8.DensitySeparability
import TratadoIntegracion.Chapter8.HilbertDuality
import TratadoIntegracion.Chapter11.SignedMeasuresHahn
import TratadoIntegracion.Chapter11.JordanBanachComplex
import TratadoIntegracion.Chapter11.RadonNikodym

/-!
# Capítulo 11, Sección 11.5 — Dualidad completa `(L^p(μ))* ≅ L^q(μ)` (`1 ≤ p < ∞`)

Certificación en nivel `lean-structural` de los dos resultados de §11.5 de
`TINT-C11 v1.0.0` (100 % libre de elección plena y de elección dependiente,
y sin importar ningún módulo de los Capítulos 9 o 10):

- `TINT-THM-00063` (`choice-use: AC_omega`): Teorema de representación de Riesz para `L^p(μ)`
  (F. Riesz 1910, Steinhaus 1919):
  - `TINT_THM_00063_lp_dual_isometry_sigmaFinite`: para `1 ≤ p < ∞` (incluido `p = 1`) y `μ`
    `σ`-finita, `Φ : L^q(μ) → (L^p(μ))*` es un isomorfismo lineal isométrico sobreyectivo.
  - `TINT_THM_00063_lp_dual_isometry_arbitrary`: para `1 < p < ∞` y `μ` completamente arbitraria,
    `Φ : L^q(μ) → (L^p(μ))*` es un isomorfismo lineal isométrico sobreyectivo.
- `TINT-CEX-00032` (`choice-use: AC_omega`): Necesidad de la `σ`-finitud en `(L¹(μ))* ≅ L^∞(μ)`
  sobre `[0, 1]` con la `σ`-álgebra numerable-conumerable y la medida de conteo `#`.
-/

namespace TratadoIntegracion.Chapter11.LpDualityComplete

open Function Filter
open scoped Classical
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter8.RieszFischer
open TratadoIntegracion.Chapter8.DensitySeparability
open TratadoIntegracion.Chapter8.HilbertDuality
open TratadoIntegracion.Chapter11.SignedMeasuresHahn
open TratadoIntegracion.Chapter11.JordanBanachComplex
open TratadoIntegracion.Chapter11.RadonNikodym

/-! ### Auxiliares locales sobre exponentes conjugados e indicatrices en `L^p(μ)` -/

private lemma conj_exp_eq_of_gt_one {p : ℝ} (hp : 1 < p) :
    TINT_DEF_00034_conjExponent (.fin p (le_of_lt hp)) =
      .fin (p / (p - 1)) (by
        have hpos : 0 < p - 1 := by linarith
        rw [le_div_iff₀ hpos]; linarith) := by
  dsimp only [TINT_DEF_00034_conjExponent]; rw [dif_pos hp]

private lemma conj_exp_eq_one :
    TINT_DEF_00034_conjExponent (.fin 1 le_rfl) = .infty := by
  dsimp only [TINT_DEF_00034_conjExponent]; rw [dif_neg (lt_irrefl 1)]

private lemma indicator_in_Lp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {E : Set X} (hE : E ∈ M.sets) (hEfin : μ E < posInf) :
    TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (TINT_DEF_00024_indicator E)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨realMeasurable_indicator hE, ?_⟩
  have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_DEF_00024_indicator E) x)) p hp0) =
      TINT_DEF_00024_nnIndicator E := funext fun x => by
    by_cases hx : x ∈ E
    · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, extAbs_fin, abs_one, ofReal_one_rn]
      exact ext_finite (rpow_one_left_c8 p)
    · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, extAbs_fin, abs_zero, ofReal_zero_rn]
      exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
  show TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf
  rw [hpt, nnIntegral_indicator_eq μ hE]
  obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp hEfin
  rw [hr]; exact finite_lt_posInf _ _

private lemma indicator_Lp_norm {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    {E : Set X} (hE : E ∈ M.sets) :
    (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun (TINT_DEF_00024_indicator E))).toReal =
      TINT_LEM_00011_rpow (μ E).toReal (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_DEF_00024_indicator E) x)) p hp0) =
      TINT_DEF_00024_nnIndicator E := funext fun x => by
    by_cases hx : x ∈ E
    · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, extAbs_fin, abs_one, ofReal_one_rn]
      exact ext_finite (rpow_one_left_c8 p)
    · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, extAbs_fin, abs_zero, ofReal_zero_rn]
      exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
  change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)).toReal = _
  rw [hpt, nnIntegral_indicator_eq μ hE]
  cases μ E with
  | posInf =>
    change (0 : ℝ) = TINT_LEM_00011_rpow 0 (1 / p)
    unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
  | finite r _ => rfl

private lemma functional_ext {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    {Λ₁ Λ₂ : TINT_DEF_00038_BoundedLinearFunctional N}
    (h : ∀ v, Λ₁.toFun v = Λ₂.toFun v) : Λ₁ = Λ₂ := by
  cases Λ₁; cases Λ₂; congr; exact funext h

private lemma dualPairing_eval_mk {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (p : TINT_DEF_00034_Exponent)
    (f : { h : X → TINT_DEF_00015_ExtReal // TINT_DEF_00034_InLp μ p h })
    (g : { h : X → TINT_DEF_00015_ExtReal // TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent p) h }) :
    (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g)).toFun
      (Quotient.mk (lpSetoid μ p) f) =
      TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep g.1 x) := by
  have hrel : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
      (Quotient.out (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g)).1 x = g.1 x) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g))
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ f.2
  have hrg' := TINT_PRO_00037_finite_ae_and_realRep μ (Quotient.out (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g)).2
  have hh := TINT_THM_00041_holder_l1 μ p f.2 g.2
  have hae : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
      ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
        TINT_PRO_00037_realRep (Quotient.out (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g)).1 y) x =
      ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep g.1 y) x) :=
    ae_mono hrel fun x hx => by
      show TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f.1 x * _) =
        .finite (TINT_PRO_00037_realRep f.1 x * _)
      congr 1; congr 1; unfold TINT_PRO_00037_realRep; rw [hx]
  exact (TINT_PRO_00033_ae_invariance μ hh.1 (realMeasurable_mul hrf.2.1 hrg'.2.1) hae).2

private lemma realMeasurable_rpow_abs_c11 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → ℝ} (hg : TINT_DEF_00023_RealMeasurable M g) {r : ℝ} (hr : 0 < r) :
    TINT_DEF_00023_RealMeasurable M (fun x => TINT_LEM_00011_rpow |g x| r) := fun c => by
  by_cases hc : c < 0
  · convert M.univ_mem using 1; ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    show c < TINT_LEM_00011_rpow |g x| r; exact lt_of_lt_of_le hc (rpow_nonneg_c8 _ _)
  · push Not at hc
    have heq : { x | TINT_DEF_00015_ExtReal.finite c < .finite (TINT_LEM_00011_rpow |g x| r) } =
        { x | TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow c (1 / r)) (rpow_nonneg_c8 _ _) <
          extAbs (ofRealFun g x) } := by
      ext x; simp only [Set.mem_setOf_eq]
      change c < TINT_LEM_00011_rpow |g x| r ↔
        TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow c (1 / r)) (rpow_nonneg_c8 _ _) < extAbs (.finite (g x))
      rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
      constructor
      · intro hlt
        have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / r) (by positivity))
          (Set.mem_Ici.mpr hc) (Set.mem_Ici.mpr (rpow_nonneg_c8 _ _)) hlt
        dsimp only at h
        rwa [rpow_mul_c8 (abs_nonneg _) hr (by positivity), mul_one_div_cancel (ne_of_gt hr),
             rpow_one_right_c8 (abs_nonneg _)] at h
      · intro hlt
        have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 r hr)
          (Set.mem_Ici.mpr (rpow_nonneg_c8 _ _)) (Set.mem_Ici.mpr (abs_nonneg _)) hlt
        dsimp only at h
        rwa [rpow_mul_c8 hc (by positivity) hr, one_div_mul_cancel (ne_of_gt hr),
             rpow_one_right_c8 hc] at h
    rw [heq]; exact nnMeasurable_extAbs hg (TINT_LEM_00011_rpow c (1 / r))

private lemma lp_dual_functional_unique {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp : 1 ≤ p)
    (hsf : p = 1 → TINT_DEF_00020_IsSigmaFinite μ)
    {G1 G2 : TINT_DEF_00035_LpQuotient μ (TINT_DEF_00034_conjExponent (.fin p hp))}
    (heq : TINT_PRO_00042_dualPairing μ (.fin p hp) G1 = TINT_PRO_00042_dualPairing μ (.fin p hp) G2) :
    G1 = G2 := by
  let q := TINT_DEF_00034_conjExponent (.fin p hp)
  let Nq := TINT_PRO_00038_lpQuot_normedSpace μ q
  let D := TINT_DEF_00038_dualSpace (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))
  have hdiff : TINT_PRO_00042_dualPairing μ (.fin p hp) (Nq.add G1 (Nq.neg G2)) = D.zero := by
    have hlin := TINT_PRO_00042_pairing_bounded_linear μ (.fin p hp)
    rw [hlin.2.1]
    have hneg_eq : Nq.neg G2 = Nq.smul (-1) G2 := by
      have h0 : Nq.smul 0 G2 = Nq.zero := (Nq.norm_eq_zero_iff _).mp (by rw [Nq.norm_smul, abs_zero, zero_mul])
      have h1 : Nq.add G2 (Nq.smul (-1) G2) = Nq.zero := by
        calc Nq.add G2 (Nq.smul (-1) G2)
            = Nq.add (Nq.smul 1 G2) (Nq.smul (-1) G2) := by rw [Nq.one_smul]
          _ = Nq.smul (1 + (-1)) G2 := (Nq.add_smul 1 (-1) G2).symm
          _ = Nq.smul 0 G2 := by norm_num
          _ = Nq.zero := h0
      calc Nq.neg G2 = Nq.add (Nq.neg G2) Nq.zero := by rw [Nq.add_comm, Nq.zero_add]
        _ = Nq.add (Nq.neg G2) (Nq.add G2 (Nq.smul (-1) G2)) := by rw [h1]
        _ = Nq.add (Nq.add (Nq.neg G2) G2) (Nq.smul (-1) G2) := (Nq.add_assoc _ _ _).symm
        _ = Nq.add Nq.zero (Nq.smul (-1) G2) := by rw [Nq.neg_add_cancel]
        _ = Nq.smul (-1) G2 := Nq.zero_add _
    have hneg : TINT_PRO_00042_dualPairing μ (.fin p hp) (Nq.neg G2) =
        D.neg (TINT_PRO_00042_dualPairing μ (.fin p hp) G2) := by
      rw [hneg_eq, hlin.2.2]; exact functional_ext fun F => by show (-1 : ℝ) * _ = -_; ring
    rw [hneg, heq]; exact functional_ext fun F => by show _ + -_ = 0; ring
  have hiso : TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin p hp) (Nq.add G1 (Nq.neg G2))) =
      Nq.norm (Nq.add G1 (Nq.neg G2)) := by
    rcases eq_or_lt_of_le hp with rfl | hgt
    · exact TINT_PRO_00042_pairing_isometry_p_one_sigmaFinite μ (hsf rfl) _
    · exact TINT_PRO_00042_pairing_isometry_gt_one μ (.fin p hp) hgt _
  have hnorm0 : Nq.norm (Nq.add G1 (Nq.neg G2)) = 0 := by
    rw [← hiso, hdiff]
    exact le_antisymm (TINT_DEF_00038_opNorm_le D.zero le_rfl fun _ => by show |(0 : ℝ)| ≤ 0 * _; simp)
      (TINT_DEF_00038_opNorm_nonneg _)
  have h0 : Nq.add G1 (Nq.neg G2) = Nq.zero := (Nq.norm_eq_zero_iff _).mp hnorm0
  calc G1 = Nq.add G1 Nq.zero := by rw [Nq.add_comm, Nq.zero_add]
    _ = Nq.add G1 (Nq.add (Nq.neg G2) G2) := by rw [Nq.neg_add_cancel]
    _ = Nq.add (Nq.add G1 (Nq.neg G2)) G2 := (Nq.add_assoc _ _ _).symm
    _ = Nq.add Nq.zero G2 := by rw [h0]
    _ = G2 := Nq.zero_add G2

private lemma normed_neg_eq_neg_one {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.neg u = N.smul (-1) u := by
  have h0 : N.smul 0 u = N.zero := (N.norm_eq_zero_iff _).mp (by rw [N.norm_smul, abs_zero, zero_mul])
  have h1 : N.add u (N.smul (-1) u) = N.zero := by
    calc N.add u (N.smul (-1) u)
        = N.add (N.smul 1 u) (N.smul (-1) u) := by rw [N.one_smul]
      _ = N.smul (1 + (-1)) u := (N.add_smul 1 (-1) u).symm
      _ = N.smul 0 u := by norm_num
      _ = N.zero := h0
  calc N.neg u = N.add (N.neg u) N.zero := by rw [N.add_comm, N.zero_add]
    _ = N.add (N.neg u) (N.add u (N.smul (-1) u)) := by rw [h1]
    _ = N.add (N.add (N.neg u) u) (N.smul (-1) u) := (N.add_assoc _ _ _).symm
    _ = N.add N.zero (N.smul (-1) u) := by rw [N.neg_add_cancel]
    _ = N.smul (-1) u := N.zero_add _

/-! ### `TINT-THM-00063` (§11.5.1): Teorema de representación de Riesz para `L^p(μ)` -/

/-- Paso 1 de `TINT-THM-00063`: Representación de Riesz para `μ(X) < +∞` y `1 ≤ p < ∞`. -/
private lemma lp_dual_finite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hμ : TINT_DEF_00020_IsFinite μ)
    {p : ℝ} (hp : 1 ≤ p)
    (Λ : TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))) :
    let q := TINT_DEF_00034_conjExponent (.fin p hp)
    ∃ G : TINT_DEF_00035_LpQuotient μ q,
      TINT_PRO_00042_dualPairing μ (.fin p hp) G = Λ ∧
      TINT_PRO_00038_lpQuot_norm μ q G ≤ TINT_DEF_00038_opNorm Λ := by
  intro q
  have hp0 : 0 < p := by linarith
  let Np := TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)
  have hμE_fin : ∀ E ∈ M.sets, μ E < posInf := fun E hE => lt_of_le_of_lt (measure_le_univ_rn μ hE) hμ
  let indClass : ∀ (E : Set X), E ∈ M.sets → TINT_DEF_00035_LpQuotient μ (.fin p hp) :=
    fun E hE => Quotient.mk (lpSetoid μ (.fin p hp))
      ⟨ofRealFun (TINT_DEF_00024_indicator E), indicator_in_Lp μ hp hE (hμE_fin E hE)⟩
  -- Definir `ν(E) := Λ([1_E])` (normalizada a `0` fuera de `ℳ`)
  let νval : Set X → ℝ := fun E => by classical exact if h : E ∈ M.sets then Λ.toFun (indClass E h) else 0
  have hν_add : ∀ {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets), Disjoint A B →
      νval (A ∪ B) = νval A + νval B := fun {A B} hA hB hd => by
    classical simp only [νval, dif_pos (M.union_mem hA hB), dif_pos hA, dif_pos hB]
    have hcl : indClass (A ∪ B) (M.union_mem hA hB) = Np.add (indClass A hA) (indClass B hB) :=
      Quotient.sound (ae_of_all_rn μ fun x => by
        show ofRealFun (TINT_DEF_00024_indicator (A ∪ B)) x =
          TINT_THM_00042_lpAdd (ofRealFun (TINT_DEF_00024_indicator A)) (ofRealFun (TINT_DEF_00024_indicator B)) x
        by_cases hxA : x ∈ A
        · have hxB : x ∉ B := Set.disjoint_left.mp hd hxA
          simp [ofRealFun, TINT_DEF_00024_indicator, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, hxA, hxB, Chapter6.DominatedConvergence.extToReal]
        · by_cases hxB : x ∈ B <;>
            simp [ofRealFun, TINT_DEF_00024_indicator, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, hxA, hxB, Chapter6.DominatedConvergence.extToReal])
    rw [hcl, Λ.map_add]
  have hν_bd : ∀ E ∈ M.sets, |νval E| ≤ TINT_DEF_00038_opNorm Λ * TINT_LEM_00011_rpow (μ E).toReal (1 / p) :=
    fun E hE => by
      classical simp only [νval, dif_pos hE]
      have h := TINT_DEF_00038_opNorm_bound Λ (indClass E hE)
      have hn : Np.norm (indClass E hE) = TINT_LEM_00011_rpow (μ E).toReal (1 / p) :=
        indicator_Lp_norm μ hp hE
      rwa [hn] at h
  let ν : TINT_DEF_00047_SignedMeasure M := {
    toFun := fun E => .finite (νval E)
    no_negInf := fun _ _ h => by cases h
    empty := by
      congr 1; classical simp only [νval, dif_pos M.empty_mem]
      have h0 : indClass ∅ M.empty_mem = Np.zero :=
        Quotient.sound (ae_of_all_rn μ fun x => by
          show ofRealFun (TINT_DEF_00024_indicator ∅) x = .finite 0
          simp [ofRealFun, TINT_DEF_00024_indicator])
      rw [h0]; have h := Λ.map_add Np.zero Np.zero; rw [Np.zero_add] at h; linarith
    sigma_add := fun E hE hd => by
      have hU_m := M.iUnion_mem E hE
      have hfin_add : ∀ s : Finset ℕ, νval (⋃ n ∈ s, E n) = ∑ n ∈ s, νval (E n) := fun s => by
        classical induction s using Finset.induction with
        | empty =>
          simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, Finset.sum_empty, νval, dif_pos M.empty_mem]
          have h0 : indClass ∅ M.empty_mem = Np.zero :=
            Quotient.sound (ae_of_all_rn μ fun x => by simp [ofRealFun, TINT_DEF_00024_indicator])
          rw [h0]; have h := Λ.map_add Np.zero Np.zero; rw [Np.zero_add] at h; linarith
        | insert k s hk ih =>
          have hU_eq : (⋃ n ∈ insert k s, E n) = E k ∪ ⋃ n ∈ s, E n := by ext x; simp
          have hds : Disjoint (E k) (⋃ n ∈ s, E n) := Set.disjoint_left.mpr fun x hxk hxs => by
            obtain ⟨j, hjs, hxj⟩ := Set.mem_iUnion₂.mp hxs
            exact Set.disjoint_left.mp (hd (fun e : k = j => hk (e.symm ▸ hjs))) hxk hxj
          rw [hU_eq, hν_add (hE k) (M.biUnion_finset_mem s E fun j _ => hE j) hds, ih, Finset.sum_insert hk]
      have habs_sm : Summable (fun n => |νval (E n)|) :=
        summable_of_sum_range_le (fun _ => abs_nonneg _)
          (c := 2 * TINT_DEF_00038_opNorm Λ * TINT_LEM_00011_rpow (μ Set.univ).toReal (1 / p)) fun N => by
          let Pset := (Finset.range N).filter (fun n => 0 ≤ νval (E n))
          let Nset := (Finset.range N).filter (fun n => ¬ 0 ≤ νval (E n))
          have hpart : ∑ n ∈ Finset.range N, |νval (E n)| =
              νval (⋃ n ∈ Pset, E n) - νval (⋃ n ∈ Nset, E n) := by
            rw [hfin_add Pset, hfin_add Nset, ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => 0 ≤ νval (E n))]
            have h1 : ∑ n ∈ Pset, |νval (E n)| = ∑ n ∈ Pset, νval (E n) :=
              Finset.sum_congr rfl fun n hn => abs_of_nonneg (Finset.mem_filter.mp hn).2
            have h2 : ∑ n ∈ Nset, |νval (E n)| = -(∑ n ∈ Nset, νval (E n)) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun n hn => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hn).2)
            change (∑ n ∈ Pset, |νval (E n)|) + (∑ n ∈ Nset, |νval (E n)|) = _; linarith
          rw [hpart]
          have hPm := M.biUnion_finset_mem Pset E fun n _ => hE n
          have hNm := M.biUnion_finset_mem Nset E fun n _ => hE n
          have hb1 := hν_bd _ hPm; have hb2 := hν_bd _ hNm
          have hmono_P : TINT_LEM_00011_rpow (μ (⋃ n ∈ Pset, E n)).toReal (1 / p) ≤
              TINT_LEM_00011_rpow (μ Set.univ).toReal (1 / p) :=
            rpow_mono_c8 (TINT_DEF_00015_NNExtReal.toReal_nonneg _) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)
              (div_pos one_pos hp0) (toReal_le_toReal hμ (measure_le_univ_rn μ hPm))
          have hmono_N : TINT_LEM_00011_rpow (μ (⋃ n ∈ Nset, E n)).toReal (1 / p) ≤
              TINT_LEM_00011_rpow (μ Set.univ).toReal (1 / p) :=
            rpow_mono_c8 (TINT_DEF_00015_NNExtReal.toReal_nonneg _) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)
              (div_pos one_pos hp0) (toReal_le_toReal hμ (measure_le_univ_rn μ hNm))
          have hop := TINT_DEF_00038_opNorm_nonneg Λ
          nlinarith [le_abs_self (νval (⋃ n ∈ Pset, E n)), neg_le_abs (νval (⋃ n ∈ Nset, E n))]
      constructor
      · intro r hr
        have hreq : νval (⋃ n, E n) = r := by cases hr; rfl
        refine ⟨fun n => νval (E n), fun _ => rfl, habs_sm, ?_⟩
        rw [← hreq, habs_sm.of_abs.hasSum_iff_tendsto_nat]
        have htail_eq : ∀ N : ℕ, νval (⋃ n, E n) - ∑ n ∈ Finset.range N, νval (E n) =
            νval ((⋃ n, E n) \ ⋃ n ∈ Finset.range N, E n) := fun N => by
          have hFm := M.biUnion_finset_mem (Finset.range N) E fun n _ => hE n
          have hsub : (⋃ n ∈ Finset.range N, E n) ⊆ ⋃ n, E n := fun x hx =>
            let ⟨n, _, hxn⟩ := Set.mem_iUnion₂.mp hx; Set.mem_iUnion.mpr ⟨n, hxn⟩
          have hsp := hν_add hFm (M.sdiff_mem hU_m hFm) disjoint_sdiff_self_right
          rw [Set.union_sdiff_cancel hsub, hfin_add (Finset.range N)] at hsp; linarith
        rw [Metric.tendsto_atTop]; intro ε hε
        let BN : ℕ → Set X := fun N => (⋃ n, E n) \ ⋃ n ∈ Finset.range N, E n
        have hBN_m : ∀ N, BN N ∈ M.sets := fun N => M.sdiff_mem hU_m (M.biUnion_finset_mem _ E fun n _ => hE n)
        have hBN_anti : Antitone BN := antitone_nat_of_succ_le fun N x ⟨hxU, hxn⟩ =>
          ⟨hxU, fun hmem => hxn (by
            obtain ⟨j, hjr, hxj⟩ := Set.mem_iUnion₂.mp hmem
            have : j < N := Finset.mem_range.mp hjr
            exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), hxj⟩)⟩
        have hBN_inter : (⋂ N, BN N) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
          obtain ⟨hU, _⟩ := Set.mem_iInter.mp hx 0
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hU
          exact (Set.mem_iInter.mp hx (k + 1)).2 (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hxk⟩)
        have hcont := TINT_PRO_00026_continuity_from_above μ BN hBN_m hBN_anti (hμE_fin _ (hBN_m 0))
        rw [hBN_inter, μ.empty] at hcont
        let δ := TINT_LEM_00011_rpow (ε / (TINT_DEF_00038_opNorm Λ + 1)) p
        have hδ_pos : 0 < δ := rpow_pos_c8 (div_pos hε (by linarith [TINT_DEF_00038_opNorm_nonneg Λ])) p
        have hlt_δ : TINT_PRO_00023_nnInf (Set.range fun N => μ (BN N)) < ofReal δ := by
          rw [← hcont, ofReal_of_nonneg (le_of_lt hδ_pos)]; exact hδ_pos
        obtain ⟨_, ⟨N0, rfl⟩, hN0⟩ := exists_lt_of_nnInf_lt hlt_δ
        refine ⟨N0, fun N hN => ?_⟩
        rw [Real.dist_eq, show (∑ n ∈ Finset.range N, νval (E n)) - νval (⋃ n, E n) =
            -(νval (⋃ n, E n) - ∑ n ∈ Finset.range N, νval (E n)) by ring, abs_neg, htail_eq N]
        have hμN : (μ (BN N)).toReal < δ := by
          have := lt_of_le_of_lt (measure_mono_rn μ (hBN_m N) (hBN_m N0) (hBN_anti hN)) hN0
          obtain ⟨rN, _, hrN⟩ := (lt_posInf_iff_exists_finite _).mp (hμE_fin _ (hBN_m N))
          rw [hrN, ofReal_of_nonneg (le_of_lt hδ_pos)] at this; rw [hrN]; exact this
        have hpow_lt : TINT_LEM_00011_rpow (μ (BN N)).toReal (1 / p) < ε / (TINT_DEF_00038_opNorm Λ + 1) := by
          have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / p) (div_pos one_pos hp0))
            (Set.mem_Ici.mpr (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) (Set.mem_Ici.mpr (le_of_lt hδ_pos)) hμN
          dsimp only at h
          have hd : TINT_LEM_00011_rpow δ (1 / p) = ε / (TINT_DEF_00038_opNorm Λ + 1) := by
            dsimp [δ]; rw [rpow_mul_c8 (le_of_lt (div_pos hε (by linarith [TINT_DEF_00038_opNorm_nonneg Λ]))) hp0 (div_pos one_pos hp0),
              mul_one_div_cancel (ne_of_gt hp0), rpow_one_right_c8 (le_of_lt (div_pos hε (by linarith [TINT_DEF_00038_opNorm_nonneg Λ])))]
          rwa [hd] at h
        have hbd := hν_bd (BN N) (hBN_m N)
        have hop_pos : 0 < TINT_DEF_00038_opNorm Λ + 1 := by linarith [TINT_DEF_00038_opNorm_nonneg Λ]
        calc |νval (BN N)|
            ≤ TINT_DEF_00038_opNorm Λ * TINT_LEM_00011_rpow (μ (BN N)).toReal (1 / p) := hbd
          _ ≤ (TINT_DEF_00038_opNorm Λ + 1) * TINT_LEM_00011_rpow (μ (BN N)).toReal (1 / p) := by
              nlinarith [rpow_nonneg_c8 (μ (BN N)).toReal (1 / p)]
          _ < (TINT_DEF_00038_opNorm Λ + 1) * (ε / (TINT_DEF_00038_opNorm Λ + 1)) :=
              mul_lt_mul_of_pos_left hpow_lt hop_pos
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hop_pos)
      · intro hinf; cases hinf
  }
  have hν_fin : TINT_DEF_00047_IsFiniteSigned ν := fun E _ => ⟨νval E, rfl⟩
  have hν_sf : TINT_DEF_00047_IsSigmaFiniteSigned ν :=
    ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => ⟨νval Set.univ, rfl⟩⟩
  have hν_ac : TINT_DEF_00049_AbsContSigned ν μ := fun E hE hμ0 => by
    change TINT_DEF_00015_ExtReal.finite (νval E) = .finite 0; congr 1
    have hb := hν_bd E hE
    rw [hμ0, toReal_zero_rn, show TINT_LEM_00011_rpow 0 (1 / p) = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)], mul_zero] at hb
    exact abs_nonpos_iff.mp hb
  -- Aplicar Lebesgue–Radon–Nikodym (Teorema 11.4.4)
  have hμ_sf : TINT_DEF_00020_IsSigmaFinite μ :=
    ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => hμ⟩
  obtain ⟨νa, νs, f0, _, _, hac_a, hs_s, hder, hadd, hfin_a⟩ :=
    (TINT_THM_00062_radon_nikodym_signed_and_complex μ hμ_sf).1 ν hν_sf
  have hνs_0 : ∀ E ∈ M.sets, νs E = .finite 0 := fun E hE =>
    (TINT_PRO_00055_absCont_eps_delta νs μ).2.2 (fun F hF h0 => by
      have ha0 := hac_a F hF h0; have hv0 := hν_ac F hF h0
      rcases hadd F hF with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨r1, r2, e1, e2, e3⟩
      · rw [hv0] at hi; cases hi
      · rw [hv0] at hi; cases hi
      · rw [e2]; rw [ha0] at e1; rw [hv0] at e3; congr 1
        have hr1 : r1 = 0 := by cases e1; rfl
        have hr12 : r1 + r2 = 0 := by
          have h := congrArg Chapter6.DominatedConvergence.extToReal e3
          change 0 = r1 + r2 at h; exact h.symm
        linarith) hs_s E hE
  have hf0_L1 : TINT_DEF_00028_L1Integrable μ f0 := (hfin_a hν_fin).1
  let g : X → ℝ := TINT_PRO_00037_realRep f0
  have hfin_f0 : TINT_DEF_00027_AlmostEverywhere μ (fun x => extAbs (f0 x) < posInf) :=
    (TINT_PRO_00032_zero_and_finite_ae μ (TINT_PRO_00030_algebra M hf0_L1.1 hf0_L1.1).2.2.2.1).2
      ((TINT_DEF_00028_l1Integrable_iff_abs μ f0).mp hf0_L1).2
  have hae_g : TINT_DEF_00027_AlmostEverywhere μ (fun x => ofRealFun g x = f0 x) :=
    ae_mono hfin_f0 fun x hx => by
      cases hf' : f0 x with
      | posInf => rw [hf'] at hx; cases hx
      | negInf => rw [hf'] at hx; cases hx
      | finite r =>
        show ofRealFun (TINT_PRO_00037_realRep f0) x = .finite r
        dsimp only [ofRealFun, TINT_PRO_00037_realRep]; rw [hf']; rfl
  have hg_m : TINT_DEF_00023_RealMeasurable M g := by
    have hpos := (TINT_PRO_00030_algebra M hf0_L1.1 hf0_L1.1).2.2.2.2.1
    have hneg := (TINT_PRO_00030_algebra M hf0_L1.1 hf0_L1.1).2.2.2.2.2.1
    have heq_s : g = fun x => (extPosPart (f0 x)).toReal - (extNegPart (f0 x)).toReal := funext fun x => by
      dsimp only [g, TINT_PRO_00037_realRep]
      cases f0 x with
      | posInf => simp [extPosPart, extNegPart, toReal_zero_rn]; rfl
      | negInf => simp [extPosPart, extNegPart, toReal_zero_rn]; rfl
      | finite t =>
        simp only [extPosPart_finite, extNegPart_finite]
        rw [ofReal_of_nonneg (le_max_right _ _), ofReal_of_nonneg (le_max_right _ _), toReal_finite, toReal_finite]
        by_cases ht : 0 ≤ t
        · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0)]; show t = t - 0; ring
        · rw [max_eq_right (le_of_not_ge ht), max_eq_left (by linarith : 0 ≤ -t)]; show t = 0 - (-t); ring
    rw [heq_s]; exact realMeasurable_sub (realMeasurable_toReal_nn hpos) (realMeasurable_toReal_nn hneg)
  have hg_L1 : TINT_DEF_00028_L1Integrable μ (ofRealFun g) :=
    (TINT_DEF_00028_l1Integrable_iff_abs μ _).mpr ⟨hg_m, by
      rw [(TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae_g fun x hx => by rw [hx])]
      exact ((TINT_DEF_00028_l1Integrable_iff_abs μ f0).mp hf0_L1).2⟩
  have hν_eq_g : ∀ E ∈ M.sets, νval E = TINT_DEF_00028_l1IntegralOn μ E (ofRealFun g) := fun E hE => by
    rcases hadd E hE with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨r1, r2, e1, e2, e3⟩
    · cases hi
    · cases hi
    · have hr2 : r2 = 0 := by have := (hνs_0 E hE).symm.trans e2; cases this; rfl
      have hfv : νval E = r1 := by have h3 : νval E = r1 + r2 := congrArg Chapter6.DominatedConvergence.extToReal e3; linarith
      rcases hder.2.2 E hE with ⟨_, hvi⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
      · rw [e1] at hvi; cases hvi
      · have hr1 : r1 = rp - rn := by have := e1.symm.trans hv; cases this; rfl
        rw [hfv, hr1]; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        have hpos_i : TINT_DEF_00026_nnIntegral μ (fun x => extPosPart (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator E x))) =
            TINT_DEF_00026_nnIntegralOn μ E (fun x => extPosPart (f0 x)) :=
          (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae_g fun x hx => by
            by_cases hxE : x ∈ E
            · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hx]
              cases f0 x <;> simp [extPosPart]
            · simp [ofRealFun, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hxE, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart_finite, zero_def]; exact (mul_zero _).symm)
        have hneg_i : TINT_DEF_00026_nnIntegral μ (fun x => extNegPart (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator E x))) =
            TINT_DEF_00026_nnIntegralOn μ E (fun x => extNegPart (f0 x)) :=
          (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae_g fun x hx => by
            by_cases hxE : x ∈ E
            · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hxE, mul_one, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, hx]
              cases f0 x <;> simp [extNegPart]
            · simp [ofRealFun, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hxE, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart_finite, zero_def]; exact (mul_zero _).symm)
        rw [hpos_i, hneg_i, hrpe, hrne]; rfl
  -- Linealidad sobre simples integrables `s ∈ 𝒮_int(μ)`
  have hsimple_eq : ∀ (s : X → ℝ) (hs : TINT_PRO_00040_IsIntegrableSimple μ s),
      Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp))
        ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hs⟩) =
      TINT_DEF_00028_l1Integral μ (ofRealFun fun x => s x * g x) := by
    rintro s ⟨m, c, E, hEm, _, hseq⟩
    have hind_L1 : ∀ j : Fin m, TINT_DEF_00028_L1Integrable μ (fun x => TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (E j) x)) :=
      fun j => (TINT_DEF_00028_l1Integrable_iff_abs μ _).mpr ⟨
        (TINT_PRO_00030_algebra M hg_m (by
          intro r; have : { x | TINT_DEF_00015_ExtReal.finite r < extIndicator (E j) x } =
              if r < 0 then Set.univ else if r < 1 then E j else ∅ := by
            ext x; by_cases hx : x ∈ E j <;> by_cases h0 : r < 0 <;> by_cases h1 : r < 1 <;>
              (simp [extIndicator, TINT_DEF_00024_indicator, hx, h0, h1]; try linarith)
          rw [this]; split_ifs; exact M.univ_mem; exact hEm j; exact M.empty_mem)).2.2.1,
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
          by_cases hx : x ∈ E j <;> simp [extIndicator, TINT_DEF_00024_indicator, hx, ofRealFun, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial])
          ((TINT_DEF_00028_l1Integrable_iff_abs μ _).mp hg_L1).2⟩
    have hsum_L1 : ∀ k (hk : k ≤ m),
        let sk : X → ℝ := fun x => ∑ j : Fin k, c ⟨j.val, by omega⟩ * TINT_DEF_00024_indicator (E ⟨j.val, by omega⟩) x
        have hsk : TINT_PRO_00040_IsIntegrableSimple μ sk :=
          ⟨k, fun j => c ⟨j.val, by omega⟩, fun j => E ⟨j.val, by omega⟩,
           fun j => hEm _, fun j => hμE_fin _ (hEm _), fun _ => rfl⟩
        TINT_DEF_00028_L1Integrable μ (ofRealFun fun x => sk x * g x) ∧
        Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp))
          ⟨ofRealFun sk, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hsk⟩) =
        TINT_DEF_00028_l1Integral μ (ofRealFun fun x => sk x * g x) := by
      intro k hk; induction k with
      | zero =>
        intro sk hsk
        have h0_eq : sk = fun _ => 0 := funext fun _ => by simp [sk]
        refine ⟨(TINT_DEF_00028_l1Integrable_iff_abs μ _).mpr ⟨by
          show TINT_DEF_00023_RealMeasurable M (fun x => sk x * g x)
          rw [show (fun x => sk x * g x) = fun _ => (0 : ℝ) from funext fun _ => by simp [h0_eq]]
          exact realMeasurable_const_rn M 0, by
          simp_rw [h0_eq, zero_mul, ofRealFun, extAbs_fin, abs_zero, ofReal_zero_rn, nnIntegral_zero_eq]; exact finite_lt_posInf 0 le_rfl⟩, ?_⟩
        have hcl0 : Quotient.mk (lpSetoid μ (.fin p hp))
            ⟨ofRealFun sk, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hsk⟩ = Np.zero :=
          Quotient.sound (ae_of_all_rn μ fun _ => by simp [h0_eq, ofRealFun])
        rw [hcl0]; have h := Λ.map_add Np.zero Np.zero; rw [Np.zero_add] at h
        have hr0 : TINT_DEF_00028_l1Integral μ (ofRealFun fun x => sk x * g x) = 0 := by
          simp_rw [h0_eq, zero_mul, l1Integral_ofReal_nonneg_eq μ _ (fun _ => le_rfl), ofReal_zero_rn, nnIntegral_zero_eq, toReal_zero_rn]
        linarith
      | succ k ih =>
        intro sk hsk
        obtain ⟨hprev_L1, hprev_eq⟩ := ih (by omega)
        let j0 : Fin m := ⟨k, by omega⟩
        let sk_prev : X → ℝ := fun x => ∑ j : Fin k, c ⟨j.val, by omega⟩ * TINT_DEF_00024_indicator (E ⟨j.val, by omega⟩) x
        have hsk_prev : TINT_PRO_00040_IsIntegrableSimple μ sk_prev :=
          ⟨k, fun j => c ⟨j.val, by omega⟩, fun j => E ⟨j.val, by omega⟩,
           fun j => hEm _, fun j => hμE_fin _ (hEm _), fun _ => rfl⟩
        have hlin_int := TINT_PRO_00033_linearity μ hprev_L1 (hind_L1 j0) 1 (c j0)
        have hsk_split : ∀ x, sk x = sk_prev x + c j0 * TINT_DEF_00024_indicator (E j0) x :=
          fun x => by
            dsimp only [sk, sk_prev]; rw [Fin.sum_univ_castSucc]; rfl
        have hfun_eq : (ofRealFun fun x => sk x * g x) =
            TINT_DEF_00028_l1Add (fun x => extSmul 1 (ofRealFun (fun y => sk_prev y * g y) x))
              (fun x => extSmul (c j0) (TINT_CNV_00002_mulMeasure (ofRealFun g x) (extIndicator (E j0) x))) := by
          funext x; dsimp only [ofRealFun]; rw [hsk_split x]
          by_cases hx : x ∈ E j0 <;>
            (simp [TINT_DEF_00028_l1Add, extSmul, extIndicator, TINT_DEF_00024_indicator, hx,
                  TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]; try ring)
        refine ⟨hfun_eq ▸ hlin_int.1, ?_⟩
        have hcl_eq : Quotient.mk (lpSetoid μ (.fin p hp))
            ⟨ofRealFun sk, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hsk⟩ =
            Np.add (Quotient.mk (lpSetoid μ (.fin p hp))
              ⟨ofRealFun sk_prev, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hsk_prev⟩)
              (Np.smul (c j0) (indClass (E j0) (hEm j0))) :=
          Quotient.sound (ae_of_all_rn μ fun x => by
            show ofRealFun sk x = TINT_THM_00042_lpAdd (ofRealFun sk_prev)
              (ofRealFun fun y => c j0 * TINT_PRO_00037_realRep (ofRealFun (TINT_DEF_00024_indicator (E j0))) y) x
            dsimp only [ofRealFun]; rw [hsk_split x]
            simp [ofRealFun, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, Chapter6.DominatedConvergence.extToReal])
        rw [hcl_eq, Λ.map_add, Λ.map_smul, hprev_eq, hfun_eq, hlin_int.2, one_mul]
        congr 1; congr 1
        have hv := hν_eq_g (E j0) (hEm j0)
        classical simp only [νval, dif_pos (hEm j0)] at hv
        exact hv
    have hs_eq : (fun x => ∑ j : Fin m, c ⟨j.val, j.isLt⟩ * TINT_DEF_00024_indicator (E ⟨j.val, j.isLt⟩) x) = s :=
      funext fun x => (hseq x).symm
    have := (hsum_L1 m le_rfl).2
    have heq_s : (fun x => ∑ j : Fin m, c ⟨j.val, j.isLt⟩ * TINT_DEF_00024_indicator (E ⟨j.val, j.isLt⟩) x) = s :=
      funext fun x => (hseq x).symm
    have hL : Quotient.mk (lpSetoid μ (.fin p hp))
        ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp ⟨m, c, E, hEm, fun j => hμE_fin _ (hEm j), hseq⟩⟩ =
        Quotient.mk (lpSetoid μ (.fin p hp))
        ⟨ofRealFun (fun x => ∑ j : Fin m, c ⟨j.val, j.isLt⟩ * TINT_DEF_00024_indicator (E ⟨j.val, j.isLt⟩) x),
         TINT_PRO_00040_integrableSimple_subset_Lp μ hp ⟨m, fun j => c ⟨j.val, j.isLt⟩, fun j => E ⟨j.val, j.isLt⟩,
           fun j => hEm _, fun j => hμE_fin _ (hEm _), fun _ => rfl⟩⟩ :=
      congrArg (Quotient.mk (lpSetoid μ (.fin p hp))) (Subtype.ext (congrArg ofRealFun heq_s.symm))
    rw [hL, this]; congr 1; funext x; rw [heq_s]
  -- Acotar `‖g‖_q ≤ ‖Λ‖` y mostrar `g ∈ ℒ^q(μ)`
  have hg_in_Lq : TINT_DEF_00034_InLp μ q (ofRealFun g) ∧
      (TINT_DEF_00034_lpNorm μ q (ofRealFun g)).toReal ≤ TINT_DEF_00038_opNorm Λ := by
    rcases eq_or_lt_of_le hp with rfl | hgt
    · -- `p = 1, q = ∞`
      have hq_inf : q = .infty := conj_exp_eq_one
      have hnull_n : ∀ n : ℕ, μ { x | TINT_DEF_00038_opNorm Λ + 1 / ((n : ℝ) + 1) ≤ |g x| } = 0 := fun n => by
        let ε := 1 / ((n : ℝ) + 1)
        let Eε := { x | TINT_DEF_00038_opNorm Λ + ε ≤ |g x| }
        have hEε_m : Eε ∈ M.sets := by
          have := nnMeasurable_le_set_rn (nnMeasurable_const_rn M (ofReal (TINT_DEF_00038_opNorm Λ + ε)))
            (nnMeasurable_extAbs hg_m)
          convert this using 1; ext x
          simp only [Eε, Set.mem_setOf_eq, extAbs_fin]
          rw [ofReal_of_nonneg (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity)),
              ofReal_of_nonneg (abs_nonneg _)]
          rfl
        let s : X → ℝ := fun x =>
          TINT_DEF_00024_indicator (Eε ∩ { y | 0 ≤ g y }) x + (-1) * TINT_DEF_00024_indicator (Eε ∩ { y | g y < 0 }) x
        have hpos_m : { y | 0 ≤ g y } ∈ M.sets := by
          have : { y | 0 ≤ g y } = ({ y | g y < 0 })ᶜ := by ext y; simp [not_lt]
          rw [this]; refine M.compl_mem ?_
          convert realMeasurable_mul (realMeasurable_const_rn M (-1)) hg_m 0 using 1
          ext y; change g y < 0 ↔ 0 < (-1 : ℝ) * g y; constructor <;> intro h <;> linarith
        have hneg_m : { y | g y < 0 } ∈ M.sets := by
          convert realMeasurable_mul (realMeasurable_const_rn M (-1)) hg_m 0 using 1
          ext y; change g y < 0 ↔ 0 < (-1 : ℝ) * g y; constructor <;> intro h <;> linarith
        have hs_int : TINT_PRO_00040_IsIntegrableSimple μ s :=
          ⟨2, ![1, -1], ![Eε ∩ { y | 0 ≤ g y }, Eε ∩ { y | g y < 0 }],
           fun j => by fin_cases j <;> exact M.inter_mem hEε_m (by assumption),
           fun j => hμE_fin _ (by fin_cases j <;> exact M.inter_mem hEε_m (by assumption)),
           fun x => by simp [Fin.sum_univ_two, s]⟩
        have hs_eq := hsimple_eq s hs_int
        have hprod_eq : (fun x => s x * g x) = fun x => |g x| * TINT_DEF_00024_indicator Eε x := funext fun x => by
          by_cases hx : x ∈ Eε
          · by_cases hgx : 0 ≤ g x
            · simp [s, TINT_DEF_00024_indicator, hx, hgx, show ¬ g x < 0 by linarith, abs_of_nonneg hgx]
            · simp [s, TINT_DEF_00024_indicator, hx, hgx, lt_of_not_ge hgx, abs_of_neg (lt_of_not_ge hgx)]
          · simp [s, TINT_DEF_00024_indicator, hx]
        have hnorm_s : Np.norm (Quotient.mk (lpSetoid μ (.fin 1 le_rfl))
            ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ le_rfl hs_int⟩) = (μ Eε).toReal := by
          have habs_s : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun s x)) 1 one_pos) =
              TINT_DEF_00024_nnIndicator Eε := funext fun x => by
            dsimp only [ofRealFun]; rw [extAbs_fin, nnPow_one_right]
            by_cases hx : x ∈ Eε
            · by_cases hgx : 0 ≤ g x
              · simp [s, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, hgx, show ¬ g x < 0 by linarith, one_def]
              · simp [s, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, hgx, lt_of_not_ge hgx, one_def]
            · simp [s, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, zero_def]
          change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / 1) (by norm_num)).toReal = _
          rw [habs_s, nnIntegral_indicator_eq μ hEε_m]
          cases μ Eε with
          | posInf => rfl
          | finite r hr =>
            change TINT_LEM_00011_rpow r (1 / 1) = r
            rw [div_one]; exact rpow_one_right_c8 hr
        have hlow : (TINT_DEF_00038_opNorm Λ + ε) * (μ Eε).toReal ≤
            TINT_DEF_00028_l1Integral μ (ofRealFun fun x => s x * g x) := by
          rw [hprod_eq, l1Integral_ofReal_nonneg_eq μ _ (fun x => mul_nonneg (abs_nonneg _) (indicator_nonneg Eε x))]
          have hle := (TINT_PRO_00032_mono_homog_null μ
            (fun x => ofReal (TINT_DEF_00038_opNorm Λ + ε) * TINT_DEF_00024_nnIndicator Eε x)
            (fun x => ofReal (|g x| * TINT_DEF_00024_indicator Eε x))).1 fun x => by
            by_cases hx : x ∈ Eε
            · simp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, if_pos hx, mul_one]
              exact ofReal_mono_rn hx
            · simp [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, hx]
          rw [(TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator Eε) (TINT_DEF_00024_nnIndicator Eε)).2.2.1 _ (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity)),
              nnIntegral_indicator_eq μ hEε_m] at hle
          have hfin_r : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (|g x| * TINT_DEF_00024_indicator Eε x)) < posInf :=
            lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ
              (fun x => ofReal (|g x| * TINT_DEF_00024_indicator Eε x))
              (fun x => extAbs (ofRealFun g x))).1 fun x => by
              by_cases hx : x ∈ Eε <;> simp [TINT_DEF_00024_indicator, hx, ofRealFun])
              ((TINT_DEF_00028_l1Integrable_iff_abs μ _).mp hg_L1).2
          have := toReal_le_toReal hfin_r hle
          obtain ⟨rE, hrE0, hrE⟩ := (lt_posInf_iff_exists_finite _).mp (hμE_fin Eε hEε_m)
          rw [hrE, ofReal_of_nonneg (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity))] at this
          have htr : (TINT_DEF_00038_opNorm Λ + ε) * rE ≤
              (TINT_DEF_00026_nnIntegral μ fun x => ofReal (|g x| * TINT_DEF_00024_indicator Eε x)).toReal := this
          rw [hrE]; exact htr
        have hup := le_trans (le_abs_self _) (TINT_DEF_00038_opNorm_bound Λ
          (Quotient.mk (lpSetoid μ (.fin 1 le_rfl))
            ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ le_rfl hs_int⟩))
        rw [hs_eq, hnorm_s] at hup
        obtain ⟨rE, hrE0, hrE⟩ := (lt_posInf_iff_exists_finite _).mp (hμE_fin Eε hEε_m)
        rw [hrE] at hlow hup ⊢
        dsimp only [TINT_DEF_00015_NNExtReal.toReal] at hlow hup
        exact ext_finite (by nlinarith [show (0 : ℝ) < ε by positivity, hrE0])
      have hae_bd : TINT_DEF_00027_AlmostEverywhere μ
          (fun x => extAbs (ofRealFun g x) ≤ finite (TINT_DEF_00038_opNorm Λ) (TINT_DEF_00038_opNorm_nonneg Λ)) := by
        let Zn : ℕ → Set X := fun n => { x | TINT_DEF_00038_opNorm Λ + 1 / ((n : ℝ) + 1) ≤ |g x| }
        have hZn_m : ∀ n, Zn n ∈ M.sets := fun n => by
          convert nnMeasurable_le_set_rn (nnMeasurable_const_rn M (ofReal (TINT_DEF_00038_opNorm Λ + 1 / ((n : ℝ) + 1))))
            (nnMeasurable_extAbs hg_m) using 1; ext x
          simp only [Zn, Set.mem_setOf_eq, extAbs_fin]
          rw [ofReal_of_nonneg (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity)),
              ofReal_of_nonneg (abs_nonneg _)]
          rfl
        refine ⟨⋃ n, Zn n, M.iUnion_mem Zn hZn_m, measure_null_iUnion_rn μ Zn hZn_m hnull_n, fun x hx => ?_⟩
        dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
        show |g x| ≤ TINT_DEF_00038_opNorm Λ
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (|g x| - TINT_DEF_00038_opNorm Λ))
        refine hx (Set.mem_iUnion.mpr ⟨n, ?_⟩)
        have : 1 / ((n : ℝ) + 1) < |g x| - TINT_DEF_00038_opNorm Λ := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < |g x| - TINT_DEF_00038_opNorm Λ)).mp hn]
        show TINT_DEF_00038_opNorm Λ + 1 / ((n : ℝ) + 1) ≤ |g x|
        linarith
      have hsup_le := TINT_PRO_00037_essSup_le_of_ae_bound μ hg_m (TINT_DEF_00038_opNorm_nonneg Λ) hae_bd
      have hmatch : ∀ (r : TINT_DEF_00034_Exponent) (_ : r = .infty),
          TINT_DEF_00034_lpNorm μ r (ofRealFun g) = TINT_DEF_00034_essSup μ (ofRealFun g) := by
        rintro _ rfl; rfl
      rw [hmatch q hq_inf]
      exact ⟨⟨hg_m, hmatch q hq_inf ▸ lt_of_le_of_lt hsup_le (finite_lt_posInf _ _)⟩,
             toReal_le_toReal (finite_lt_posInf _ _) hsup_le⟩
    · -- `1 < p < ∞`, `1 < q' < ∞`: truncación `φ_k = sgn(g) · |g|^{q'-1} · 1_{{|g| ≤ k}}`
      let q' := p / (p - 1)
      have hq'_gt1 : 1 < q' := by dsimp [q']; rw [lt_div_iff₀ (by linarith : 0 < p - 1)]; linarith
      have hq'_pos : 0 < q' := by linarith
      have hqm1_pos : 0 < q' - 1 := by linarith
      have hq_eq : q = .fin q' (le_of_lt hq'_gt1) := conj_exp_eq_of_gt_one hgt
      have hpqm1 : (q' - 1) * p = q' := by dsimp [q']; field_simp [show p - 1 ≠ 0 by linarith]; ring
      have hconj : 1 / q' + 1 / p = 1 := by dsimp [q']; field_simp [ne_of_gt hp0, show p - 1 ≠ 0 by linarith]; ring
      have hBk_bd : ∀ k : ℕ,
          let Bk := { x | |g x| ≤ (k : ℝ) + 1 }
          TINT_DEF_00026_nnIntegralOn μ Bk (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) ≤
            ofReal (TINT_LEM_00011_rpow (TINT_DEF_00038_opNorm Λ) q') := fun k => by
        let Bk := { x | |g x| ≤ (k : ℝ) + 1 }
        have hBk_m : Bk ∈ M.sets := by
          convert nnMeasurable_le_set_rn (nnMeasurable_extAbs hg_m) (nnMeasurable_const_rn M (ofReal ((k : ℝ) + 1))) using 1
          ext x; simp only [Bk, Set.mem_setOf_eq, extAbs_fin,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]; rfl
        let φ : X → ℝ := fun x =>
          (if 0 < g x then 1 else if g x < 0 then -1 else 0) *
          TINT_LEM_00011_rpow |g x| (q' - 1) * TINT_DEF_00024_indicator Bk x
        have hφ_m : TINT_DEF_00023_RealMeasurable M φ :=
          realMeasurable_mul (realMeasurable_mul (realMeasurable_sign_rn hg_m) (realMeasurable_rpow_abs_c11 hg_m hqm1_pos))
            (realMeasurable_indicator hBk_m)
        have hφ_bd : ∀ x, |φ x| ≤ TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1) := fun x => by
          by_cases hx : x ∈ Bk
          · dsimp [φ]; rw [TINT_DEF_00024_indicator, if_pos hx, mul_one, abs_mul, abs_of_nonneg (rpow_nonneg_c8 _ _)]
            have h1 : |if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0| ≤ 1 := by split_ifs <;> norm_num
            nlinarith [rpow_mono_c8 (abs_nonneg _) (by positivity) hqm1_pos hx, rpow_nonneg_c8 |g x| (q' - 1)]
          · simp [φ, TINT_DEF_00024_indicator, hx, rpow_nonneg_c8]
        have hφ_in_Lp : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun φ) := ⟨hφ_m, by
          refine (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr ?_
          refine lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ (fun _ => ofReal (TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1)) p))).1 fun x => by
            dsimp only [ofRealFun]; rw [extAbs_fin]
            change TINT_DEF_00034_nnPow (ofReal |φ x|) p hp0 ≤ ofReal (TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1)) p)
            rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]
            exact rpow_mono_c8 (abs_nonneg _) (rpow_nonneg_c8 _ _) hp0 (hφ_bd x)) ?_
          have h1on : TINT_DEF_00026_nnIntegral μ (fun _ => ofReal (TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1)) p)) =
              ofReal (TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1)) p) * μ Set.univ := by
            let Ck := TINT_LEM_00011_rpow (TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1)) p
            have hck_eq : (fun _ : X => ofReal Ck) = fun _ => ofReal Ck * 1 := funext fun _ => (mul_one _).symm
            change TINT_DEF_00026_nnIntegral μ (fun _ => ofReal Ck) = ofReal Ck * μ Set.univ
            rw [hck_eq, (TINT_PRO_00032_mono_homog_null μ (fun _ => 1) (fun _ => 1)).2.2.1 Ck (rpow_nonneg_c8 _ _),
                ← nnIntegralOn_univ, nnIntegralOn_const_one μ M.univ_mem]
          rw [h1on]; obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp hμ
          rw [hr, ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; exact finite_lt_posInf _ _⟩
        -- Aproximar `φ` por simples integrables `(s_j)` con `|s_j| ≤ |φ|` y `‖[s_j] - [φ]‖_p → 0`
        obtain ⟨sj, hsj_int, hsj_le, hsj_lim, hsj_conv⟩ := TINT_PRO_00040_simple_approx_Lp μ hp hφ_in_Lp
        have hΛ_eq_φ : Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun φ, hφ_in_Lp⟩) =
            TINT_DEF_00028_l1Integral μ (ofRealFun fun x => φ x * g x) := by
          have hΛ_t : Tendsto (fun j => Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp))
              ⟨ofRealFun (sj j), TINT_PRO_00040_integrableSimple_subset_Lp μ hp (hsj_int j)⟩))
              atTop (nhds (Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun φ, hφ_in_Lp⟩))) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsj_conv) (ε / (TINT_DEF_00038_opNorm Λ + 1))
              (div_pos hε (by linarith [TINT_DEF_00038_opNorm_nonneg Λ]))
            refine ⟨J, fun j hj => ?_⟩
            rw [Real.dist_eq]
            let uS := Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (sj j), TINT_PRO_00040_integrableSimple_subset_Lp μ hp (hsj_int j)⟩
            let uΦ := Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun φ, hφ_in_Lp⟩
            have hdiff := TINT_DEF_00038_opNorm_bound Λ (Np.add uS (Np.neg uΦ))
            have hmap : Λ.toFun (Np.add uS (Np.neg uΦ)) = Λ.toFun uS - Λ.toFun uΦ := by
              rw [Λ.map_add, normed_neg_eq_neg_one Np, Λ.map_smul]; ring
            rw [hmap] at hdiff
            have hn_eq : Np.norm (Np.add uS (Np.neg uΦ)) =
                (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fun x => sj j x - φ x)).toReal :=
              lpQuot_sub_norm_eq μ (.fin p hp) (sj j) φ _ hφ_in_Lp
            rw [hn_eq] at hdiff
            have hdj := hJ j hj; rw [Real.dist_eq, sub_zero, abs_of_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _)] at hdj
            have hop : 0 < TINT_DEF_00038_opNorm Λ + 1 := by linarith [TINT_DEF_00038_opNorm_nonneg Λ]
            have hmul : (TINT_DEF_00038_opNorm Λ + 1) * (TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fun x => sj j x - φ x)).toReal < ε := by
              rw [← mul_div_cancel₀ ε (ne_of_gt hop)]; exact mul_lt_mul_of_pos_left hdj hop
            exact lt_of_le_of_lt (le_trans hdiff (mul_le_mul_of_nonneg_right
              (show TINT_DEF_00038_opNorm Λ ≤ TINT_DEF_00038_opNorm Λ + 1 by linarith)
              (TINT_DEF_00015_NNExtReal.toReal_nonneg _))) hmul
          have hI_t : Tendsto (fun j => TINT_DEF_00028_l1Integral μ (ofRealFun fun x => sj j x * g x))
              atTop (nhds (TINT_DEF_00028_l1Integral μ (ofRealFun fun x => φ x * g x))) := by
            let B := TINT_LEM_00011_rpow ((k : ℝ) + 1) (q' - 1)
            have hdom_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (B * |g x|)) := by
              rw [show (fun x => ofReal (B * |g x|)) = fun x => ofReal B * extAbs (ofRealFun g x) from funext fun x => by
                dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _),
                    ofReal_of_nonneg (mul_nonneg (rpow_nonneg_c8 _ _) (abs_nonneg _))]; rfl]
              exact nnMeasurable_mul (nnMeasurable_const_rn _ _) (nnMeasurable_extAbs hg_m)
            have hdom_fin : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (B * |g x|)) < posInf := by
              rw [show (fun x => ofReal (B * |g x|)) = fun x => ofReal B * extAbs (ofRealFun g x) from funext fun x => by
                dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _),
                    ofReal_of_nonneg (mul_nonneg (rpow_nonneg_c8 _ _) (abs_nonneg _))]; rfl,
                  (TINT_PRO_00032_mono_homog_null μ (fun x => extAbs (ofRealFun g x)) (fun x => extAbs (ofRealFun g x))).2.2.1 B (rpow_nonneg_c8 _ _)]
              obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp ((TINT_DEF_00028_l1Integrable_iff_abs μ _).mp hg_L1).2
              rw [hr1, ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; exact finite_lt_posInf _ _
            have hdct := TINT_THM_00031_dominated_convergence_real μ
              (fun j x => sj j x * g x) (fun x => φ x * g x) (fun x => ofReal (B * |g x|))
              (fun j => realMeasurable_mul (by
                obtain ⟨m', c', E', hEm', _, hsq⟩ := hsj_int j
                have hrew : sj j = fun x => ∑ i : Fin m', c' i * TINT_DEF_00024_indicator (E' i) x := funext hsq
                rw [hrew]; clear hrew hsq
                induction m' with
                | zero => simp [realMeasurable_const_rn]
                | succ m' ihm =>
                  have : (fun x => ∑ i : Fin (m' + 1), c' i * TINT_DEF_00024_indicator (E' i) x) =
                      fun x => (∑ i : Fin m', c' i.castSucc * TINT_DEF_00024_indicator (E' i.castSucc) x) +
                        c' (Fin.last m') * TINT_DEF_00024_indicator (E' (Fin.last m')) x :=
                    funext fun x => Fin.sum_univ_castSucc _
                  rw [this]
                  exact realMeasurable_add (ihm (fun i => c' i.castSucc) (fun i => E' i.castSucc) (fun i => hEm' _) (fun i => hμE_fin _ (hEm' _)))
                    (realMeasurable_smul (realMeasurable_indicator (hEm' _)) _)) hg_m)
              (realMeasurable_mul hφ_m hg_m)
              hdom_m hdom_fin
              (ae_of_all_rn μ fun x => (hsj_lim x).mul_const (g x))
              (fun j => ae_of_all_rn μ fun x => ofReal_mono_rn (by
                rw [abs_mul]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                have hle_sj : |sj j x| ≤ |φ x| := by
                  have h := hsj_le j x; dsimp only [ofRealFun] at h
                  rwa [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _)] at h
                exact le_trans hle_sj (hφ_bd x)))
            exact hdct.2.2.2
          have hI_t' : Tendsto (fun j => Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp))
              ⟨ofRealFun (sj j), TINT_PRO_00040_integrableSimple_subset_Lp μ hp (hsj_int j)⟩))
              atTop (nhds (TINT_DEF_00028_l1Integral μ (ofRealFun fun x => φ x * g x))) := by
            simpa only [fun j => hsimple_eq (sj j) (hsj_int j)] using hI_t
          exact tendsto_nhds_unique hΛ_t hI_t'
        have hprod_eq : (fun x => φ x * g x) = fun x => TINT_LEM_00011_rpow |g x| q' * TINT_DEF_00024_indicator Bk x :=
          funext fun x => by
            by_cases hx : x ∈ Bk
            · simp only [φ, TINT_DEF_00024_indicator, if_pos hx, mul_one]
              have hsgn_g : (if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0) * g x = |g x| := by
                split_ifs with h1 h2
                · rw [one_mul, abs_of_pos h1]
                · rw [neg_one_mul, abs_of_neg h2]
                · have h0 : g x = 0 := by linarith
                  rw [h0, zero_mul, abs_zero]
              calc (if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0) * TINT_LEM_00011_rpow |g x| (q' - 1) * g x
                  = TINT_LEM_00011_rpow |g x| (q' - 1) * ((if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0) * g x) := by ring
                _ = TINT_LEM_00011_rpow |g x| (q' - 1) * |g x| := by rw [hsgn_g]
                _ = TINT_LEM_00011_rpow |g x| q' := by
                    by_cases h0 : g x = 0
                    · rw [h0, abs_zero, mul_zero]; unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
                    · have hap : 0 < |g x| := abs_pos.mpr h0
                      conv_lhs => arg 2; rw [← rpow_one_right_c8 (le_of_lt hap)]
                      rw [← rpow_add_c8 hap (q' - 1) 1, show q' - 1 + 1 = q' by ring]
            · simp [φ, TINT_DEF_00024_indicator, hx]
        have hφp_eq : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun φ x)) p hp0) =
            fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator Bk x :=
          funext fun x => by
            by_cases hx : x ∈ Bk
            · simp only [φ, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one,
                ofRealFun, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
              apply ext_finite
              show TINT_LEM_00011_rpow |(if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0) * TINT_LEM_00011_rpow |g x| (q' - 1)| p =
                TINT_LEM_00011_rpow |g x| q'
              rw [abs_mul, abs_of_nonneg (rpow_nonneg_c8 _ _)]
              have habs_eq : |if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0| * TINT_LEM_00011_rpow |g x| (q' - 1) =
                  TINT_LEM_00011_rpow |g x| (q' - 1) := by
                split_ifs with h1 h2
                · simp
                · simp
                · have h0 : g x = 0 := by linarith
                  rw [h0, abs_zero, show TINT_LEM_00011_rpow 0 (q' - 1) = 0 by
                    unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)], mul_zero]
              rw [habs_eq, rpow_mul_c8 (abs_nonneg _) hqm1_pos hp0, hpqm1]
            · simp [φ, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, ofRealFun]
              exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
        set Ik := TINT_DEF_00026_nnIntegralOn μ Bk (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos)
        have hIk_fin : Ik < posInf := by
          have h := hφ_in_Lp.2
          change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf at h
          rw [hφp_eq] at h; exact (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp h
        obtain ⟨rk, hrk, hrke⟩ := (lt_posInf_iff_exists_finite _).mp hIk_fin
        have hval_Ik : TINT_DEF_00028_l1Integral μ (ofRealFun fun x => φ x * g x) = rk := by
          rw [hprod_eq, l1Integral_ofReal_nonneg_eq μ _ (fun x => mul_nonneg (rpow_nonneg_c8 _ _) (indicator_nonneg Bk x))]
          have heq_nn : (fun x => ofReal (TINT_LEM_00011_rpow |g x| q' * TINT_DEF_00024_indicator Bk x)) =
              fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator Bk x :=
            funext fun x => by
              by_cases hx : x ∈ Bk
              · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, ofRealFun,
                      ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
              · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]; rfl
          rw [heq_nn]; change Ik.toReal = rk; rw [hrke]; rfl
        have hbd := le_trans (le_abs_self _) (TINT_DEF_00038_opNorm_bound Λ
          (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun φ, hφ_in_Lp⟩))
        rw [hΛ_eq_φ, hval_Ik] at hbd
        have hφ_norm : Np.norm (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun φ, hφ_in_Lp⟩) =
            TINT_LEM_00011_rpow rk (1 / p) := by
          change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)).toReal = _
          rw [hφp_eq, show (TINT_DEF_00026_nnIntegral μ fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator Bk x) = Ik from rfl, hrke]; rfl
        rw [hφ_norm] at hbd
        have hrk_q : TINT_LEM_00011_rpow rk (1 / q') ≤ TINT_DEF_00038_opNorm Λ := by
          by_cases h0 : rk = 0
          · rw [h0, show TINT_LEM_00011_rpow 0 (1 / q') = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]]
            exact TINT_DEF_00038_opNorm_nonneg Λ
          · have hpos : 0 < rk := lt_of_le_of_ne hrk (Ne.symm h0)
            have hp_eq : TINT_LEM_00011_rpow rk (1 / q') * TINT_LEM_00011_rpow rk (1 / p) = rk := by
              rw [← rpow_add_c8 hpos, hconj, rpow_one_right_c8 hrk]
            nlinarith [rpow_pos_c8 hpos (1 / p)]
        change Ik ≤ ofReal (TINT_LEM_00011_rpow (TINT_DEF_00038_opNorm Λ) q')
        rw [hrke, ofReal_of_nonneg (rpow_nonneg_c8 _ _)]
        have h := rpow_mono_c8 (rpow_nonneg_c8 rk (1 / q')) (TINT_DEF_00038_opNorm_nonneg Λ) hq'_pos hrk_q
        rwa [rpow_mul_c8 hrk (div_pos one_pos hq'_pos) hq'_pos, one_div_mul_cancel (ne_of_gt hq'_pos), rpow_one_right_c8 hrk] at h
      -- Tomar `k → ∞` por convergencia monótona!
      let Bk : ℕ → Set X := fun k => { x | |g x| ≤ (k : ℝ) + 1 }
      have hBk_m : ∀ k, Bk k ∈ M.sets := fun k => by
        convert nnMeasurable_le_set_rn (nnMeasurable_extAbs hg_m) (nnMeasurable_const_rn M (ofReal ((k : ℝ) + 1))) using 1
        ext x; simp only [Bk, Set.mem_setOf_eq, extAbs_fin,
          ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]; rfl
      have hq_m : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) := by
        rw [show (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) =
            fun x => ofReal (TINT_LEM_00011_rpow |g x| q') from funext fun x => by
          dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl]
        exact nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hg_m hq'_pos) |> fun hm => by
          convert hm using 1; funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
      have hmct := TINT_THM_00029_monotone_convergence μ
        (fun k x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (Bk k) x)
        (fun k => nnMeasurable_mul hq_m (nnMeasurable_nnIndicator (hBk_m k)))
        (fun k x => TINT_DEF_00015_NNExtReal.mul_le_mul' (le_refl _) (show TINT_DEF_00024_nnIndicator (Bk k) x ≤ TINT_DEF_00024_nnIndicator (Bk (k + 1)) x by
          by_cases hx : x ∈ Bk k
          · have hx1 : x ∈ Bk (k + 1) := by dsimp [Bk] at hx ⊢; push_cast; linarith
            simp only [TINT_DEF_00024_nnIndicator, if_pos hx, if_pos hx1]; exact le_rfl
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx]; exact zero_le _))
      have hsup_q : nnSeqSup (fun k x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (Bk k) x) =
          fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos := funext fun x => by
        obtain ⟨k0, hk0⟩ := exists_nat_ge |g x|
        have hx0 : x ∈ Bk k0 := by dsimp [Bk]; linarith
        refine le_antisymm (nnSup_le fun _ ⟨k, hk⟩ => hk ▸ by
          by_cases hx : x ∈ Bk k
          · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]; exact le_rfl
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]; exact zero_le _) ?_
        have h1 : TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (Bk k0) x =
            TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos := by simp [TINT_DEF_00024_nnIndicator, hx0]
        rw [← h1]; exact le_nnSup ⟨k0, rfl⟩
      rw [hsup_q] at hmct
      have hI_le : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) ≤
          ofReal (TINT_LEM_00011_rpow (TINT_DEF_00038_opNorm Λ) q') := by
        rw [hmct.2]; exact nnSup_le fun _ ⟨k, hk⟩ => hk ▸ hBk_bd k
      have hI_fin : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) < posInf :=
        lt_of_le_of_lt hI_le (by rw [ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; exact finite_lt_posInf _ _)
      have hmatch : ∀ (r : TINT_DEF_00034_Exponent) (_ : r = .fin q' (le_of_lt hq'_gt1)),
          TINT_DEF_00034_lpNorm μ r (ofRealFun g) =
            TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos)) (1 / q') (div_pos one_pos hq'_pos) := by
        rintro _ rfl; rfl
      refine ⟨⟨hg_m, (hmatch q hq_eq) ▸ (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mpr hI_fin⟩, ?_⟩
      rw [hmatch q hq_eq]
      obtain ⟨rI, hrI, hrIe⟩ := (lt_posInf_iff_exists_finite _).mp hI_fin
      rw [hrIe, ofReal_of_nonneg (rpow_nonneg_c8 _ _)] at hI_le
      have h := rpow_mono_c8 hrI (rpow_nonneg_c8 _ _) (div_pos one_pos hq'_pos) hI_le
      rw [rpow_mul_c8 (TINT_DEF_00038_opNorm_nonneg Λ) hq'_pos (div_pos one_pos hq'_pos),
          mul_one_div_cancel (ne_of_gt hq'_pos), rpow_one_right_c8 (TINT_DEF_00038_opNorm_nonneg Λ)] at h
      change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / q') (div_pos one_pos hq'_pos)).toReal ≤ TINT_DEF_00038_opNorm Λ
      rw [hrIe]; exact h
  -- Por densidad de `𝒮_int(μ)` en `L^p(μ)`, `Φ([g]) = Λ`
  let G : TINT_DEF_00035_LpQuotient μ q := Quotient.mk (lpSetoid μ q) ⟨ofRealFun g, hg_in_Lq.1⟩
  refine ⟨G, functional_ext fun F => ?_, hg_in_Lq.2⟩
  by_contra hne
  have hε : 0 < |(TINT_PRO_00042_dualPairing μ (.fin p hp) G).toFun F - Λ.toFun F| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  let C := TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin p hp) G) + TINT_DEF_00038_opNorm Λ + 1
  have hC_pos : 0 < C := by
    dsimp [C]; linarith [TINT_DEF_00038_opNorm_nonneg (TINT_PRO_00042_dualPairing μ (.fin p hp) G),
                         TINT_DEF_00038_opNorm_nonneg Λ]
  obtain ⟨Fs, ⟨s, hs, rfl⟩, hdist⟩ := TINT_PRO_00040_simple_dense_Lp μ hp F
    (|(TINT_PRO_00042_dualPairing μ (.fin p hp) G).toFun F - Λ.toFun F| / C) (div_pos hε hC_pos)
  have hmatch_s : (TINT_PRO_00042_dualPairing μ (.fin p hp) G).toFun
      (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hs⟩) =
      Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hs⟩) := by
    rw [dualPairing_eval_mk, hsimple_eq s hs]; rfl
  let ΦG := TINT_PRO_00042_dualPairing μ (.fin p hp) G
  let uS := Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun s, TINT_PRO_00040_integrableSimple_subset_Lp μ hp hs⟩
  have hsub_eq : ΦG.toFun F - Λ.toFun F =
      ΦG.toFun (Np.add F (Np.neg uS)) - Λ.toFun (Np.add F (Np.neg uS)) := by
    rw [ΦG.map_add, Λ.map_add, normed_neg_eq_neg_one Np, ΦG.map_smul, Λ.map_smul, hmatch_s]; ring
  have hb1 := TINT_DEF_00038_opNorm_bound ΦG (Np.add F (Np.neg uS))
  have hb2 := TINT_DEF_00038_opNorm_bound Λ (Np.add F (Np.neg uS))
  have htri : |ΦG.toFun F - Λ.toFun F| ≤ (TINT_DEF_00038_opNorm ΦG + TINT_DEF_00038_opNorm Λ) * Np.norm (Np.add F (Np.neg uS)) := by
    rw [hsub_eq, add_mul]; exact le_trans (abs_sub _ _) (add_le_add hb1 hb2)
  have hnorm_sym : Np.norm (Np.add F (Np.neg uS)) = Np.norm (Np.add uS (Np.neg F)) := by
    have : Np.neg (Np.add F (Np.neg uS)) = Np.add uS (Np.neg F) := by
      rw [normed_neg_eq_neg_one Np, Np.smul_add, normed_neg_eq_neg_one Np uS,
          ← Np.mul_smul, show (-1 : ℝ) * (-1) = 1 by norm_num, Np.one_smul, Np.add_comm,
          ← normed_neg_eq_neg_one Np F]
    rw [← this, normed_neg_eq_neg_one Np (Np.add F (Np.neg uS)), Np.norm_smul]; norm_num
  rw [hnorm_sym] at htri
  have hlt_C : (TINT_DEF_00038_opNorm ΦG + TINT_DEF_00038_opNorm Λ) * Np.norm (Np.add uS (Np.neg F)) <
      C * (|ΦG.toFun F - Λ.toFun F| / C) := by
    have h1 := mul_lt_mul_of_pos_left hdist hC_pos
    have h2 : (TINT_DEF_00038_opNorm ΦG + TINT_DEF_00038_opNorm Λ) * Np.norm (Np.add uS (Np.neg F)) ≤
        C * Np.norm (Np.add uS (Np.neg F)) :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Np.norm_nonneg _)
    have h3 : Np.norm (Np.add F (Np.neg uS)) = Np.norm (Np.add uS (Np.neg F)) := hnorm_sym
    rw [h3] at h1; linarith
  rw [mul_div_cancel₀ _ (ne_of_gt hC_pos)] at hlt_C
  linarith

/-- Restricción de un funcional lineal acotado en `L^p(μ)` al espacio `L^p(μ|_Y)` vía
extensión por cero fuera de `Y`. -/
private noncomputable def restrictFunctional {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {Y : Set X} (hY : Y ∈ M.sets)
    {p : ℝ} (hp : 1 ≤ p)
    (Λ : TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))) :
    TINT_DEF_00038_BoundedLinearFunctional
      (TINT_PRO_00038_lpQuot_normedSpace (restrictMeasure μ Y hY) (.fin p hp)) := by
  have hp0 : 0 < p := by linarith
  let μY := restrictMeasure μ Y hY
  have hext_in : ∀ (f : X → TINT_DEF_00015_ExtReal), TINT_DEF_00034_InLp μY (.fin p hp) f →
      TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x) ∧
      TINT_DEF_00034_lpNorm μ (.fin p hp) (ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x) =
        TINT_DEF_00034_lpNorm μY (.fin p hp) f := fun f hf => by
    have hrf := TINT_PRO_00037_finite_ae_and_realRep μY hf
    have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f y * TINT_DEF_00024_indicator Y y) x)) p hp0) =
        fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0 * TINT_DEF_00024_nnIndicator Y x :=
      funext fun x => by
        by_cases hx : x ∈ Y
        · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
        · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
          exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
    have hnorm_eq : TINT_DEF_00034_lpNorm μ (.fin p hp)
        (ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x) =
        TINT_DEF_00034_lpNorm μY (.fin p hp) f := by
      have hm_pow : TINT_DEF_00023_NNMeasurable M
          (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0) := by
        have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0) =
            fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f x| p) := funext fun x => by
          dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
        rw [hrew]
        convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
        funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
      change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) =
        TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μY _) (1 / p) (div_pos one_pos hp0)
      congr 1; rw [hpt]
      change TINT_DEF_00026_nnIntegralOn μ Y _ = TINT_DEF_00026_nnIntegral μY _
      rw [← nnIntegral_restrictMeasure μ hY hm_pow]
      exact (TINT_PRO_00032_ae_invariance μY).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])
    exact ⟨⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator hY), hnorm_eq ▸ hf.2⟩, hnorm_eq⟩
  let extCls : TINT_DEF_00035_LpQuotient μY (.fin p hp) → TINT_DEF_00035_LpQuotient μ (.fin p hp) :=
    Quotient.lift (fun f => Quotient.mk (lpSetoid μ (.fin p hp))
      ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator Y x, (hext_in f.1 f.2).1⟩)
      fun f1 f2 hrel => Quotient.sound (by
        obtain ⟨Z, hZ, h0, hPZ⟩ := hrel
        refine ⟨Z ∩ Y, M.inter_mem hZ hY, h0, fun x hx => ?_⟩
        by_cases hxY : x ∈ Y
        · have hxZ : x ∉ Z := fun hz => hx ⟨hz, hxY⟩
          simp [ofRealFun, TINT_DEF_00024_indicator, hxY, TINT_PRO_00037_realRep, hPZ x hxZ]
        · simp [ofRealFun, TINT_DEF_00024_indicator, hxY])
  exact {
    toFun := fun F => Λ.toFun (extCls F)
    map_add := fun F1 F2 => by
      induction F1 using Quotient.inductionOn with | h f1 =>
      induction F2 using Quotient.inductionOn with | h f2 =>
      have h : extCls ((TINT_PRO_00038_lpQuot_normedSpace μY (.fin p hp)).add
          (Quotient.mk (lpSetoid μY (.fin p hp)) f1) (Quotient.mk (lpSetoid μY (.fin p hp)) f2)) =
          (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)).add
            (extCls (Quotient.mk (lpSetoid μY (.fin p hp)) f1))
            (extCls (Quotient.mk (lpSetoid μY (.fin p hp)) f2)) :=
        Quotient.sound (ae_of_all_rn μ fun x => by
          show ofRealFun (fun y => TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f1.1 f2.1) y * TINT_DEF_00024_indicator Y y) x =
            TINT_THM_00042_lpAdd (ofRealFun fun y => TINT_PRO_00037_realRep f1.1 y * TINT_DEF_00024_indicator Y y)
              (ofRealFun fun y => TINT_PRO_00037_realRep f2.1 y * TINT_DEF_00024_indicator Y y) x
          by_cases hx : x ∈ Y <;> simp [ofRealFun, TINT_DEF_00024_indicator, hx, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, Chapter6.DominatedConvergence.extToReal])
      rw [h, Λ.map_add]
    map_smul := fun a F => by
      induction F using Quotient.inductionOn with | h f =>
      have h : extCls ((TINT_PRO_00038_lpQuot_normedSpace μY (.fin p hp)).smul a
          (Quotient.mk (lpSetoid μY (.fin p hp)) f)) =
          (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)).smul a
            (extCls (Quotient.mk (lpSetoid μY (.fin p hp)) f)) :=
        Quotient.sound (ae_of_all_rn μ fun x => by
          show ofRealFun (fun y => TINT_PRO_00037_realRep (ofRealFun fun z => a * TINT_PRO_00037_realRep f.1 z) y * TINT_DEF_00024_indicator Y y) x =
            ofRealFun (fun y => a * TINT_PRO_00037_realRep (ofRealFun fun z => TINT_PRO_00037_realRep f.1 z * TINT_DEF_00024_indicator Y z) y) x
          by_cases hx : x ∈ Y <;> simp [ofRealFun, TINT_DEF_00024_indicator, hx, TINT_PRO_00037_realRep, Chapter6.DominatedConvergence.extToReal])
      rw [h, Λ.map_smul]
    bounded := ⟨TINT_DEF_00038_opNorm Λ, TINT_DEF_00038_opNorm_nonneg Λ, fun F => by
      induction F using Quotient.inductionOn with | h f =>
      have h := TINT_DEF_00038_opNorm_bound Λ (extCls (Quotient.mk (lpSetoid μY (.fin p hp)) f))
      have hn : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)).norm
          (extCls (Quotient.mk (lpSetoid μY (.fin p hp)) f)) =
          (TINT_PRO_00038_lpQuot_normedSpace μY (.fin p hp)).norm
          (Quotient.mk (lpSetoid μY (.fin p hp)) f) :=
        congrArg TINT_DEF_00015_NNExtReal.toReal (hext_in f.1 f.2).2
      rwa [hn] at h⟩
  }

/-- Cota universal `‖Λ|_Y‖ ≤ ‖Λ‖` para `restrictFunctional`. -/
private lemma restrictFunctional_opNorm_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {Y : Set X} (hY : Y ∈ M.sets) {p : ℝ} (hp : 1 ≤ p)
    (Λ : TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))) :
    TINT_DEF_00038_opNorm (restrictFunctional μ hY hp Λ) ≤ TINT_DEF_00038_opNorm Λ := by
  have hp0 : 0 < p := by linarith
  refine TINT_DEF_00038_opNorm_le _ (TINT_DEF_00038_opNorm_nonneg Λ) fun F => ?_
  induction F using Quotient.inductionOn with | h f =>
  let μY := restrictMeasure μ Y hY
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μY f.2
  have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator Y y) x)) p hp0) =
      fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 * TINT_DEF_00024_nnIndicator Y x :=
    funext fun x => by
      by_cases hx : x ∈ Y
      · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
      · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
        rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
  have hm_p : TINT_DEF_00023_NNMeasurable M
      (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) := by
    have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) =
        fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| p) := funext fun x => by
      dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
    rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
    funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
  have hnorm_eq : TINT_DEF_00034_lpNorm μ (.fin p hp)
      (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator Y x) =
      TINT_DEF_00034_lpNorm μY (.fin p hp) f.1 := by
    change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) =
      TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μY _) (1 / p) (div_pos one_pos hp0)
    rw [hpt]; congr 1
    change TINT_DEF_00026_nnIntegralOn μ Y _ = _
    rw [← nnIntegral_restrictMeasure μ hY hm_p]
    exact (TINT_PRO_00032_ae_invariance μY).2 (ae_mono hrf.2.2.1 fun x hx => by
      change TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 =
        TINT_DEF_00034_nnPow (extAbs (f.1 x)) p hp0
      rw [hx])
  have hfext : TINT_DEF_00034_InLp μ (.fin p hp)
      (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator Y x) :=
    ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator hY), hnorm_eq ▸ f.2.2⟩
  have h := TINT_DEF_00038_opNorm_bound Λ (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨_, hfext⟩)
  change |Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨_, hfext⟩)| ≤
    TINT_DEF_00038_opNorm Λ * (TINT_DEF_00034_lpNorm μY (.fin p hp) f.1).toReal
  have hn : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)).norm
      (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨_, hfext⟩) =
      (TINT_DEF_00034_lpNorm μY (.fin p hp) f.1).toReal :=
    congrArg TINT_DEF_00015_NNExtReal.toReal hnorm_eq
  rwa [hn] at h

private lemma mul_ind_in_Lp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {p : ℝ} (hp1 : 1 ≤ p)
    {Y : Set X} (hY : Y ∈ M.sets)
    {f : X → TINT_DEF_00015_ExtReal} (hf : TINT_DEF_00034_InLp μ (.fin p hp1) f) :
    TINT_DEF_00034_InLp μ (.fin p hp1)
      (ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x) := by
  have hp0 : 0 < p := by linarith
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
  have hle_pt : ∀ x, TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f y * TINT_DEF_00024_indicator Y y) x)) p hp0 ≤
      TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0 := fun x => by
    by_cases hx : x ∈ Y
    · simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
    · simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
      rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
      exact zero_le _
  refine ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator hY), ?_⟩
  have hflp : TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0)) (1 / p) (div_pos one_pos hp0) < posInf := by
    have := hf.2; rw [← hrf.2.2.2] at this; exact this
  exact (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
    (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 hle_pt)
      ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp hflp))

/-- `TINT-THM-00063` (Parte 1 — caso `σ`-finito, `1 ≤ p < ∞`, incluido `p = 1`):
`Φ : L^q(μ) → (L^p(μ))*` es un isomorfismo lineal isométrico sobreyectivo. -/
theorem TINT_THM_00063_lp_dual_isometry_sigmaFinite {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (μ : TINT_DEF_00020_Measure M)
    (hμ : TINT_DEF_00020_IsSigmaFinite μ) {p : ℝ} (hp : 1 ≤ p)
    (Λ : TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp))) :
    let q := TINT_DEF_00034_conjExponent (.fin p hp)
    ∃! G : TINT_DEF_00035_LpQuotient μ q,
      TINT_PRO_00042_dualPairing μ (.fin p hp) G = Λ ∧
      TINT_PRO_00038_lpQuot_norm μ q G = TINT_DEF_00038_opNorm Λ := by
  intro q
  have hp0 : 0 < p := by linarith
  let Np := TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)
  have hiso : ∀ G, TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin p hp) G) =
      TINT_PRO_00038_lpQuot_norm μ q G := fun G => by
    rcases eq_or_lt_of_le hp with rfl | hgt
    · exact TINT_PRO_00042_pairing_isometry_p_one_sigmaFinite μ hμ G
    · exact TINT_PRO_00042_pairing_isometry_gt_one μ (.fin p hp) hgt G
  -- Paso 2: partición disjunta `σ`-finita `X = ⋃_n X_n` con `μ(X_n) < +∞`
  obtain ⟨Xn, hXm, hXd, hXU, hXf⟩ := common_sigmaFinite_partition μ μ hμ hμ
  have hpiece : ∀ n, ∃ gn : X → ℝ,
      TINT_DEF_00023_RealMeasurable M gn ∧
      TINT_DEF_00034_InLp (restrictMeasure μ (Xn n) (hXm n)) q (ofRealFun gn) ∧
      (TINT_DEF_00034_lpNorm (restrictMeasure μ (Xn n) (hXm n)) q (ofRealFun gn)).toReal ≤ TINT_DEF_00038_opNorm Λ ∧
      (∀ (f : X → TINT_DEF_00015_ExtReal) (hf : TINT_DEF_00034_InLp μ (.fin p hp) f),
        Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp))
          ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator (Xn n) x, by
            have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
            refine ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n)), ?_⟩
            have hle : ∀ x, TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0 ≤
                TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0 := fun x => by
              by_cases hx : x ∈ Xn n
              · simp [ofRealFun, TINT_DEF_00024_indicator, hx]
              · simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero, ofReal_zero_rn]
                rw [show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
                exact zero_le _
            have hf_lp := hf.2; rw [← hrf.2.2.2] at hf_lp
            exact (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
              (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 hle)
                ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp hf_lp))⟩) =
        TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * (gn x * TINT_DEF_00024_indicator (Xn n) x))) := fun n => by
    let μn := restrictMeasure μ (Xn n) (hXm n)
    have hμn_f : TINT_DEF_00020_IsFinite μn := by
      change μ (Set.univ ∩ Xn n) < posInf; rw [Set.univ_inter]; exact (hXf n).1
    let Λn := restrictFunctional μ (hXm n) hp Λ
    obtain ⟨Gn, hGn_eq, hGn_le⟩ := lp_dual_finite μn hμn_f hp Λn
    have hΛn_le : TINT_DEF_00038_opNorm Λn ≤ TINT_DEF_00038_opNorm Λ :=
      TINT_DEF_00038_opNorm_le Λn (TINT_DEF_00038_opNorm_nonneg Λ) fun F => by
        induction F using Quotient.inductionOn with | h f =>
        have h := TINT_DEF_00038_opNorm_bound Λ
          (Quotient.mk (lpSetoid μ (.fin p hp))
            ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x, by
              have hrf := TINT_PRO_00037_finite_ae_and_realRep μn f.2
              have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0) =
                  fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 * TINT_DEF_00024_nnIndicator (Xn n) x :=
                funext fun x => by
                  by_cases hx : x ∈ Xn n
                  · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
                  · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
                    exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
              have hm_p : TINT_DEF_00023_NNMeasurable M
                  (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) := by
                have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) =
                    fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| p) := funext fun x => by
                  dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
                rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
                funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
              refine ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n)), ?_⟩
              change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf
              rw [hpt]
              change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegralOn μ (Xn n) _) (1 / p) (div_pos one_pos hp0) < posInf
              rw [← nnIntegral_restrictMeasure μ (hXm n) hm_p,
                  (TINT_PRO_00032_ae_invariance μn).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])]
              exact f.2.2⟩)
        have hnorm_eq : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p hp)).norm
            (Quotient.mk (lpSetoid μ (.fin p hp))
              ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x, by
                have hrf := TINT_PRO_00037_finite_ae_and_realRep μn f.2
                have hm_p : TINT_DEF_00023_NNMeasurable M
                    (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) := by
                  have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) =
                      fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| p) := funext fun x => by
                    dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
                  rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
                  funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
                exact ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n)), by
                  change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf
                  have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0) =
                      fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 * TINT_DEF_00024_nnIndicator (Xn n) x :=
                    funext fun x => by
                      by_cases hx : x ∈ Xn n
                      · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
                      · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
                        exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
                  rw [hpt]
                  change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegralOn μ (Xn n) _) (1 / p) (div_pos one_pos hp0) < posInf
                  rw [← nnIntegral_restrictMeasure μ (hXm n) hm_p,
                      (TINT_PRO_00032_ae_invariance μn).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])]
                  exact f.2.2⟩⟩) =
            (TINT_PRO_00038_lpQuot_normedSpace μn (.fin p hp)).norm (Quotient.mk (lpSetoid μn (.fin p hp)) f) := by
          have hrf := TINT_PRO_00037_finite_ae_and_realRep μn f.2
          have hm_p : TINT_DEF_00023_NNMeasurable M
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) := by
            have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) =
                fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| p) := funext fun x => by
              dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
            rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
            funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
          change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)).toReal =
            (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μn _) (1 / p) (div_pos one_pos hp0)).toReal
          congr 2
          have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0) =
              fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 * TINT_DEF_00024_nnIndicator (Xn n) x :=
            funext fun x => by
              by_cases hx : x ∈ Xn n
              · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
              · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
                exact ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])
          rw [hpt]
          change TINT_DEF_00026_nnIntegralOn μ (Xn n) _ = TINT_DEF_00026_nnIntegral μn _
          rw [← nnIntegral_restrictMeasure μ (hXm n) hm_p]
          exact (TINT_PRO_00032_ae_invariance μn).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])
        rwa [hnorm_eq] at h
    let gn := TINT_PRO_00037_realRep (Quotient.out Gn).1
    have hrgn := TINT_PRO_00037_finite_ae_and_realRep μn (Quotient.out Gn).2
    refine ⟨gn, hrgn.2.1, ⟨hrgn.2.1, by rw [hrgn.2.2.2]; exact (Quotient.out Gn).2.2⟩,
      le_trans (by
        change (TINT_DEF_00034_lpNorm μn q (ofRealFun gn)).toReal ≤ TINT_DEF_00038_opNorm Λn
        rw [hrgn.2.2.2]
        have h := hGn_le; rw [← Quotient.out_eq Gn] at h; exact h) hΛn_le, fun f hf => ?_⟩
    have hf_n : TINT_DEF_00034_InLp μn (.fin p hp) f := ⟨hf.1, lt_of_le_of_lt (by
      change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μn _) (1 / p) (div_pos one_pos hp0) ≤
        TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)
      cases h1 : TINT_DEF_00026_nnIntegral μn (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0) with
      | posInf =>
        have hle := nnIntegral_ext_of_le (μ := μn) (ν := μ) (fun E hE => measure_mono_rn μ (M.inter_mem hE (hXm n)) hE Set.inter_subset_left)
          (f := fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0)
        rw [h1] at hle; rw [le_antisymm (le_posInf _) hle]
      | finite r1 hr1 =>
        have hle := nnIntegral_ext_of_le (μ := μn) (ν := μ) (fun E hE => measure_mono_rn μ (M.inter_mem hE (hXm n)) hE Set.inter_subset_left)
          (f := fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0)
        cases h2 : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0) with
        | posInf => exact le_posInf _
        | finite r2 hr2 => rw [h1, h2] at hle; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hp0) hle) hf.2⟩
    have happ := congrArg (fun φ : TINT_DEF_00038_BoundedLinearFunctional _ =>
      φ.toFun (Quotient.mk (lpSetoid μn (.fin p hp)) ⟨f, hf_n⟩)) hGn_eq
    have hR : Λn.toFun (Quotient.mk (lpSetoid μn (.fin p hp)) ⟨f, hf_n⟩) =
        Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp))
          ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator (Xn n) x, mul_ind_in_Lp μ hp (hXm n) hf⟩) := rfl
    have hL : (TINT_PRO_00042_dualPairing μn (.fin p hp) Gn).toFun (Quotient.mk (lpSetoid μn (.fin p hp)) ⟨f, hf_n⟩) =
        TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * (gn x * TINT_DEF_00024_indicator (Xn n) x)) := by
      conv_lhs => rw [← Quotient.out_eq Gn]
      rw [dualPairing_eval_mk]
      have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
      have hrm : TINT_DEF_00023_RealMeasurable M (fun x => TINT_PRO_00037_realRep f x * gn x) :=
        realMeasurable_mul hrf.2.1 hrgn.2.1
      unfold TINT_DEF_00028_l1Integral
      have hpos_m : TINT_DEF_00023_NNMeasurable M (fun x => extPosPart (ofRealFun (fun y => TINT_PRO_00037_realRep f y * gn y) x)) :=
        (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.1
      have hneg_m : TINT_DEF_00023_NNMeasurable M (fun x => extNegPart (ofRealFun (fun y => TINT_PRO_00037_realRep f y * gn y) x)) :=
        (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.2.1
      rw [nnIntegral_restrictMeasure μ (hXm n) hpos_m, nnIntegral_restrictMeasure μ (hXm n) hneg_m]
      unfold TINT_DEF_00026_nnIntegralOn
      congr 1 <;> congr 1 <;> congr 1 <;> funext x <;>
        (by_cases hx : x ∈ Xn n <;> simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite, zero_def])
    linarith
  choose gn hgn_m hgn_lp hgn_bd hgn_rep using hpiece
  -- Pegar `g(x) := g_n(x)` en `X_n`
  let g : X → ℝ := fun x => by
    classical exact if h : ∃ n, x ∈ Xn n then gn h.choose x else 0
  have hg_piece : ∀ n x, x ∈ Xn n → g x = gn n x := fun n x hxn => by
    classical
    have hex : ∃ m, x ∈ Xn m := ⟨n, hxn⟩
    dsimp only [g]; rw [dif_pos hex]
    have hmn : hex.choose = n := by
      by_contra hne; exact Set.disjoint_left.mp (hXd hne) hex.choose_spec hxn
    rw [hmn]
  have hg_m : TINT_DEF_00023_RealMeasurable M g := fun r => by
    have heq : { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun g x } =
        ⋃ n, Xn n ∩ { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun (gn n) x } := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hXU x)
        exact ⟨n, hn, by dsimp only [ofRealFun] at h ⊢; rwa [← hg_piece n x hn]⟩
      · rintro ⟨n, hn, h⟩; dsimp only [ofRealFun] at h ⊢; rwa [hg_piece n x hn]
    change { x | TINT_DEF_00015_ExtReal.finite r < ofRealFun g x } ∈ M.sets
    rw [heq]; exact M.iUnion_mem _ fun n => M.inter_mem (hXm n) (hgn_m n r)
  -- `g ∈ ℒ^q(μ)` con `‖g‖_q ≤ ‖Λ‖`
  have hg_Lq : TINT_DEF_00034_InLp μ q (ofRealFun g) ∧
      (TINT_DEF_00034_lpNorm μ q (ofRealFun g)).toReal ≤ TINT_DEF_00038_opNorm Λ := by
    rcases eq_or_lt_of_le hp with rfl | hgt
    · have hq_inf : q = .infty := conj_exp_eq_one
      have hae_n : ∀ n, ∃ Z ∈ M.sets, μ (Z ∩ Xn n) = 0 ∧ ∀ x ∈ Xn n, x ∉ Z → |g x| ≤ TINT_DEF_00038_opNorm Λ := fun n => by
        have hsup_n : TINT_DEF_00034_essSup (restrictMeasure μ (Xn n) (hXm n)) (ofRealFun (gn n)) ≤
            finite (TINT_DEF_00038_opNorm Λ) (TINT_DEF_00038_opNorm_nonneg Λ) := by
          have hmatch : ∀ (r : TINT_DEF_00034_Exponent) (_ : r = .infty),
              TINT_DEF_00034_lpNorm (restrictMeasure μ (Xn n) (hXm n)) r (ofRealFun (gn n)) =
                TINT_DEF_00034_essSup (restrictMeasure μ (Xn n) (hXm n)) (ofRealFun (gn n)) := by rintro _ rfl; rfl
          have hfin := hmatch q hq_inf ▸ (hgn_lp n).2
          have hbd := hgn_bd n; rw [hmatch q hq_inf] at hbd
          obtain ⟨rn, _, hrn⟩ := (lt_posInf_iff_exists_finite _).mp hfin
          rw [hrn] at hbd ⊢; exact hbd
        let Zn := { x | TINT_DEF_00038_opNorm Λ < |gn n x| }
        have hZn_m : Zn ∈ M.sets := by
          convert nnMeasurable_lt_set_rn (nnMeasurable_const_rn M (ofReal (TINT_DEF_00038_opNorm Λ)))
            (nnMeasurable_extAbs (hgn_m n)) using 1
          ext x; simp only [Zn, Set.mem_setOf_eq, extAbs_fin,
            ofReal_of_nonneg (TINT_DEF_00038_opNorm_nonneg Λ), ofReal_of_nonneg (abs_nonneg _)]; rfl
        have hZn_0 : restrictMeasure μ (Xn n) (hXm n) Zn = 0 := by
          by_contra hne
          have hpos : 0 < restrictMeasure μ (Xn n) (hXm n) Zn := lt_of_le_of_ne (zero_le _) (Ne.symm hne)
          have hge : finite (TINT_DEF_00038_opNorm Λ) (TINT_DEF_00038_opNorm_nonneg Λ) <
              TINT_DEF_00034_essSup (restrictMeasure μ (Xn n) (hXm n)) (ofRealFun (gn n)) := by
            let En : ℕ → Set X := fun k => { x | TINT_DEF_00038_opNorm Λ + 1 / ((k : ℝ) + 1) ≤ |gn n x| }
            have hEn_m : ∀ k, En k ∈ M.sets := fun k => by
              convert nnMeasurable_le_set_rn (nnMeasurable_const_rn M (ofReal (TINT_DEF_00038_opNorm Λ + 1 / ((k : ℝ) + 1))))
                (nnMeasurable_extAbs (hgn_m n)) using 1
              ext x; simp only [En, Set.mem_setOf_eq, extAbs_fin,
                ofReal_of_nonneg (abs_nonneg _)]
              rw [ofReal_of_nonneg (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity))]
              exact Iff.rfl
            have hU : Zn = ⋃ k, En k := by
              ext x; simp only [Zn, En, Set.mem_setOf_eq, Set.mem_iUnion]; constructor
              · intro hx; obtain ⟨k, hk⟩ := exists_nat_gt (1 / (|gn n x| - TINT_DEF_00038_opNorm Λ))
                refine ⟨k, ?_⟩
                have : 1 / ((k : ℝ) + 1) < |gn n x| - TINT_DEF_00038_opNorm Λ := by
                  rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < |gn n x| - TINT_DEF_00038_opNorm Λ)).mp hk]
                linarith
              · rintro ⟨k, hk⟩; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
            have hex : ∃ k, 0 < restrictMeasure μ (Xn n) (hXm n) (En k) := by
              by_contra hall; push Not at hall
              exact ne_of_gt hpos (by rw [hU]; exact measure_null_iUnion_rn _ En hEn_m fun k => le_antisymm (hall k) (zero_le _))
            obtain ⟨k, hk⟩ := hex
            refine lt_of_lt_of_le (show finite (TINT_DEF_00038_opNorm Λ) (TINT_DEF_00038_opNorm_nonneg Λ) <
                finite (TINT_DEF_00038_opNorm Λ + 1 / ((k : ℝ) + 1)) (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity)) by
              show TINT_DEF_00038_opNorm Λ < _; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]) ?_
            exact le_of_not_gt fun hlt => absurd hlt (not_lt_of_ge (le_nnInf fun _ ⟨c, hc0, hae, hEq⟩ => by
                rw [hae]
                by_contra hcl; push Not at hcl
                have hcl' : finite c hc0 < finite (TINT_DEF_00038_opNorm Λ + 1 / ((k : ℝ) + 1))
                    (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ) (by positivity)) := hcl
                have hsub : En k ⊆ { x | finite c hc0 < extAbs (ofRealFun (gn n) x) } := fun x hx => by
                  show finite c hc0 < extAbs (TINT_DEF_00015_ExtReal.finite (gn n x))
                  rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
                  exact lt_of_lt_of_le hcl' hx
                have hle0 : restrictMeasure μ (Xn n) (hXm n) (En k) ≤ 0 :=
                  le_trans (measure_mono_rn _ (hEn_m k) (by
                    convert nnMeasurable_lt_set_rn (nnMeasurable_const_rn M (ofReal c)) (nnMeasurable_extAbs (hgn_m n)) using 1
                    ext x; simp only [Set.mem_setOf_eq, ofReal_of_nonneg hc0]; rfl) hsub) (le_of_eq hEq)
                exact not_lt_of_ge hle0 hk))
          exact not_lt_of_ge hsup_n hge
        exact ⟨Zn, hZn_m, hZn_0, fun x hxn hxz => by rw [hg_piece n x hxn]; exact le_of_not_gt hxz⟩
      choose Zn hZn_m hZn_0 hZn_bd using hae_n
      have hae_g : TINT_DEF_00027_AlmostEverywhere μ
          (fun x => extAbs (ofRealFun g x) ≤ finite (TINT_DEF_00038_opNorm Λ) (TINT_DEF_00038_opNorm_nonneg Λ)) :=
        ⟨⋃ n, Zn n ∩ Xn n, M.iUnion_mem _ fun n => M.inter_mem (hZn_m n) (hXm n),
         measure_null_iUnion_rn μ _ (fun n => M.inter_mem (hZn_m n) (hXm n)) hZn_0,
         fun x hx => by
           obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hXU x)
           dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
           exact hZn_bd n x hn fun hz => hx (Set.mem_iUnion.mpr ⟨n, hz, hn⟩)⟩
      have hsup_le := TINT_PRO_00037_essSup_le_of_ae_bound μ hg_m (TINT_DEF_00038_opNorm_nonneg Λ) hae_g
      have hmatch : ∀ (r : TINT_DEF_00034_Exponent) (_ : r = .infty),
          TINT_DEF_00034_lpNorm μ r (ofRealFun g) = TINT_DEF_00034_essSup μ (ofRealFun g) := by rintro _ rfl; rfl
      exact ⟨⟨hg_m, hmatch q hq_inf ▸ lt_of_le_of_lt hsup_le (finite_lt_posInf _ _)⟩,
             hmatch q hq_inf ▸ toReal_le_toReal (finite_lt_posInf _ _) hsup_le⟩
    · let q' := p / (p - 1)
      have hq'_gt1 : 1 < q' := by dsimp [q']; rw [lt_div_iff₀ (by linarith : 0 < p - 1)]; linarith
      have hq'_pos : 0 < q' := by linarith
      have hq_eq : q = .fin q' (le_of_lt hq'_gt1) := conj_exp_eq_of_gt_one hgt
      have hmatch : ∀ (μ' : TINT_DEF_00020_Measure M) (r : TINT_DEF_00034_Exponent) (_ : r = .fin q' (le_of_lt hq'_gt1)) (u : X → TINT_DEF_00015_ExtReal),
          TINT_DEF_00034_lpNorm μ' r u =
            TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ' (fun x => TINT_DEF_00034_nnPow (extAbs (u x)) q' hq'_pos)) (1 / q') (div_pos one_pos hq'_pos) := by
        rintro _ _ rfl _; rfl
      let YN : ℕ → Set X := fun N => ⋃ n ∈ Finset.range (N + 1), Xn n
      have hYN_m : ∀ N, YN N ∈ M.sets := fun N => M.biUnion_finset_mem _ _ fun n _ => hXm n
      have hYN_bd : ∀ N,
          TINT_DEF_00026_nnIntegralOn μ (YN N) (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) ≤
            ofReal (TINT_LEM_00011_rpow (TINT_DEF_00038_opNorm Λ) q') := fun N => by
        let μN := restrictMeasure μ (YN N) (hYN_m N)
        have hμN_f : TINT_DEF_00020_IsFinite μN := by
          change μ (Set.univ ∩ YN N) < posInf; rw [Set.univ_inter]
          exact measure_biUnion_range_lt_posInf μ Xn hXm (fun n => (hXf n).1) N
        obtain ⟨GN, hGN_eq, hGN_le⟩ := lp_dual_finite μN hμN_f hp (restrictFunctional μ (hYN_m N) hp Λ)
        have hΛN_le : TINT_DEF_00038_opNorm (restrictFunctional μ (hYN_m N) hp Λ) ≤ TINT_DEF_00038_opNorm Λ :=
          restrictFunctional_opNorm_le μ (hYN_m N) hp Λ
        have hg_eq_GN : ∀ n ∈ Finset.range (N + 1),
            TINT_DEF_00027_AlmostEverywhere (restrictMeasure μ (Xn n) (hXm n))
              (fun x => ofRealFun (gn n) x = ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x) := fun n hn => by
          let μn := restrictMeasure μ (Xn n) (hXm n)
          have hsf_n : TINT_DEF_00020_IsSigmaFinite μn :=
            ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => by
              change μ (Set.univ ∩ Xn n) < posInf; rw [Set.univ_inter]; exact (hXf n).1⟩
          have hrGN := TINT_PRO_00037_finite_ae_and_realRep μN (Quotient.out GN).2
          have hG2_in : TINT_DEF_00034_InLp μn q (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1)) :=
            ⟨hrGN.2.1, lt_of_le_of_lt (by
              have hle : ∀ E ∈ M.sets, μn E ≤ μN E := fun E hE =>
                measure_mono_rn μ (M.inter_mem hE (hXm n)) (M.inter_mem hE (hYN_m N))
                  (Set.inter_subset_inter_right E fun x hx => Set.mem_iUnion₂.mpr ⟨n, hn, hx⟩)
              have hni := nnIntegral_ext_of_le hle (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos)
              change TINT_DEF_00034_lpNorm μn q (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1)) ≤
                TINT_DEF_00034_lpNorm μN q (Quotient.out GN).1
              rw [← hrGN.2.2.2, hmatch μn q hq_eq, hmatch μN q hq_eq]
              cases h1 : TINT_DEF_00026_nnIntegral μn (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos) with
              | posInf => rw [h1] at hni; rw [le_antisymm (le_posInf _) hni]
              | finite r1 hr1 =>
                cases h2 : TINT_DEF_00026_nnIntegral μN (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos) with
                | posInf => exact le_posInf _
                | finite r2 hr2 => rw [h1, h2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hq'_pos) hni)
              (Quotient.out GN).2.2⟩
          have hpair_eq : TINT_PRO_00042_dualPairing μn (.fin p hp) (Quotient.mk (lpSetoid μn q) ⟨ofRealFun (gn n), hgn_lp n⟩) =
              TINT_PRO_00042_dualPairing μn (.fin p hp) (Quotient.mk (lpSetoid μn q) ⟨ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1), hG2_in⟩) :=
            functional_ext fun F => by
              induction F using Quotient.inductionOn with | h f =>
              have hsub_in : TINT_DEF_00034_InLp μ (.fin p hp)
                  (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x) := by
                have hrf := TINT_PRO_00037_finite_ae_and_realRep μn f.2
                have hm_p : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) := by
                  have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) =
                      fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| p) := funext fun x => by
                    dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
                  rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
                  funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
                refine ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n)), ?_⟩
                change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf
                have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0) =
                    fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 * TINT_DEF_00024_nnIndicator (Xn n) x :=
                  funext fun x => by
                    by_cases hx : x ∈ Xn n
                    · simp [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
                    · simp only [ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                      rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
                rw [hpt]
                change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegralOn μ (Xn n) _) (1 / p) (div_pos one_pos hp0) < posInf
                rw [← nnIntegral_restrictMeasure μ (hXm n) hm_p,
                    (TINT_PRO_00032_ae_invariance μn).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])]
                exact f.2.2
              have h1 := hgn_rep n (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x) hsub_in
              have h2 := congrArg (fun φ : TINT_DEF_00038_BoundedLinearFunctional _ =>
                φ.toFun (Quotient.mk (lpSetoid μN (.fin p hp)) ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x,
                  ⟨hsub_in.1, lt_of_le_of_lt (by
                    change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μN _) (1 / p) (div_pos one_pos hp0) ≤
                      TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)
                    have hni := nnIntegral_ext_of_le (μ := μN) (ν := μ)
                      (fun E hE => measure_mono_rn μ (M.inter_mem hE (hYN_m N)) hE Set.inter_subset_left)
                      (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0)
                    cases hc1 : TINT_DEF_00026_nnIntegral μN _ with
                    | posInf => rw [hc1] at hni; rw [le_antisymm (le_posInf _) hni]
                    | finite r1 hr1 =>
                      cases hc2 : TINT_DEF_00026_nnIntegral μ _ with
                      | posInf => exact le_posInf _
                      | finite r2 hr2 => rw [hc1, hc2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hp0) hni) hsub_in.2⟩⟩)) hGN_eq
              rw [dualPairing_eval_mk, dualPairing_eval_mk]
              have hcl_eq : Quotient.mk (lpSetoid μ (.fin p hp))
                  ⟨ofRealFun fun x => TINT_PRO_00037_realRep (ofRealFun fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x * TINT_DEF_00024_indicator (Xn n) x,
                    mul_ind_in_Lp μ hp (hXm n) hsub_in⟩ =
                  Quotient.mk (lpSetoid μ (.fin p hp))
                  ⟨ofRealFun fun x => TINT_PRO_00037_realRep (ofRealFun fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x * TINT_DEF_00024_indicator (YN N) x,
                    mul_ind_in_Lp μ hp (hYN_m N) hsub_in⟩ :=
                Quotient.sound (ae_of_all_rn μ fun x => by
                  by_cases hx : x ∈ Xn n
                  · have hxN : x ∈ YN N := Set.mem_iUnion₂.mpr ⟨n, hn, hx⟩
                    simp [ofRealFun, TINT_DEF_00024_indicator, hx, hxN, TINT_PRO_00037_realRep]
                  · simp [ofRealFun, TINT_DEF_00024_indicator, hx, TINT_PRO_00037_realRep]; intro _; rfl)
              have hR2 : (TINT_PRO_00042_dualPairing μN (.fin p hp) GN).toFun
                  (Quotient.mk (lpSetoid μN (.fin p hp)) ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x,
                    ⟨hsub_in.1, lt_of_le_of_lt (by
                      change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μN _) (1 / p) (div_pos one_pos hp0) ≤
                        TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)
                      have hni := nnIntegral_ext_of_le (μ := μN) (ν := μ)
                        (fun E hE => measure_mono_rn μ (M.inter_mem hE (hYN_m N)) hE Set.inter_subset_left)
                        (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0)
                      cases hc1 : TINT_DEF_00026_nnIntegral μN _ with
                      | posInf => rw [hc1] at hni; rw [le_antisymm (le_posInf _) hni]
                      | finite r1 hr1 =>
                        cases hc2 : TINT_DEF_00026_nnIntegral μ _ with
                        | posInf => exact le_posInf _
                        | finite r2 hr2 => rw [hc1, hc2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hp0) hni) hsub_in.2⟩⟩) =
                  TINT_DEF_00028_l1Integral μN (ofRealFun fun x => (TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x) * TINT_PRO_00037_realRep (Quotient.out GN).1 x) := by
                conv_lhs => rw [← Quotient.out_eq GN]
                rw [dualPairing_eval_mk]; rfl
              rw [hR2] at h2
              have hL_eq : TINT_DEF_00028_l1Integral μn (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * gn n x) =
                  TINT_DEF_00028_l1Integral μ (ofRealFun fun x => (TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x) * (gn n x * TINT_DEF_00024_indicator (Xn n) x)) := by
                have hrf := TINT_PRO_00037_finite_ae_and_realRep μn f.2
                have hrm := realMeasurable_mul hrf.2.1 (hgn_m n)
                unfold TINT_DEF_00028_l1Integral
                dsimp only [ofRealFun, μn]
                rw [nnIntegral_restrictMeasure μ (hXm n) (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.1,
                    nnIntegral_restrictMeasure μ (hXm n) (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.2.1]
                unfold TINT_DEF_00026_nnIntegralOn
                congr 1 <;> congr 1 <;> congr 1 <;> funext x <;>
                  (by_cases hx : x ∈ Xn n <;> simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite, zero_def])
              have hR_eq : TINT_DEF_00028_l1Integral μn (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep (Quotient.out GN).1 x) =
                  TINT_DEF_00028_l1Integral μN (ofRealFun fun x => (TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x) * TINT_PRO_00037_realRep (Quotient.out GN).1 x) := by
                have hrf := TINT_PRO_00037_finite_ae_and_realRep μn f.2
                have hrm := realMeasurable_mul hrf.2.1 hrGN.2.1
                unfold TINT_DEF_00028_l1Integral
                dsimp only [ofRealFun, μn, μN]
                rw [nnIntegral_restrictMeasure μ (hXm n) (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.1,
                    nnIntegral_restrictMeasure μ (hXm n) (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.2.1,
                    nnIntegral_restrictMeasure μ (hYN_m N) (TINT_PRO_00030_algebra M (realMeasurable_mul (realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n))) hrGN.2.1) (realMeasurable_mul (realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n))) hrGN.2.1)).2.2.2.2.1,
                    nnIntegral_restrictMeasure μ (hYN_m N) (TINT_PRO_00030_algebra M (realMeasurable_mul (realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n))) hrGN.2.1) (realMeasurable_mul (realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n))) hrGN.2.1)).2.2.2.2.2.1]
                unfold TINT_DEF_00026_nnIntegralOn
                congr 1 <;> congr 1 <;> congr 1 <;> funext x <;>
                  (by_cases hx : x ∈ Xn n
                   · have hxN : x ∈ YN N := Set.mem_iUnion₂.mpr ⟨n, hn, hx⟩
                     simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, hxN, extPosPart_finite, extNegPart_finite]
                   · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite, zero_def])
              have hΛeq : Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fun x => TINT_PRO_00037_realRep (ofRealFun fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x * TINT_DEF_00024_indicator (Xn n) x, mul_ind_in_Lp μ hp (hXm n) hsub_in⟩) =
                  (restrictFunctional μ (hYN_m N) hp Λ).toFun
                    (Quotient.mk (lpSetoid μN (.fin p hp)) ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x,
                      ⟨hsub_in.1, lt_of_le_of_lt (by
                        change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μN _) (1 / p) (div_pos one_pos hp0) ≤
                          TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)
                        have hni := nnIntegral_ext_of_le (μ := μN) (ν := μ)
                          (fun E hE => measure_mono_rn μ (M.inter_mem hE (hYN_m N)) hE Set.inter_subset_left)
                          (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x)) p hp0)
                        cases hc1 : TINT_DEF_00026_nnIntegral μN _ with
                        | posInf => rw [hc1] at hni; rw [le_antisymm (le_posInf _) hni]
                        | finite r1 hr1 =>
                          cases hc2 : TINT_DEF_00026_nnIntegral μ _ with
                          | posInf => exact le_posInf _
                          | finite r2 hr2 => rw [hc1, hc2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hp0) hni) hsub_in.2⟩⟩) :=
                congrArg Λ.toFun hcl_eq
              change TINT_DEF_00028_l1Integral μn (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * gn n x) =
                TINT_DEF_00028_l1Integral μn (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep (Quotient.out GN).1 x)
              rw [hL_eq, hR_eq]
              have h1' : TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn n) x * (gn n x * TINT_DEF_00024_indicator (Xn n) x)) =
                  Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fun x => TINT_PRO_00037_realRep (ofRealFun fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator (Xn n) y) x * TINT_DEF_00024_indicator (Xn n) x, mul_ind_in_Lp μ hp (hXm n) hsub_in⟩) := h1.symm
              rw [h1', hΛeq, h2]
          exact Quotient.exact (lp_dual_functional_unique μn hp (fun h1 => by linarith) hpair_eq)
        have hI_eq : TINT_DEF_00026_nnIntegralOn μ (YN N) (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) =
            TINT_DEF_00026_nnIntegral μN (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos) := by
          have hrGN := TINT_PRO_00037_finite_ae_and_realRep μN (Quotient.out GN).2
          have hq_m : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos) := by
            have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos) =
                fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep (Quotient.out GN).1 x| q') := funext fun x => by
              dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
            rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrGN.2.1 hq'_pos) using 1
            funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
          rw [nnIntegral_restrictMeasure μ (hYN_m N) hq_m]
          have hnull_n : ∀ n, n ∈ Finset.range (N + 1) → ∃ Z ∈ M.sets, μ (Z ∩ Xn n) = 0 ∧ ∀ x ∈ Xn n, x ∉ Z → g x = TINT_PRO_00037_realRep (Quotient.out GN).1 x :=
            fun n hn => let ⟨Z, hZ, h0, hP⟩ := hg_eq_GN n hn; ⟨Z, hZ, h0, fun x hxn hxz => by
              rw [hg_piece n x hxn]
              exact congrArg Chapter6.DominatedConvergence.extToReal (hP x hxz)⟩
          classical
          let Zn : ℕ → Set X := fun n => if h : n ∈ Finset.range (N + 1) then (hnull_n n h).choose else ∅
          have hZ_m : (⋃ n ∈ Finset.range (N + 1), Zn n ∩ Xn n) ∈ M.sets :=
            M.biUnion_finset_mem _ _ fun n hn => by
              dsimp [Zn]; rw [dif_pos hn]; exact M.inter_mem (hnull_n n hn).choose_spec.1 (hXm n)
          have hZ_0 : μ (⋃ n ∈ Finset.range (N + 1), Zn n ∩ Xn n) = 0 := by
            have hle := TINT_PRO_00026_countable_subadditivity μ (fun n => if h : n ∈ Finset.range (N + 1) then Zn n ∩ Xn n else ∅)
              fun n => by split_ifs with h; exact (by dsimp [Zn]; rw [dif_pos h]; exact M.inter_mem (hnull_n n h).choose_spec.1 (hXm n)); exact M.empty_mem
            have h0s : ∀ n, μ (if h : n ∈ Finset.range (N + 1) then Zn n ∩ Xn n else ∅) = 0 := fun n => by
              split_ifs with h
              · dsimp [Zn]; rw [dif_pos h]; exact (hnull_n n h).choose_spec.2.1
              · exact μ.empty
            simp_rw [h0s] at hle; rw [TINT_DEF_00016_extSeries_zero] at hle
            have hsub : (⋃ n ∈ Finset.range (N + 1), Zn n ∩ Xn n) ⊆ ⋃ n, if h : n ∈ Finset.range (N + 1) then Zn n ∩ Xn n else ∅ :=
              fun x hx => let ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx; Set.mem_iUnion.mpr ⟨n, by rw [dif_pos hn]; exact hxn⟩
            exact le_antisymm (le_trans (measure_mono_rn μ hZ_m (M.iUnion_mem _ fun n => by
              split_ifs with h; exact (by dsimp [Zn]; rw [dif_pos h]; exact M.inter_mem (hnull_n n h).choose_spec.1 (hXm n)); exact M.empty_mem) hsub) hle) (zero_le _)
          exact (TINT_PRO_00032_ae_invariance μ).2 ⟨_, hZ_m, hZ_0, fun x hx => by
            by_cases hxN : x ∈ YN N
            · obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hxN
              have hxz : x ∉ (hnull_n n hn).choose := fun hz => hx (Set.mem_iUnion₂.mpr ⟨n, hn, by dsimp [Zn]; rw [dif_pos hn]; exact ⟨hz, hxn⟩⟩)
              simp only [TINT_DEF_00024_nnIndicator, if_pos hxN, mul_one]
              exact congrArg (fun r => TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite r)) q' hq'_pos)
                ((hnull_n n hn).choose_spec.2.2 x hxn hxz)
            · simp [TINT_DEF_00024_nnIndicator, hxN]⟩
        rw [hI_eq]
        have hbd := le_trans hGN_le hΛN_le
        have hrGN := TINT_PRO_00037_finite_ae_and_realRep μN (Quotient.out GN).2
        have hfinN : TINT_DEF_00026_nnIntegral μN (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep (Quotient.out GN).1) x)) q' hq'_pos) < posInf :=
          (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mp (by
            rw [← hmatch μN q hq_eq, hrGN.2.2.2]; exact (Quotient.out GN).2.2)
        obtain ⟨rN, hrN, hrNe⟩ := (lt_posInf_iff_exists_finite _).mp hfinN
        rw [← Quotient.out_eq GN] at hbd
        change (TINT_DEF_00034_lpNorm μN q (Quotient.out GN).1).toReal ≤ _ at hbd
        rw [← hrGN.2.2.2, hmatch μN q hq_eq] at hbd
        change (TINT_DEF_00034_nnPow _ (1 / q') (div_pos one_pos hq'_pos)).toReal ≤ _ at hbd
        rw [hrNe] at hbd ⊢
        rw [ofReal_of_nonneg (rpow_nonneg_c8 _ _)]
        have h := rpow_mono_c8 (rpow_nonneg_c8 rN (1 / q')) (TINT_DEF_00038_opNorm_nonneg Λ) hq'_pos hbd
        rwa [rpow_mul_c8 hrN (div_pos one_pos hq'_pos) hq'_pos, one_div_mul_cancel (ne_of_gt hq'_pos), rpow_one_right_c8 hrN] at h
      have hq_m : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) := by
        have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) =
            fun x => ofReal (TINT_LEM_00011_rpow |g x| q') := funext fun x => by
          dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
        rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hg_m hq'_pos) using 1
        funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
      have hmct := TINT_THM_00029_monotone_convergence μ
        (fun N x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (YN N) x)
        (fun N => nnMeasurable_mul hq_m (nnMeasurable_nnIndicator (hYN_m N)))
        (fun N x => mul_le_mul' (le_refl _) (by
          by_cases hx : x ∈ YN N
          · have hx1 : x ∈ YN (N + 1) := by
              obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx
              exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega), hxn⟩
            simp [TINT_DEF_00024_nnIndicator, hx, hx1]
          · simp [TINT_DEF_00024_nnIndicator, hx]))
      have hsup : nnSeqSup (fun N x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (YN N) x) =
          fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos := funext fun x => by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hXU x)
        have hxn : x ∈ YN n := Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩
        refine le_antisymm (nnSup_le fun _ ⟨N, hN⟩ => hN ▸ (by
          dsimp only
          by_cases hx : x ∈ YN N <;> simp [TINT_DEF_00024_nnIndicator, hx])) ?_
        have h1 : TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (YN n) x =
            TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos := by simp [TINT_DEF_00024_nnIndicator, hxn]
        rw [← h1]; exact le_nnSup ⟨n, rfl⟩
      rw [hsup] at hmct
      have hI_le : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) ≤
          ofReal (TINT_LEM_00011_rpow (TINT_DEF_00038_opNorm Λ) q') := by
        rw [hmct.2]; exact nnSup_le fun _ ⟨N, hN⟩ => hN ▸ hYN_bd N
      have hI_fin : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos) < posInf :=
        lt_of_le_of_lt hI_le (by rw [ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; exact finite_lt_posInf _ _)
      refine ⟨⟨hg_m, (hmatch μ q hq_eq (ofRealFun g)) ▸ (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mpr hI_fin⟩, ?_⟩
      rw [hmatch μ q hq_eq (ofRealFun g)]
      obtain ⟨rI, hrI, hrIe⟩ := (lt_posInf_iff_exists_finite _).mp hI_fin
      rw [hrIe, ofReal_of_nonneg (rpow_nonneg_c8 _ _)] at hI_le
      have h := rpow_mono_c8 hrI (rpow_nonneg_c8 _ _) (div_pos one_pos hq'_pos) hI_le
      rw [rpow_mul_c8 (TINT_DEF_00038_opNorm_nonneg Λ) hq'_pos (div_pos one_pos hq'_pos),
          mul_one_div_cancel (ne_of_gt hq'_pos), rpow_one_right_c8 (TINT_DEF_00038_opNorm_nonneg Λ)] at h
      change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / q') (div_pos one_pos hq'_pos)).toReal ≤ TINT_DEF_00038_opNorm Λ
      rw [hrIe]; exact h
  -- Verificar `Φ([g]) = Λ` por agotamiento creciente `f_N = f · 1_{Y_N}` y convergencia dominada
  let G : TINT_DEF_00035_LpQuotient μ q := Quotient.mk (lpSetoid μ q) ⟨ofRealFun g, hg_Lq.1⟩
  have hrep : TINT_PRO_00042_dualPairing μ (.fin p hp) G = Λ := functional_ext fun F => by
    induction F using Quotient.inductionOn with | h f =>
    let fr := TINT_PRO_00037_realRep f.1
    have hrf := TINT_PRO_00037_finite_ae_and_realRep μ f.2
    let YN : ℕ → Set X := fun N => ⋃ n ∈ Finset.range (N + 1), Xn n
    have hYN_m : ∀ N, YN N ∈ M.sets := fun N => M.biUnion_finset_mem _ _ fun n _ => hXm n
    let fN : ℕ → X → ℝ := fun N x => fr x * TINT_DEF_00024_indicator (YN N) x
    have hfN_in : ∀ N, TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun (fN N)) := fun N =>
      ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hYN_m N)),
       (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
         (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
           by_cases hx : x ∈ YN N
           · simp only [fN, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
           · simp only [fN, ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
             rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _)
           ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp (hrf.2.2.2 ▸ f.2.2)))⟩
    have hmatch_N : ∀ N, Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩) =
        (TINT_PRO_00042_dualPairing μ (.fin p hp) G).toFun
          (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩) := fun N => by
      have hpiece_in : ∀ n, TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun fun x => fr x * TINT_DEF_00024_indicator (Xn n) x) := fun n =>
        ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (hXm n)),
         (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
           (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
             by_cases hx : x ∈ Xn n
             · simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
             · simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
               rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _)
             ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp (hrf.2.2.2 ▸ f.2.2)))⟩
      have hind_N : ∀ k, k ≤ N →
          let fk : X → ℝ := fun x => fr x * TINT_DEF_00024_indicator (⋃ n ∈ Finset.range (k + 1), Xn n) x
          have hfk_in : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun fk) :=
            ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (M.biUnion_finset_mem _ _ fun n _ => hXm n)),
             (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
               (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
                 by_cases hx : x ∈ ⋃ n ∈ Finset.range (k + 1), Xn n
                 · simp only [fk, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
                 · simp only [fk, ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                   rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _)
                 ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp (hrf.2.2.2 ▸ f.2.2)))⟩
          Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fk, hfk_in⟩) =
          (TINT_PRO_00042_dualPairing μ (.fin p hp) G).toFun
            (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fk, hfk_in⟩) := fun k hk => by
        induction k with
        | zero =>
          intro fk hfk_in
          have hfk_eq : fk = fun x => fr x * TINT_DEF_00024_indicator (Xn 0) x := by
            funext x; simp [fk]
          have hcl : Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fk, hfk_in⟩ =
              Quotient.mk (lpSetoid μ (.fin p hp))
                ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator (Xn 0) x, hpiece_in 0⟩ :=
            Quotient.sound (ae_of_all_rn μ fun x => by simp [hfk_eq, fr])
          rw [hcl, hgn_rep 0 f.1 f.2, dualPairing_eval_mk]
          refine congrArg (TINT_DEF_00028_l1Integral μ) (congrArg ofRealFun (funext fun x => ?_))
          by_cases hx : x ∈ Xn 0
          · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]
            rw [hg_piece 0 x hx]; rfl
          · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero]; exact (zero_mul _).symm
        | succ k ih =>
          intro fk hfk_in
          let fk_prev : X → ℝ := fun x => fr x * TINT_DEF_00024_indicator (⋃ n ∈ Finset.range (k + 1), Xn n) x
          have hfk_prev_in : TINT_DEF_00034_InLp μ (.fin p hp) (ofRealFun fk_prev) :=
            ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator (M.biUnion_finset_mem _ _ fun n _ => hXm n)),
             (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
               (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
                 by_cases hx : x ∈ ⋃ n ∈ Finset.range (k + 1), Xn n
                 · simp only [fk_prev, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
                 · simp only [fk_prev, ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                   rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _)
                 ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp (hrf.2.2.2 ▸ f.2.2)))⟩
          have hcl : Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fk, hfk_in⟩ =
              Np.add (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fk_prev, hfk_prev_in⟩)
                     (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fun x => fr x * TINT_DEF_00024_indicator (Xn (k + 1)) x, hpiece_in (k + 1)⟩) :=
            Quotient.sound (ae_of_all_rn μ fun x => by
              show ofRealFun fk x = TINT_THM_00042_lpAdd (ofRealFun fk_prev) (ofRealFun fun y => fr y * TINT_DEF_00024_indicator (Xn (k + 1)) y) x
              have hU : (⋃ n ∈ Finset.range (k + 2), Xn n) = (⋃ n ∈ Finset.range (k + 1), Xn n) ∪ Xn (k + 1) := by
                ext y; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
                constructor
                · rintro ⟨i, hi, hy⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                  · exact Or.inl ⟨i, hlt, hy⟩
                  · exact Or.inr hy
                · rintro (⟨i, hi, hy⟩ | hy)
                  · exact ⟨i, Nat.lt_succ_of_lt hi, hy⟩
                  · exact ⟨k + 1, Nat.lt_succ_self _, hy⟩
              by_cases h1 : x ∈ ⋃ n ∈ Finset.range (k + 1), Xn n
              · obtain ⟨j, hjr, hxj⟩ := Set.mem_iUnion₂.mp h1
                have h2 : x ∉ Xn (k + 1) := fun hxk =>
                  Set.disjoint_left.mp (hXd (show j ≠ k + 1 by have := Finset.mem_range.mp hjr; omega)) hxj hxk
                simp only [fk, fk_prev, hU, ofRealFun, TINT_DEF_00024_indicator, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, Set.mem_union, h1, h2, or_false, ↓reduceIte, mul_one, mul_zero, Chapter6.DominatedConvergence.extToReal, add_zero]
              · by_cases h2 : x ∈ Xn (k + 1)
                · simp only [fk, fk_prev, hU, ofRealFun, TINT_DEF_00024_indicator, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, Set.mem_union, h1, h2, false_or, ↓reduceIte, mul_one, mul_zero, Chapter6.DominatedConvergence.extToReal, zero_add]
                · simp only [fk, fk_prev, hU, ofRealFun, TINT_DEF_00024_indicator, TINT_THM_00042_lpAdd, TINT_PRO_00037_realRep, Set.mem_union, h1, h2, or_false, ↓reduceIte, mul_zero, Chapter6.DominatedConvergence.extToReal, add_zero])
          rw [hcl, Λ.map_add, (TINT_PRO_00042_dualPairing μ (.fin p hp) G).map_add, ih (by omega)]
          congr 1; rw [hgn_rep (k + 1) f.1 f.2, dualPairing_eval_mk]
          refine congrArg (TINT_DEF_00028_l1Integral μ) (congrArg ofRealFun (funext fun x => ?_))
          by_cases hx : x ∈ Xn (k + 1)
          · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]
            rw [hg_piece (k + 1) x hx]; rfl
          · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero]; exact (zero_mul _).symm
      exact hind_N N le_rfl
    -- `‖[fN] - [f]‖_p → 0` por convergencia dominada
    have hnorm_t : Tendsto (fun N => Np.norm (Np.add (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩)
        (Np.neg (Quotient.mk (lpSetoid μ (.fin p hp)) f)))) atTop (nhds 0) := by
      have hdom_fin : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0) < posInf := by
        have h := f.2.2; rw [← hrf.2.2.2] at h
        exact (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp h
      have hdom_m : TINT_DEF_00023_NNMeasurable M (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p)) := by
        convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
        funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
      have hdct := TINT_THM_00031_dominated_convergence_real μ
        (fun N x => TINT_LEM_00011_rpow |fN N x - fr x| p) (fun _ => 0) (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p))
        (fun N => realMeasurable_rpow_abs_c11 (realMeasurable_sub (hfN_in N).1 hrf.2.1) hp0)
        (realMeasurable_const_rn M 0)
        hdom_m (by
          have heq_f : (fun x => ofReal (TINT_LEM_00011_rpow |fr x| p)) =
              fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0 := funext fun x => by
            dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
          rwa [heq_f])
        (ae_of_all_rn μ fun x => by
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hXU x)
          refine tendsto_atTop_of_eventually_const (i₀ := n) fun N hN => ?_
          have hxN : x ∈ YN N := Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), hn⟩
          simp [fN, TINT_DEF_00024_indicator, hxN, show TINT_LEM_00011_rpow 0 p = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]])
        (fun N => ae_of_all_rn μ fun x => ofReal_mono_rn (by
          rw [abs_of_nonneg (rpow_nonneg_c8 _ _)]
          by_cases hx : x ∈ YN N
          · simp [fN, TINT_DEF_00024_indicator, hx, show TINT_LEM_00011_rpow 0 p = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)], rpow_nonneg_c8]
          · simp [fN, TINT_DEF_00024_indicator, hx]))
      have h0_int : l1IntegralR μ (fun _ : X => (0 : ℝ)) = 0 := by
        unfold l1IntegralR
        rw [l1Integral_ofReal_nonneg_eq μ _ (fun _ => le_rfl), ofReal_zero_rn, nnIntegral_zero_eq, toReal_zero_rn]
      have ht_int := hdct.2.2.2; rw [h0_int] at ht_int
      have hcont_pow : ContinuousAt (fun t : ℝ => TINT_LEM_00011_rpow (max t 0) (1 / p)) 0 := by
        have hco : ContinuousOn (fun t : ℝ => TINT_LEM_00011_rpow t (1 / p)) (Set.Ici 0) :=
          TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.1 (1 / p) (div_pos one_pos hp0)
        exact (hco.comp (continuous_id.max continuous_const).continuousOn (fun t _ => le_max_right t 0)).continuousAt (Filter.univ_mem)
      have hrew := (hcont_pow.tendsto.comp ht_int)
      simp only [max_self, show TINT_LEM_00011_rpow 0 (1 / p) = 0 by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]] at hrew
      refine hrew.congr fun N => ?_
      have hFk : Quotient.mk (lpSetoid μ (.fin p hp)) f =
          Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun fr, ⟨hrf.2.1, hrf.2.2.2 ▸ f.2.2⟩⟩ :=
        Quotient.sound (ae_mono hrf.2.2.1 fun x hx => hx.symm)
      rw [hFk, lpQuot_sub_norm_eq μ (.fin p hp) (fN N) fr (hfN_in N) ⟨hrf.2.1, hrf.2.2.2 ▸ f.2.2⟩]
      have hl1_eq : l1IntegralR μ (fun x => TINT_LEM_00011_rpow |fN N x - fr x| p) =
          (TINT_DEF_00026_nnIntegral μ (fun x => ofReal (TINT_LEM_00011_rpow |fN N x - fr x| p))).toReal :=
        l1Integral_ofReal_nonneg_eq μ _ (fun _ => rpow_nonneg_c8 _ _)
      dsimp only [Function.comp_apply]
      rw [hl1_eq, max_eq_left (TINT_DEF_00015_NNExtReal.toReal_nonneg _)]
      change TINT_LEM_00011_rpow (TINT_DEF_00026_nnIntegral μ _).toReal (1 / p) =
        (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)).toReal
      have heq_nn : (fun x => ofReal (TINT_LEM_00011_rpow |fN N x - fr x| p)) =
          fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fN N y - fr y) x)) p hp0 := funext fun x => by
        dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
      rw [heq_nn]
      cases TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (fun y => fN N y - fr y) x)) p hp0) with
      | posInf => change TINT_LEM_00011_rpow 0 (1 / p) = 0; unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
      | finite _ _ => rfl
    let ΦG := TINT_PRO_00042_dualPairing μ (.fin p hp) G
    have ht_L : Tendsto (fun N => ΦG.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩))
        atTop (nhds (ΦG.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) f))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let C := TINT_DEF_00038_opNorm ΦG + 1
      have hC : 0 < C := by dsimp [C]; linarith [TINT_DEF_00038_opNorm_nonneg ΦG]
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hnorm_t) (ε / C) (div_pos hε hC)
      refine ⟨J, fun N hN => ?_⟩
      rw [Real.dist_eq]
      let uN := Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩
      let uF := Quotient.mk (lpSetoid μ (.fin p hp)) f
      have hmap : ΦG.toFun (Np.add uN (Np.neg uF)) = ΦG.toFun uN - ΦG.toFun uF := by
        rw [ΦG.map_add, normed_neg_eq_neg_one Np, ΦG.map_smul]; ring
      have hb := TINT_DEF_00038_opNorm_bound ΦG (Np.add uN (Np.neg uF))
      rw [hmap] at hb
      have hd := hJ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (Np.norm_nonneg _)] at hd
      have hmul : C * Np.norm (Np.add uN (Np.neg uF)) < ε := by
        rw [← mul_div_cancel₀ ε (ne_of_gt hC)]; exact mul_lt_mul_of_pos_left hd hC
      exact lt_of_le_of_lt (le_trans hb (mul_le_mul_of_nonneg_right (show TINT_DEF_00038_opNorm ΦG ≤ C by linarith) (Np.norm_nonneg _))) hmul
    have ht_R : Tendsto (fun N => Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩))
        atTop (nhds (Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp)) f))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let C := TINT_DEF_00038_opNorm Λ + 1
      have hC : 0 < C := by dsimp [C]; linarith [TINT_DEF_00038_opNorm_nonneg Λ]
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hnorm_t) (ε / C) (div_pos hε hC)
      refine ⟨J, fun N hN => ?_⟩
      rw [Real.dist_eq]
      let uN := Quotient.mk (lpSetoid μ (.fin p hp)) ⟨ofRealFun (fN N), hfN_in N⟩
      let uF := Quotient.mk (lpSetoid μ (.fin p hp)) f
      have hmap : Λ.toFun (Np.add uN (Np.neg uF)) = Λ.toFun uN - Λ.toFun uF := by
        rw [Λ.map_add, normed_neg_eq_neg_one Np, Λ.map_smul]; ring
      have hb := TINT_DEF_00038_opNorm_bound Λ (Np.add uN (Np.neg uF))
      rw [hmap] at hb
      have hd := hJ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (Np.norm_nonneg _)] at hd
      have hmul : C * Np.norm (Np.add uN (Np.neg uF)) < ε := by
        rw [← mul_div_cancel₀ ε (ne_of_gt hC)]; exact mul_lt_mul_of_pos_left hd hC
      exact lt_of_le_of_lt (le_trans hb (mul_le_mul_of_nonneg_right (show TINT_DEF_00038_opNorm Λ ≤ C by linarith) (Np.norm_nonneg _))) hmul
    exact tendsto_nhds_unique ht_L (by simpa only [hmatch_N] using ht_R)
  refine ⟨G, ⟨hrep, by rw [← hiso G, hrep]⟩, fun G' ⟨hG'_eq, _⟩ =>
    lp_dual_functional_unique μ hp (fun _ => hμ) (hG'_eq.trans hrep.symm)⟩

/-- `TINT-THM-00063` (Parte 2 — caso arbitrario, `1 < p < ∞`, sin `σ`-finitud):
`Φ : L^q(μ) → (L^p(μ))*` es un isomorfismo lineal isométrico sobreyectivo. -/
theorem TINT_THM_00063_lp_dual_isometry_arbitrary {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (μ : TINT_DEF_00020_Measure M)
    {p : ℝ} (hp : 1 < p)
    (Λ : TINT_DEF_00038_BoundedLinearFunctional
      (TINT_PRO_00038_lpQuot_normedSpace μ (.fin p (le_of_lt hp)))) :
    let q := TINT_DEF_00034_conjExponent (.fin p (le_of_lt hp))
    ∃! G : TINT_DEF_00035_LpQuotient μ q,
      TINT_PRO_00042_dualPairing μ (.fin p (le_of_lt hp)) G = Λ ∧
      TINT_PRO_00038_lpQuot_norm μ q G = TINT_DEF_00038_opNorm Λ := by
  intro q
  have hp1 : 1 ≤ p := le_of_lt hp
  have hp0 : 0 < p := by linarith
  let q' := p / (p - 1)
  have hq'_gt1 : 1 < q' := by dsimp [q']; rw [lt_div_iff₀ (by linarith : 0 < p - 1)]; linarith
  have hq'_pos : 0 < q' := by linarith
  have hq_eq : q = .fin q' (le_of_lt hq'_gt1) := conj_exp_eq_of_gt_one hp
  have hmatch_q : ∀ (μ' : TINT_DEF_00020_Measure M) (r : TINT_DEF_00034_Exponent) (_ : r = .fin q' (le_of_lt hq'_gt1)) (u : X → TINT_DEF_00015_ExtReal),
      TINT_DEF_00034_lpNorm μ' r u =
        TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ' (fun x => TINT_DEF_00034_nnPow (extAbs (u x)) q' hq'_pos)) (1 / q') (div_pos one_pos hq'_pos) := by
    rintro _ _ rfl _; rfl
  -- Familia de subconjuntos medibles `σ`-finitos `Y ∈ ℳ`
  let IsSFSet : Set X → Prop := fun Y => Y ∈ M.sets ∧ ∃ hY : Y ∈ M.sets, TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ Y hY)
  have hSF_rep : ∀ (Y : Set X) (hY : Y ∈ M.sets), TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ Y hY) →
      ∃ gY : X → ℝ,
        TINT_DEF_00023_RealMeasurable M gY ∧
        (∀ x, x ∉ Y → gY x = 0) ∧
        TINT_DEF_00034_InLp μ q (ofRealFun gY) ∧
        (TINT_DEF_00034_lpNorm μ q (ofRealFun gY)).toReal ≤ TINT_DEF_00038_opNorm Λ ∧
        (∀ (f : X → TINT_DEF_00015_ExtReal) (hf : TINT_DEF_00034_InLp μ (.fin p hp1) f),
          Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
            ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x, mul_ind_in_Lp μ hp1 hY hf⟩) =
          TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * gY x)) := by
    intro Y hY hsfY
    let μY := restrictMeasure μ Y hY
    let ΛY := restrictFunctional μ hY hp1 Λ
    obtain ⟨GY, ⟨hGY_eq, hGY_n⟩, _⟩ := TINT_THM_00063_lp_dual_isometry_sigmaFinite μY hsfY hp1 ΛY
    let g0 := TINT_PRO_00037_realRep (Quotient.out GY).1
    have hrg0 := TINT_PRO_00037_finite_ae_and_realRep μY (Quotient.out GY).2
    let gY : X → ℝ := fun x => g0 x * TINT_DEF_00024_indicator Y x
    have hq_m : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g0 x)) q' hq'_pos) := by
      have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g0 x)) q' hq'_pos) =
          fun x => ofReal (TINT_LEM_00011_rpow |g0 x| q') := funext fun x => by
        dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
      rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrg0.2.1 hq'_pos) using 1
      funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
    have hnorm_eq : TINT_DEF_00034_lpNorm μ q (ofRealFun gY) = TINT_DEF_00034_lpNorm μY q (Quotient.out GY).1 := by
      rw [hmatch_q μ q hq_eq, hmatch_q μY q hq_eq]; congr 1
      have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos) =
          fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g0 x)) q' hq'_pos * TINT_DEF_00024_nnIndicator Y x :=
        funext fun x => by
          by_cases hx : x ∈ Y
          · simp [gY, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
          · simp only [gY, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
            rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 q' hq'_pos = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
      rw [hpt]; change TINT_DEF_00026_nnIntegralOn μ Y _ = _; rw [← nnIntegral_restrictMeasure μ hY hq_m]
      exact (TINT_PRO_00032_ae_invariance μY).2 (ae_mono hrg0.2.2.1 fun x hx => by rw [hx])
    have hΛY_le : TINT_DEF_00038_opNorm ΛY ≤ TINT_DEF_00038_opNorm Λ :=
      restrictFunctional_opNorm_le μ hY hp1 Λ
    refine ⟨gY, realMeasurable_mul hrg0.2.1 (realMeasurable_indicator hY),
      fun x hx => by simp [gY, TINT_DEF_00024_indicator, hx],
      ⟨realMeasurable_mul hrg0.2.1 (realMeasurable_indicator hY), hnorm_eq ▸ (Quotient.out GY).2.2⟩,
      by rw [hnorm_eq]; exact le_trans (by change TINT_PRO_00038_lpQuot_norm μY q (Quotient.mk (lpSetoid μY q) (Quotient.out GY)) ≤ _; rw [Quotient.out_eq GY, hGY_n]) hΛY_le,
      fun f hf => ?_⟩
    have hfY : TINT_DEF_00034_InLp μY (.fin p hp1) f := ⟨hf.1, lt_of_le_of_lt (by
      change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μY _) (1 / p) (div_pos one_pos hp0) ≤
        TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0)
      have hni := nnIntegral_ext_of_le (μ := μY) (ν := μ) (fun E hE => measure_mono_rn μ (M.inter_mem hE hY) hE Set.inter_subset_left)
        (f := fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0)
      cases h1 : TINT_DEF_00026_nnIntegral μY (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0) with
      | posInf => rw [h1] at hni; rw [le_antisymm (le_posInf _) hni]
      | finite r1 hr1 =>
        cases h2 : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (f x)) p hp0) with
        | posInf => exact le_posInf _
        | finite r2 hr2 => rw [h1, h2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hp0) hni) hf.2⟩
    have happ := congrArg (fun φ : TINT_DEF_00038_BoundedLinearFunctional _ =>
      φ.toFun (Quotient.mk (lpSetoid μY (.fin p hp1)) ⟨f, hfY⟩)) hGY_eq
    have hL : (TINT_PRO_00042_dualPairing μY (.fin p hp1) GY).toFun (Quotient.mk (lpSetoid μY (.fin p hp1)) ⟨f, hfY⟩) =
        TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * gY x) := by
      conv_lhs => rw [← Quotient.out_eq GY]
      rw [dualPairing_eval_mk]
      have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
      have hrm := realMeasurable_mul hrf.2.1 hrg0.2.1
      unfold TINT_DEF_00028_l1Integral
      dsimp only [ofRealFun, μY]
      rw [nnIntegral_restrictMeasure μ hY (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.1,
          nnIntegral_restrictMeasure μ hY (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.2.1]
      unfold TINT_DEF_00026_nnIntegralOn
      congr 1 <;> congr 1 <;> congr 1 <;> funext x <;>
        (by_cases hx : x ∈ Y
         · simp [gY, g0, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite]
         · simp [gY, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite, zero_def])
    exact happ.symm.trans hL
  -- Sea `S := sup {‖g_Y‖_q : Y ∈ ℳ σ-finito} ∈ [0, ‖Λ‖]`
  let vals : Set ℝ := { r | ∃ (Y : Set X) (hY : Y ∈ M.sets) (hsf : TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ Y hY))
    (gY : X → ℝ), TINT_DEF_00034_InLp μ q (ofRealFun gY) ∧
    (∀ x, x ∉ Y → gY x = 0) ∧
    (∀ (f : X → TINT_DEF_00015_ExtReal) (hf : TINT_DEF_00034_InLp μ (.fin p hp1) f),
      Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
        ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x, mul_ind_in_Lp μ hp1 hY hf⟩) =
      TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * gY x)) ∧
    r = (TINT_DEF_00034_lpNorm μ q (ofRealFun gY)).toReal }
  have hvals_ne : vals.Nonempty := by
    have hsf0 : TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ ∅ M.empty_mem) :=
      ⟨fun _ => Set.univ, fun _ => M.univ_mem, Set.iUnion_const _, fun _ => by
        change μ (Set.univ ∩ ∅) < posInf; simp [μ.empty]; exact finite_lt_posInf 0 le_rfl⟩
    obtain ⟨g0, _, hg0_out, hg0_lp, _, hg0_rep⟩ := hSF_rep ∅ M.empty_mem hsf0
    exact ⟨_, ∅, M.empty_mem, hsf0, g0, hg0_lp, hg0_out, hg0_rep, rfl⟩
  have hvals_bd_op : ∀ r ∈ vals, r ≤ TINT_DEF_00038_opNorm Λ := fun _ ⟨Y, hY, hsfY, gY, hgY_lp, hgY_out, hgY_rep, hr⟩ => by
    obtain ⟨gY', _, hgY'_out, hgY'_lp, hgY'_le, hgY'_rep⟩ := hSF_rep Y hY hsfY
    have heq_cls : Quotient.mk (lpSetoid (restrictMeasure μ Y hY) q) ⟨ofRealFun gY,
        ⟨hgY_lp.1, lt_of_le_of_lt (by
          rw [hmatch_q _ q hq_eq, hmatch_q _ q hq_eq]
          have hni := nnIntegral_ext_of_le (μ := restrictMeasure μ Y hY) (ν := μ)
            (fun E hE => measure_mono_rn μ (M.inter_mem hE hY) hE Set.inter_subset_left)
            (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos)
          cases h1 : TINT_DEF_00026_nnIntegral (restrictMeasure μ Y hY) _ with
          | posInf => rw [h1] at hni; rw [le_antisymm (le_posInf _) hni]
          | finite r1 hr1 =>
            cases h2 : TINT_DEF_00026_nnIntegral μ _ with
            | posInf => exact le_posInf _
            | finite r2 hr2 => rw [h1, h2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hq'_pos) hni) hgY_lp.2⟩⟩ =
        Quotient.mk (lpSetoid (restrictMeasure μ Y hY) q) ⟨ofRealFun gY',
        ⟨hgY'_lp.1, lt_of_le_of_lt (by
          rw [hmatch_q _ q hq_eq, hmatch_q _ q hq_eq]
          have hni := nnIntegral_ext_of_le (μ := restrictMeasure μ Y hY) (ν := μ)
            (fun E hE => measure_mono_rn μ (M.inter_mem hE hY) hE Set.inter_subset_left)
            (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY' x)) q' hq'_pos)
          cases h1 : TINT_DEF_00026_nnIntegral (restrictMeasure μ Y hY) _ with
          | posInf => rw [h1] at hni; rw [le_antisymm (le_posInf _) hni]
          | finite r1 hr1 =>
            cases h2 : TINT_DEF_00026_nnIntegral μ _ with
            | posInf => exact le_posInf _
            | finite r2 hr2 => rw [h1, h2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hq'_pos) hni) hgY'_lp.2⟩⟩ := by
      have hff : ∀ (f : X → TINT_DEF_00015_ExtReal), TINT_DEF_00034_InLp (restrictMeasure μ Y hY) (.fin p hp1) f →
          let fext : X → TINT_DEF_00015_ExtReal := ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x
          TINT_DEF_00034_InLp μ (.fin p hp1) fext ∧
          (∀ (g : X → ℝ), TINT_DEF_00023_RealMeasurable M g → (∀ x, x ∉ Y → g x = 0) →
            TINT_DEF_00028_l1Integral (restrictMeasure μ Y hY) (ofRealFun fun x => TINT_PRO_00037_realRep f x * g x) =
            TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep fext x * g x)) := fun f hf => by
        let fext : X → TINT_DEF_00015_ExtReal := ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Y x
        have hrf := TINT_PRO_00037_finite_ae_and_realRep (restrictMeasure μ Y hY) hf
        have hm_p : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0) := by
          have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0) =
              fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f x| p) := funext fun x => by
            dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
          rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf.2.1 hp0) using 1
          funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
        refine ⟨⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator hY), ?_⟩, fun g hg hg_out => ?_⟩
        · have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (fext x)) p hp0) =
              fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) p hp0 * TINT_DEF_00024_nnIndicator Y x :=
            funext fun x => by
              by_cases hx : x ∈ Y
              · simp [fext, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
              · simp only [fext, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
          change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf
          rw [hpt]; change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegralOn μ Y _) (1 / p) (div_pos one_pos hp0) < posInf; rw [← nnIntegral_restrictMeasure μ hY hm_p,
              (TINT_PRO_00032_ae_invariance (restrictMeasure μ Y hY)).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])]
          exact hf.2
        · have hrm := realMeasurable_mul hrf.2.1 hg
          unfold TINT_DEF_00028_l1Integral
          dsimp only [ofRealFun]
          rw [nnIntegral_restrictMeasure μ hY (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.1,
              nnIntegral_restrictMeasure μ hY (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.2.1]
          unfold TINT_DEF_00026_nnIntegralOn
          congr 1 <;> congr 1 <;> congr 1 <;> funext x <;>
            (by_cases hx : x ∈ Y
             · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, Chapter6.DominatedConvergence.extToReal]
             · simp [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, hg_out, extPosPart_finite, extNegPart_finite, zero_def])
      have hres_q : ∀ (g : X → ℝ), TINT_DEF_00034_InLp μ q (ofRealFun g) →
          TINT_DEF_00034_InLp (restrictMeasure μ Y hY) q (ofRealFun g) := fun g hg =>
        ⟨hg.1, lt_of_le_of_lt (by
          rw [hmatch_q _ q hq_eq, hmatch_q _ q hq_eq]
          have hni := nnIntegral_ext_of_le (μ := restrictMeasure μ Y hY) (ν := μ)
            (fun E hE => measure_mono_rn μ (M.inter_mem hE hY) hE Set.inter_subset_left)
            (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos)
          cases h1 : TINT_DEF_00026_nnIntegral (restrictMeasure μ Y hY) _ with
          | posInf => rw [h1] at hni; rw [le_antisymm (le_posInf _) hni]
          | finite r1 hr1 =>
            cases h2 : TINT_DEF_00026_nnIntegral μ _ with
            | posInf => exact le_posInf _
            | finite r2 hr2 => rw [h1, h2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hq'_pos) hni) hg.2⟩
      have hheq := lp_dual_functional_unique (restrictMeasure μ Y hY) hp1 (fun h1 => by linarith)
        (G1 := Quotient.mk (lpSetoid (restrictMeasure μ Y hY) q) ⟨ofRealFun gY, hres_q gY hgY_lp⟩)
        (G2 := Quotient.mk (lpSetoid (restrictMeasure μ Y hY) q) ⟨ofRealFun gY', hres_q gY' hgY'_lp⟩)
        (functional_ext fun F => by
        induction F using Quotient.inductionOn with | h f =>
        rw [dualPairing_eval_mk, dualPairing_eval_mk]
        obtain ⟨hfext, heq_int⟩ := hff f.1 f.2
        have h1 := heq_int gY hgY_lp.1 hgY_out
        have h2 := heq_int gY' hgY'_lp.1 hgY'_out
        have hrep_eq : ∀ (g : X → ℝ),
            (∀ (u : X → TINT_DEF_00015_ExtReal) (hu : TINT_DEF_00034_InLp μ (.fin p hp1) u),
              Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
                ⟨ofRealFun fun x => TINT_PRO_00037_realRep u x * TINT_DEF_00024_indicator Y x, mul_ind_in_Lp μ hp1 hY hu⟩) =
              TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep u x * g x)) →
            TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep (ofRealFun fun y => TINT_PRO_00037_realRep f.1 y * TINT_DEF_00024_indicator Y y) x * g x) =
            Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
              ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator Y x, hfext⟩) := fun g hrg => by
          rw [← hrg _ hfext]
          congr 1; apply Quotient.sound; refine ae_of_all_rn μ fun x => ?_
          by_cases hx : x ∈ Y
          · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; rfl
          · simp [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, hx]
        have hrfY := TINT_PRO_00037_finite_ae_and_realRep (restrictMeasure μ Y hY) f.2
        have hl1 : TINT_DEF_00028_l1Integral (restrictMeasure μ Y hY) (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep (ofRealFun gY) x) =
            TINT_DEF_00028_l1Integral (restrictMeasure μ Y hY) (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * gY x) := rfl
        have hl2 : TINT_DEF_00028_l1Integral (restrictMeasure μ Y hY) (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep (ofRealFun gY') x) =
            TINT_DEF_00028_l1Integral (restrictMeasure μ Y hY) (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * gY' x) := rfl
        rw [hl1, hl2, h1, h2, hrep_eq gY hgY_rep, hrep_eq gY' hgY'_rep])
      exact hheq
    have hae_eq : TINT_DEF_00027_AlmostEverywhere μ (fun x => gY x = gY' x) := by
      have haeY : TINT_DEF_00027_AlmostEverywhere (restrictMeasure μ Y hY) (fun x => ofRealFun gY x = ofRealFun gY' x) :=
        Quotient.exact heq_cls
      obtain ⟨Z, hZ, hμZY, hZeq⟩ := haeY
      refine ⟨Z ∩ Y, M.inter_mem hZ hY, hμZY, fun x hx => ?_⟩
      by_cases hxY : x ∈ Y
      · have hxZ : x ∉ Z := fun h => hx ⟨h, hxY⟩
        exact congrArg Chapter6.DominatedConvergence.extToReal (hZeq x hxZ)
      · change gY x = gY' x; rw [hgY_out x hxY, hgY'_out x hxY]
    have hnorm_eq : TINT_DEF_00034_lpNorm μ q (ofRealFun gY) = TINT_DEF_00034_lpNorm μ q (ofRealFun gY') := by
      rw [hmatch_q μ q hq_eq, hmatch_q μ q hq_eq]; congr 1
      exact (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae_eq fun x hx => by
        change TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite (gY x))) q' hq'_pos =
          TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite (gY' x))) q' hq'_pos
        rw [show gY x = gY' x from hx])
    rw [hr, hnorm_eq]; exact hgY'_le
  have hvals_bdd : BddAbove vals := ⟨TINT_DEF_00038_opNorm Λ, hvals_bd_op⟩
  let S := sSup vals
  have hS_nn : 0 ≤ S := by
    obtain ⟨r0, hr0⟩ := hvals_ne
    have h0 : 0 ≤ r0 := by
      obtain ⟨_, _, _, _, _, _, _, hr0_eq⟩ := hr0
      rw [hr0_eq]; exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
    exact le_trans h0 (le_csSup hvals_bdd hr0)
  have hS_le : S ≤ TINT_DEF_00038_opNorm Λ := csSup_le hvals_ne hvals_bd_op
  -- Por `AC_omega`, elegir `Y_k` `σ`-finitos con `‖g_{Y_k}‖_q ≥ S - 1/(k+1)` y poner `Y := ⋃_k Y_k`
  have hpick : ∀ k : ℕ, ∃ (Yk : Set X) (hYk : Yk ∈ M.sets),
      TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ Yk hYk) ∧
      ∃ gYk : X → ℝ, TINT_DEF_00034_InLp μ q (ofRealFun gYk) ∧
        (∀ x, x ∉ Yk → gYk x = 0) ∧
        (∀ (f : X → TINT_DEF_00015_ExtReal) (hf : TINT_DEF_00034_InLp μ (.fin p hp1) f),
          Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
            ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator Yk x, mul_ind_in_Lp μ hp1 hYk hf⟩) =
          TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * gYk x)) ∧
        S - 1 / ((k : ℝ) + 1) ≤ (TINT_DEF_00034_lpNorm μ q (ofRealFun gYk)).toReal := fun k => by
    obtain ⟨r, ⟨Yk, hYk, hsfk, gk, hgk_lp, hgk_out, hgk_rep, hr_eq⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hvals_ne (show S - 1 / ((k : ℝ) + 1) < S by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact ⟨Yk, hYk, hsfk, gk, hgk_lp, hgk_out, hgk_rep, le_of_lt (hr_eq ▸ hlt)⟩
  choose Yk hYk_m hYk_sf gYk hgYk_lp hgYk_out hgYk_rep hgYk_ge using hpick
  let Y : Set X := ⋃ k : ℕ, Yk k
  have hY_m : Y ∈ M.sets := M.iUnion_mem Yk hYk_m
  have hY_sf : TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ Y hY_m) := by
    choose Ak hAk_m hAk_U hAk_f using hYk_sf
    let φ := TINT_THM_00022_cantorEquiv.symm
    let B : ℕ → Set X := fun n => match n with
      | 0 => Yᶜ
      | m + 1 => Ak (φ m).1 (φ m).2 ∩ Yk (φ m).1
    refine ⟨B, fun n => by
      cases n with
      | zero => exact M.compl_mem hY_m
      | succ m => exact M.inter_mem (hAk_m _ _) (hYk_m _),
      by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
         by_cases hxY : x ∈ Y
         · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxY
           obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp (hAk_U k) x)
           exact ⟨φ.symm (k, j) + 1, by simpa [B] using ⟨hxj, hxk⟩⟩
         · exact ⟨0, hxY⟩,
      fun n => by
        cases n with
        | zero =>
          change μ (Yᶜ ∩ Y) < posInf; simp [Set.compl_inter_self, μ.empty]; exact finite_lt_posInf 0 le_rfl
        | succ m =>
          change μ (Ak (φ m).1 (φ m).2 ∩ Yk (φ m).1 ∩ Y) < posInf
          exact lt_of_le_of_lt (measure_mono_rn μ
            (M.inter_mem (M.inter_mem (hAk_m _ _) (hYk_m _)) hY_m)
            (M.inter_mem (hAk_m _ _) (hYk_m _)) Set.inter_subset_left) (hAk_f _ _)⟩
  obtain ⟨gY, hgY_m, hgY_out, hgY_lp, hgY_le, hgY_rep⟩ := hSF_rep Y hY_m hY_sf
  -- Conclusión: `Φ([g_Y]) = Λ`
  let G : TINT_DEF_00035_LpQuotient μ q := Quotient.mk (lpSetoid μ q) ⟨ofRealFun gY, hgY_lp⟩
  have hrep : TINT_PRO_00042_dualPairing μ (.fin p hp1) G = Λ := by
    have h_ae_sub : ∀ (A B : Set X) (hA : A ∈ M.sets) (hB : B ∈ M.sets)
        (hsfA : TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ A hA))
        (hsfB : TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ B hB))
        (hAB : A ⊆ B) (gA gB : X → ℝ),
        TINT_DEF_00023_RealMeasurable M gA → TINT_DEF_00023_RealMeasurable M gB →
        (∀ x, x ∉ A → gA x = 0) → (∀ x, x ∉ B → gB x = 0) →
        TINT_DEF_00034_InLp μ q (ofRealFun gA) → TINT_DEF_00034_InLp μ q (ofRealFun gB) →
        (∀ (f : X → TINT_DEF_00015_ExtReal) (hf : TINT_DEF_00034_InLp μ (.fin p hp1) f),
          Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
            ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator A x, mul_ind_in_Lp μ hp1 hA hf⟩) =
          TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * gA x)) →
        (∀ (f : X → TINT_DEF_00015_ExtReal) (hf : TINT_DEF_00034_InLp μ (.fin p hp1) f),
          Λ.toFun (Quotient.mk (lpSetoid μ (.fin p hp1))
            ⟨ofRealFun fun x => TINT_PRO_00037_realRep f x * TINT_DEF_00024_indicator B x, mul_ind_in_Lp μ hp1 hB hf⟩) =
          TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep f x * gB x)) →
        TINT_DEF_00027_AlmostEverywhere μ (fun x => x ∈ A → gA x = gB x) := by
      intro A B hA hB hsfA hsfB hAB gA gB hgAm hgBm hgAo hgBo hgAlp hgBlp hrepA hrepB
      let gBA : X → ℝ := fun x => gB x * TINT_DEF_00024_indicator A x
      have hgBA_lp : TINT_DEF_00034_InLp μ q (ofRealFun gBA) :=
        ⟨realMeasurable_mul hgBm (realMeasurable_indicator hA), by
          rw [hmatch_q μ q hq_eq]
          have hfinB : TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gB x)) q' hq'_pos)) (1 / q') (div_pos one_pos hq'_pos) < posInf := by
            have h := hgBlp.2; rwa [hmatch_q μ q hq_eq] at h
          exact lt_of_le_of_lt (by
            have hle := (TINT_PRO_00032_mono_homog_null μ
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gBA x)) q' hq'_pos)
              (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gB x)) q' hq'_pos)).1 fun x => by
              by_cases hx : x ∈ A
              · simp only [gBA, ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
              · simp only [gBA, ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 q' hq'_pos = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _
            cases h1 : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gBA x)) q' hq'_pos) with
            | posInf => rw [h1] at hle; rw [le_antisymm (le_posInf _) hle]
            | finite r1 hr1 =>
              cases h2 : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gB x)) q' hq'_pos) with
              | posInf => exact le_posInf _
              | finite r2 hr2 => rw [h1, h2] at hle; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hq'_pos) hle) hfinB⟩
      have hres_lp : ∀ (g : X → ℝ), TINT_DEF_00034_InLp μ q (ofRealFun g) →
          TINT_DEF_00034_InLp (restrictMeasure μ A hA) q (ofRealFun g) := fun g hg =>
        ⟨hg.1, lt_of_le_of_lt (by
          rw [hmatch_q _ q hq_eq, hmatch_q _ q hq_eq]
          have hni := nnIntegral_ext_of_le (μ := restrictMeasure μ A hA) (ν := μ)
            (fun E hE => measure_mono_rn μ (M.inter_mem hE hA) hE Set.inter_subset_left)
            (f := fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun g x)) q' hq'_pos)
          cases h1 : TINT_DEF_00026_nnIntegral (restrictMeasure μ A hA) _ with
          | posInf => rw [h1] at hni; rw [le_antisymm (le_posInf _) hni]
          | finite r1 hr1 =>
            cases h2 : TINT_DEF_00026_nnIntegral μ _ with
            | posInf => exact le_posInf _
            | finite r2 hr2 => rw [h1, h2] at hni; exact rpow_mono_c8 hr1 hr2 (div_pos one_pos hq'_pos) hni) hg.2⟩
      have heq_cls := lp_dual_functional_unique (restrictMeasure μ A hA) hp1 (fun h1 => by linarith)
        (G1 := Quotient.mk (lpSetoid (restrictMeasure μ A hA) q) ⟨ofRealFun gA, hres_lp gA hgAlp⟩)
        (G2 := Quotient.mk (lpSetoid (restrictMeasure μ A hA) q) ⟨ofRealFun gBA, hres_lp gBA hgBA_lp⟩)
        (functional_ext fun F => by
        induction F using Quotient.inductionOn with | h f =>
        rw [dualPairing_eval_mk, dualPairing_eval_mk]
        have hrf := TINT_PRO_00037_finite_ae_and_realRep (restrictMeasure μ A hA) f.2
        have hrf_m : TINT_DEF_00023_RealMeasurable M (TINT_PRO_00037_realRep f.1) := hrf.2.1
        let fA : X → TINT_DEF_00015_ExtReal := ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator A x
        have hfA_lp : TINT_DEF_00034_InLp μ (.fin p hp1) fA := by
          have hm_p : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) := by
            have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0) =
                fun x => ofReal (TINT_LEM_00011_rpow |TINT_PRO_00037_realRep f.1 x| p) := funext fun x => by
              dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
            rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hrf_m hp0) using 1
            funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
          refine ⟨realMeasurable_mul hrf_m (realMeasurable_indicator hA), ?_⟩
          have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (fA x)) p hp0) =
              fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f.1) x)) p hp0 * TINT_DEF_00024_nnIndicator A x :=
            funext fun x => by
              by_cases hx : x ∈ A
              · simp [fA, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx]
              · simp only [fA, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                exact ext_finite (by unfold TINT_LEM_00011_rpow; simp only [max_self]; rw [if_neg (lt_irrefl 0)])
          change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / p) (div_pos one_pos hp0) < posInf
          rw [hpt]; change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegralOn μ A _) (1 / p) (div_pos one_pos hp0) < posInf; rw [← nnIntegral_restrictMeasure μ hA hm_p,
              (TINT_PRO_00032_ae_invariance (restrictMeasure μ A hA)).2 (ae_mono hrf.2.2.1 fun x hx => by rw [hx])]
          exact f.2.2
        have hl_eq : ∀ (g : X → ℝ), TINT_DEF_00023_RealMeasurable M g →
            TINT_DEF_00028_l1Integral (restrictMeasure μ A hA) (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep (ofRealFun g) x) =
            TINT_DEF_00028_l1Integral μ (ofRealFun fun x => TINT_PRO_00037_realRep fA x * g x) := fun g hgm => by
          have hrm := realMeasurable_mul hrf_m hgm
          change TINT_DEF_00028_l1Integral (restrictMeasure μ A hA) (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * g x) = _
          unfold TINT_DEF_00028_l1Integral
          dsimp only [ofRealFun]
          rw [nnIntegral_restrictMeasure μ hA (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.1,
              nnIntegral_restrictMeasure μ hA (TINT_PRO_00030_algebra M hrm hrm).2.2.2.2.2.1]
          unfold TINT_DEF_00026_nnIntegralOn
          congr 1 <;> congr 1 <;> congr 1 <;> funext x <;>
            (by_cases hx : x ∈ A
             · simp [fA, TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite, Chapter6.DominatedConvergence.extToReal]
             · simp [fA, TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hx, extPosPart_finite, extNegPart_finite, zero_def, Chapter6.DominatedConvergence.extToReal])
        rw [hl_eq gA hgAm, hl_eq gBA (realMeasurable_mul hgBm (realMeasurable_indicator hA))]
        have h1 := hrepA fA hfA_lp
        have h2 := hrepB fA hfA_lp
        have hc1 : (fun x => TINT_PRO_00037_realRep fA x * TINT_DEF_00024_indicator A x) =
            fun x => TINT_PRO_00037_realRep fA x * TINT_DEF_00024_indicator B x := funext fun x => by
          by_cases hxA : x ∈ A
          · simp [TINT_DEF_00024_indicator, hxA, hAB hxA]
          · simp only [fA, TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_neg hxA, mul_zero]; exact (zero_mul _).symm
        have hc3 : (fun x => TINT_PRO_00037_realRep fA x * gB x) = fun x => TINT_PRO_00037_realRep fA x * gBA x := funext fun x => by
          by_cases hxA : x ∈ A
          · simp only [fA, gBA, TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_pos hxA, mul_one]
          · simp only [fA, gBA, TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, if_neg hxA, mul_zero]
            exact zero_mul _
        rw [← hc3, ← h2, ← h1]
        congr 1; apply Quotient.sound; exact ae_of_all_rn μ fun x => congrArg TINT_DEF_00015_ExtReal.finite (congrFun hc1 x))
      obtain ⟨Z, hZ, hμZA, hZeq⟩ := Quotient.exact heq_cls
      refine ⟨Z ∩ A, M.inter_mem hZ hA, hμZA, fun x hx hxA => ?_⟩
      have hxZ : x ∉ Z := fun h => hx ⟨h, hxA⟩
      have hEq := congrArg Chapter6.DominatedConvergence.extToReal (hZeq x hxZ)
      change gA x = gBA x at hEq
      rw [hEq]; simp [gBA, TINT_DEF_00024_indicator, hxA]
    -- Demostrar `‖g_Y‖_q = S` usando `Y_k ⊆ Y` directamente
    have hgY_eq_S : (TINT_DEF_00034_lpNorm μ q (ofRealFun gY)).toReal = S := by
      refine le_antisymm (le_csSup hvals_bdd ⟨Y, hY_m, hY_sf, gY, hgY_lp, hgY_out, hgY_rep, rfl⟩) ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hae_k := h_ae_sub (Yk k) Y (hYk_m k) hY_m (hYk_sf k) hY_sf (Set.subset_iUnion Yk k)
        (gYk k) gY (hgYk_lp k).1 hgY_m (hgYk_out k) hgY_out (hgYk_lp k) hgY_lp (hgYk_rep k) hgY_rep
      have hle_int : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (gYk k) x)) q' hq'_pos) ≤
          TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos) :=
        (TINT_PRO_00032_ae_invariance μ).1 (ae_mono hae_k fun x hx => by
          by_cases hxY : x ∈ Yk k
          · change TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite (gYk k x))) q' hq'_pos ≤
              TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite (gY x))) q' hq'_pos
            rw [show gYk k x = gY x from hx hxY]
          · simp only [hgYk_out k x hxY, ofRealFun, extAbs_fin, abs_zero]
            rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 q' hq'_pos = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _)
      have hfin_k : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (gYk k) x)) q' hq'_pos) < posInf := by
        have h := (hgYk_lp k).2; rw [hmatch_q μ q hq_eq] at h
        exact (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mp h
      have hfin_Y : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos) < posInf := by
        have h := hgY_lp.2; rw [hmatch_q μ q hq_eq] at h
        exact (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mp h
      have hnorm_le : (TINT_DEF_00034_lpNorm μ q (ofRealFun (gYk k))).toReal ≤ (TINT_DEF_00034_lpNorm μ q (ofRealFun gY)).toReal := by
        obtain ⟨rk, hrk, hrke⟩ := (lt_posInf_iff_exists_finite _).mp hfin_k
        obtain ⟨rY, hrY, hrYe⟩ := (lt_posInf_iff_exists_finite _).mp hfin_Y
        rw [hmatch_q μ q hq_eq, hmatch_q μ q hq_eq, hrke, hrYe]
        rw [hrke, hrYe] at hle_int
        exact rpow_mono_c8 hrk hrY (div_pos one_pos hq'_pos) hle_int
      have h1k : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hk]
      linarith [hgYk_ge k]
    -- Evaluar `Φ([g_Y])([f]) = Λ([f])` para cualquier `[f] ∈ L^p(μ)`
    refine functional_ext fun F => ?_
    induction F using Quotient.inductionOn with | h f =>
    rw [dualPairing_eval_mk]
    let fr := TINT_PRO_00037_realRep f.1
    have hrf := TINT_PRO_00037_finite_ae_and_realRep μ f.2
    let Zm : ℕ → Set X := fun m => { x | 1 / ((m : ℝ) + 1) ≤ |fr x| }
    let Z : Set X := ⋃ m, Zm m
    have hZm_m : ∀ m, Zm m ∈ M.sets := fun m => by
      convert nnMeasurable_le_set_rn (nnMeasurable_const_rn M (ofReal (1 / ((m : ℝ) + 1))))
        (nnMeasurable_extAbs hrf.2.1) using 1
      ext x; simp only [Zm, Set.mem_setOf_eq, extAbs_fin,
        ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1)), ofReal_of_nonneg (abs_nonneg _)]; rfl
    have hZ_m : Z ∈ M.sets := M.iUnion_mem Zm hZm_m
    have hZm_fin : ∀ m, μ (Zm m) < posInf := fun m => by
      have hcp : 0 < TINT_LEM_00011_rpow (1 / ((m : ℝ) + 1)) p := rpow_pos_c8 (by positivity) p
      have hle := (TINT_PRO_00032_mono_homog_null μ
        (fun x => ofReal (TINT_LEM_00011_rpow (1 / ((m : ℝ) + 1)) p) * TINT_DEF_00024_nnIndicator (Zm m) x)
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0)).1 fun x => by
        show ofReal (TINT_LEM_00011_rpow (1 / ((m : ℝ) + 1)) p) * TINT_DEF_00024_nnIndicator (Zm m) x ≤
          TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0
        by_cases hx : x ∈ Zm m
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, ofRealFun, extAbs_fin,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (le_of_lt hcp)]
          exact rpow_mono_c8 (by positivity) (abs_nonneg _) hp0 hx
        · simp [TINT_DEF_00024_nnIndicator, hx]
      rw [(TINT_PRO_00032_mono_homog_null μ
        (fun x => TINT_DEF_00024_nnIndicator (Zm m) x)
        (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0)).2.2.1 _ (le_of_lt hcp), nnIntegral_indicator_eq μ (hZm_m m)] at hle
      have hfp : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun fr x)) p hp0) < posInf := by
        have h := f.2.2; rw [← hrf.2.2.2] at h
        exact (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp h
      rcases lt_or_eq_of_le (le_posInf (μ (Zm m))) with hlt | hinf
      · exact hlt
      · exfalso; rw [hinf, ofReal_of_nonneg (le_of_lt hcp)] at hle
        have hmul_inf : finite (TINT_LEM_00011_rpow (1 / ((m : ℝ) + 1)) p) (le_of_lt hcp) * posInf = posInf := by
          show (if TINT_LEM_00011_rpow (1 / ((m : ℝ) + 1)) p = 0 then (0 : TINT_DEF_00015_NNExtReal) else posInf) = posInf
          exact if_neg (ne_of_gt hcp)
        rw [hmul_inf] at hle; exact not_lt_of_ge hle hfp
    let W := Y ∪ Z
    have hW_m : W ∈ M.sets := M.union_mem hY_m hZ_m
    have hW_sf : TINT_DEF_00020_IsSigmaFinite (restrictMeasure μ W hW_m) := by
      obtain ⟨A1, hA1m, hA1U, hA1f⟩ := hY_sf
      let B : ℕ → Set X := fun n => match n with
        | 0 => Wᶜ
        | n + 1 => if n % 2 = 0 then A1 (n / 2) ∩ Y else Zm (n / 2)
      refine ⟨B, fun n => by
        cases n with
        | zero => exact M.compl_mem hW_m
        | succ m => dsimp only [B]; split_ifs; exact M.inter_mem (hA1m _) hY_m; exact hZm_m _,
        by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
           by_cases hxW : x ∈ W
           · rcases hxW with hxY | hxZ
             · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hA1U x)
               refine ⟨2 * j + 1, ?_⟩; dsimp [B]; rw [if_pos (by omega), show (2 * j) / 2 = j by omega]; exact ⟨hj, hxY⟩
             · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxZ
               refine ⟨2 * j + 2, ?_⟩; dsimp [B]; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]; exact hj
           · exact ⟨0, hxW⟩,
        fun n => by
          cases n with
          | zero => change μ (Wᶜ ∩ W) < posInf; simp [Set.compl_inter_self, μ.empty]; exact finite_lt_posInf 0 le_rfl
          | succ m =>
            dsimp [B]; split_ifs
            · change μ (A1 (m / 2) ∩ Y ∩ W) < posInf
              exact lt_of_le_of_lt (measure_mono_rn μ (M.inter_mem (M.inter_mem (hA1m _) hY_m) hW_m)
                (M.inter_mem (hA1m _) hY_m) Set.inter_subset_left) (hA1f _)
            · change μ (Zm (m / 2) ∩ W) < posInf
              exact lt_of_le_of_lt (measure_mono_rn μ (M.inter_mem (hZm_m _) hW_m) (hZm_m _) Set.inter_subset_left) (hZm_fin _)⟩
    obtain ⟨gW, hgWm, hgWo, hgWlp, _, hgWrep⟩ := hSF_rep W hW_m hW_sf
    have hae_YW : TINT_DEF_00027_AlmostEverywhere μ (fun x => x ∈ Y → gY x = gW x) :=
      h_ae_sub Y W hY_m hW_m hY_sf hW_sf Set.subset_union_left gY gW hgY_m hgWm hgY_out hgWo hgY_lp hgWlp hgY_rep hgWrep
    have hsplit_q : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) =
        TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos) +
        TINT_DEF_00026_nnIntegralOn μ (W \ Y) (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) := by
      have hqm : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) := by
        have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) =
            fun x => ofReal (TINT_LEM_00011_rpow |gW x| q') := funext fun x => by
          dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
        rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hgWm hq'_pos) using 1
        funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)]
      have hpt : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) =
          fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos * TINT_DEF_00024_nnIndicator Y x +
            TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (W \ Y) x :=
        funext fun x => by
          by_cases hxY : x ∈ Y
          · simp [TINT_DEF_00024_nnIndicator, hxY]
          · by_cases hxW : x ∈ W
            · simp [TINT_DEF_00024_nnIndicator, hxY, hxW]
            · simp only [hgWo x hxW, ofRealFun, extAbs_fin, abs_zero, TINT_DEF_00024_nnIndicator, if_neg hxY, mul_zero]
              rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 q' hq'_pos = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]
              simp only [zero_mul, add_zero]
      conv_lhs => rw [hpt]
      rw [(TINT_COR_00007_add_and_linear μ (nnMeasurable_mul hqm (nnMeasurable_nnIndicator hY_m))
            (nnMeasurable_mul hqm (nnMeasurable_nnIndicator (M.sdiff_mem hW_m hY_m)))).1]
      congr 1; exact (TINT_PRO_00032_ae_invariance μ).2 (ae_mono hae_YW fun x hx => by
        by_cases hxY : x ∈ Y
        · simp only [TINT_DEF_00024_nnIndicator, if_pos hxY, mul_one]
          change TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite (gW x))) q' hq'_pos =
            TINT_DEF_00034_nnPow (extAbs (TINT_DEF_00015_ExtReal.finite (gY x))) q' hq'_pos
          rw [(hx hxY).symm]
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hxY, mul_zero, hgY_out x hxY, ofRealFun, extAbs_fin, abs_zero]
          exact (ext_finite (by unfold TINT_LEM_00011_rpow; simp only [max_self]; rw [if_neg (lt_irrefl 0)])).symm)
    have hW_le_S : (TINT_DEF_00034_lpNorm μ q (ofRealFun gW)).toReal ≤ S :=
      le_csSup hvals_bdd ⟨W, hW_m, hW_sf, gW, hgWlp, hgWo, hgWrep, rfl⟩
    have hfinW : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) < posInf := by
      have h := hgWlp.2; rw [hmatch_q μ q hq_eq] at h
      exact (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mp h
    have hfinY : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos) < posInf := by
      have h := hgY_lp.2; rw [hmatch_q μ q hq_eq] at h
      exact (nnPow_lt_posInf_iff _ (div_pos one_pos hq'_pos)).mp h
    have hrem0 : TINT_DEF_00026_nnIntegralOn μ (W \ Y) (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) = 0 := by
      have hle_q : TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) ≤
          TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gY x)) q' hq'_pos) := by
        obtain ⟨rW, hrW, hrWe⟩ := (lt_posInf_iff_exists_finite _).mp hfinW
        obtain ⟨rY, hrY, hrYe⟩ := (lt_posInf_iff_exists_finite _).mp hfinY
        rw [hrWe, hrYe]; show rW ≤ rY
        have hW_n : (TINT_DEF_00034_lpNorm μ q (ofRealFun gW)).toReal = TINT_LEM_00011_rpow rW (1 / q') := by
          rw [hmatch_q μ q hq_eq, hrWe]; rfl
        have hY_n : (TINT_DEF_00034_lpNorm μ q (ofRealFun gY)).toReal = TINT_LEM_00011_rpow rY (1 / q') := by
          rw [hmatch_q μ q hq_eq, hrYe]; rfl
        have hmp : TINT_LEM_00011_rpow rW (1 / q') ≤ TINT_LEM_00011_rpow rY (1 / q') := by
          linarith [hgY_eq_S, hW_le_S, hW_n, hY_n]
        have := rpow_mono_c8 (rpow_nonneg_c8 rW (1 / q')) (rpow_nonneg_c8 rY (1 / q')) hq'_pos hmp
        rwa [rpow_mul_c8 hrW (div_pos one_pos hq'_pos) hq'_pos, one_div_mul_cancel (ne_of_gt hq'_pos), rpow_one_right_c8 hrW,
             rpow_mul_c8 hrY (div_pos one_pos hq'_pos) hq'_pos, one_div_mul_cancel (ne_of_gt hq'_pos), rpow_one_right_c8 hrY] at this
      rw [hsplit_q] at hle_q
      obtain ⟨rY, hrY, hrYe⟩ := (lt_posInf_iff_exists_finite _).mp hfinY
      cases hrem : TINT_DEF_00026_nnIntegralOn μ (W \ Y) (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) with
      | posInf => rw [hrYe, hrem] at hle_q; cases hle_q
      | finite rr hrr => rw [hrYe, hrem] at hle_q; exact ext_finite (by linarith [show rY + rr ≤ rY from hle_q])
    have hae_rem0 : TINT_DEF_00027_AlmostEverywhere μ (fun x => x ∈ W \ Y → gW x = 0) := by
      have hqm : TINT_DEF_00023_NNMeasurable M (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos * TINT_DEF_00024_nnIndicator (W \ Y) x) := by
        have hrew : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gW x)) q' hq'_pos) =
            fun x => ofReal (TINT_LEM_00011_rpow |gW x| q') := funext fun x => by
          dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (rpow_nonneg_c8 _ _)]; rfl
        exact nnMeasurable_mul (by rw [hrew]; convert nnMeasurable_extAbs (realMeasurable_rpow_abs_c11 hgWm hq'_pos) using 1; funext x; dsimp only [ofRealFun]; rw [extAbs_fin, abs_of_nonneg (rpow_nonneg_c8 _ _)])
          (nnMeasurable_nnIndicator (M.sdiff_mem hW_m hY_m))
      exact ae_mono ((TINT_PRO_00032_zero_and_finite_ae μ hqm).1.mp hrem0) fun x hx hxWY => by
        simp only [TINT_DEF_00024_nnIndicator, if_pos hxWY, mul_one, ofRealFun, extAbs_fin,
          ofReal_of_nonneg (abs_nonneg _)] at hx
        have h0 : TINT_LEM_00011_rpow |gW x| q' = 0 := congrArg TINT_DEF_00015_NNExtReal.toReal hx
        by_contra hne
        exact ne_of_gt (rpow_pos_c8 (abs_pos.mpr hne) q') h0
    have hae_gW_gY : TINT_DEF_00027_AlmostEverywhere μ (fun x => gW x = gY x) :=
      ae_mono (ae_inter_rn hae_YW hae_rem0) fun x ⟨h1, h2⟩ => by
        by_cases hxY : x ∈ Y
        · exact (h1 hxY).symm
        · by_cases hxW : x ∈ W
          · rw [h2 ⟨hxW, hxY⟩, hgY_out x hxY]
          · rw [hgWo x hxW, hgY_out x hxY]
    have hf_eq_fW : Quotient.mk (lpSetoid μ (.fin p hp1)) ⟨f.1, f.2⟩ =
        Quotient.mk (lpSetoid μ (.fin p hp1))
          ⟨ofRealFun fun x => TINT_PRO_00037_realRep f.1 x * TINT_DEF_00024_indicator W x, by
            refine ⟨realMeasurable_mul hrf.2.1 (realMeasurable_indicator hW_m),
              (nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mpr
                (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null μ _ _).1 fun x => by
                  by_cases hx : x ∈ W
                  · simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos hx, mul_one]; exact le_rfl
                  · simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg hx, mul_zero, extAbs_fin, abs_zero]
                    rw [ofReal_zero_rn, show TINT_DEF_00034_nnPow 0 p hp0 = 0 from ext_finite (by unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)])]; exact zero_le _)
                  ((nnPow_lt_posInf_iff _ (div_pos one_pos hp0)).mp (by have h := f.2.2; rwa [← hrf.2.2.2] at h)))⟩⟩ :=
      Quotient.sound (ae_mono hrf.2.2.1 fun x hx => by
        by_cases hxW : x ∈ W
        · simp only [ofRealFun, TINT_DEF_00024_indicator, if_pos hxW, mul_one]; exact hx.symm
        · have hfr0 : fr x = 0 := by
            by_contra hne
            obtain ⟨m, hm⟩ := exists_nat_gt (1 / |fr x|)
            refine hxW (Or.inr (Set.mem_iUnion.mpr ⟨m, ?_⟩))
            change 1 / ((m : ℝ) + 1) ≤ |fr x|
            have h1 : 1 < |fr x| * ((m : ℝ) + 1) := by
              have h0 := (div_lt_iff₀ (abs_pos.mpr hne)).mp hm; linarith [abs_pos.mpr hne]
            have h2 : 1 / ((m : ℝ) + 1) < |fr x| := (div_lt_iff₀ (by positivity)).mpr h1
            linarith
          simp only [ofRealFun, TINT_DEF_00024_indicator, if_neg hxW, mul_zero]
          exact hx.symm.trans (congrArg TINT_DEF_00015_ExtReal.finite hfr0))
    rw [hf_eq_fW, hgWrep f.1 f.2]
    unfold TINT_DEF_00028_l1Integral
    have hae_pos : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
        extPosPart (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep (ofRealFun gY) y) x) =
        extPosPart (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * gW y) x)) :=
      ae_mono hae_gW_gY fun x hx => by
        show extPosPart (TINT_DEF_00015_ExtReal.finite (fr x * gY x)) = extPosPart (TINT_DEF_00015_ExtReal.finite (fr x * gW x))
        rw [show gW x = gY x from hx]
    have hae_neg : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
        extNegPart (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep (ofRealFun gY) y) x) =
        extNegPart (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * gW y) x)) :=
      ae_mono hae_gW_gY fun x hx => by
        show extNegPart (TINT_DEF_00015_ExtReal.finite (fr x * gY x)) = extNegPart (TINT_DEF_00015_ExtReal.finite (fr x * gW x))
        rw [show gW x = gY x from hx]
    rw [(TINT_PRO_00032_ae_invariance μ).2 hae_pos, (TINT_PRO_00032_ae_invariance μ).2 hae_neg]
  have hiso : TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin p hp1) G) =
      TINT_PRO_00038_lpQuot_norm μ q G :=
    TINT_PRO_00042_pairing_isometry_gt_one μ (.fin p hp1) hp G
  refine ⟨G, ⟨hrep, by rw [← hiso, hrep]⟩, fun G' ⟨hG'_eq, _⟩ =>
    lp_dual_functional_unique μ hp1 (fun h1 => by linarith) (hG'_eq.trans hrep.symm)⟩

/-! ### `TINT-CEX-00032` (§11.5.2): Necesidad de la `σ`-finitud en `(L¹(μ))* ≅ L^∞(μ)` -/

/-- `σ`-álgebra numerable-conumerable sobre `[0, 1]`. -/
def countableCocountableSigmaIcc01 : TINT_DEF_00017_SigmaAlgebra (Set.Icc (0 : ℝ) 1) where
  sets := { E | E.Countable ∨ Eᶜ.Countable }
  univ_mem := Or.inr (by simp)
  compl_mem hE := hE.elim (fun hc => Or.inr (by simpa)) (fun hc => Or.inl (by simpa))
  iUnion_mem E hE := by
    by_cases hex : ∃ n, (E n)ᶜ.Countable
    · obtain ⟨n0, hn0⟩ := hex
      exact Or.inr (hn0.mono fun x hx hmem => hx (Set.mem_iUnion.mpr ⟨n0, hmem⟩))
    · push Not at hex
      exact Or.inl (Set.countable_iUnion fun n => (hE n).resolve_right (hex n))

/-- `TINT-CEX-00032`: En `X = [0, 1]` con la `σ`-álgebra numerable-conumerable y la medida de
conteo `#`, existe `Λ ∈ (L¹(μ))*` con `‖Λ‖ = 1` que no pertenece a la imagen de
`Φ : L^∞(μ) → (L¹(μ))*`. -/
theorem TINT_CEX_00032_l1_dual_fails_non_sigma_finite :
    ∃ (μ : TINT_DEF_00020_Measure countableCocountableSigmaIcc01)
      (Λ : TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl))),
      TINT_DEF_00038_opNorm Λ = 1 ∧
      ¬ ∃ G : TINT_DEF_00035_LpQuotient μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl)),
        TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl) G = Λ := by
  let X := Set.Icc (0 : ℝ) 1
  let M := countableCocountableSigmaIcc01
  let μ : TINT_DEF_00020_Measure M := {
    toFun := fun E => by classical exact if h : E.Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf
    empty := by simp [Set.finite_empty, zero_def]
    iUnion_disjoint := fun E _ hd => by
      classical
      by_cases hinf : ∃ n, ¬ (E n).Finite
      · obtain ⟨n₀, hn₀⟩ := hinf
        have hU_inf : ¬ (⋃ n, E n).Finite := fun hU => hn₀ (hU.subset (Set.subset_iUnion E n₀))
        rw [dif_neg hU_inf]
        have hterm := TINT_DEF_00016_term_le_extSeries
          (fun n => if h : (E n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) n₀
        rw [dif_neg hn₀] at hterm; exact (le_antisymm (le_posInf _) hterm).symm
      · push Not at hinf
        have hfeq : (fun n => if h : (E n).Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) =
            fun n => finite ((hinf n).toFinset.card : ℝ) (Nat.cast_nonneg _) := funext fun n => dif_pos (hinf n)
        by_cases hU_fin : (⋃ n, E n).Finite
        · rw [dif_pos hU_fin, hfeq]
          have hvan : { n | (E n).Nonempty }.Finite := by
            let f : ℕ → X := fun n => if h : (E n).Nonempty then h.some else ⟨0, ⟨le_rfl, zero_le_one⟩⟩
            have hsub : (f '' { n | (E n).Nonempty }) ⊆ ⋃ n, E n := by
              rintro _ ⟨n, hn, rfl⟩
              have hne : (E n).Nonempty := hn
              dsimp [f]; rw [dif_pos hne]; exact Set.mem_iUnion.mpr ⟨n, hne.some_mem⟩
            refine (hU_fin.subset hsub).of_finite_image fun i hi j hj heq => ?_
            dsimp [f] at heq
            have hi' : (E i).Nonempty := hi; have hj' : (E j).Nonempty := hj
            rw [dif_pos hi', dif_pos hj'] at heq
            by_contra hne; exact Set.disjoint_left.mp (hd hne) hi'.some_mem (heq ▸ hj'.some_mem)
          have hcard : ∀ n, n ∉ hvan.toFinset → ((hinf n).toFinset.card : ℝ) = 0 := fun n hn => by
            have : ¬ (E n).Nonempty := by simpa [hvan.mem_toFinset] using hn
            simp [Set.not_nonempty_iff_eq_empty.mp this]
          have hsum_eq : ∑ n ∈ hvan.toFinset, ((hinf n).toFinset.card : ℝ) = (hU_fin.toFinset.card : ℝ) := by
            norm_cast
            have hbij : hU_fin.toFinset = hvan.toFinset.biUnion (fun n => (hinf n).toFinset) := by
              ext x; simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion]
              exact ⟨fun ⟨n, hx⟩ => ⟨n, ⟨x, hx⟩, hx⟩, fun ⟨n, _, hx⟩ => ⟨n, hx⟩⟩
            rw [hbij, Finset.card_biUnion]
            intro i _ j _ hne; exact Finset.disjoint_left.mpr fun x hxi hxj =>
              Set.disjoint_left.mp (hd hne) ((hinf i).mem_toFinset.mp hxi) ((hinf j).mem_toFinset.mp hxj)
          exact (extSeries_hasSum_nn (fun _ => Nat.cast_nonneg _)
            (hsum_eq ▸ hasSum_sum_of_ne_finset_zero hcard)).symm
        · rw [dif_neg hU_fin, hfeq]
          have hns : ¬ Summable (fun n => ((hinf n).toFinset.card : ℝ)) := fun hs => by
            by_cases hfn : { n | (E n).Nonempty }.Finite
            · refine hU_fin ((hfn.biUnion fun n _ => hinf n).subset fun x hx => ?_)
              obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion₂.mpr ⟨n, ⟨x, hn⟩, hn⟩
            · have ht0 : Tendsto (fun n => ((hinf n).toFinset.card : ℝ)) atTop (nhds 0) := hs.tendsto_atTop_zero
              obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp ht0) (1 / 2) (by norm_num)
              obtain ⟨m, hm_ne, hm_gt⟩ := (Set.infinite_iff_exists_gt.mp hfn) K
              have hge1 : (1 : ℝ) ≤ ((hinf m).toFinset.card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨hm_ne.some, (hinf m).mem_toFinset.mpr hm_ne.some_mem⟩
              have := hK m (le_of_lt hm_gt); rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at this
              linarith
          exact (extSeries_eq_posInf_of_not_summable_rn (fun _ => Nat.cast_nonneg _) hns).symm
  }
  have hsingle_m : ∀ x : X, ({x} : Set X) ∈ M.sets := fun x => Or.inl (Set.countable_singleton x)
  have hcnt0 : ∀ E ∈ M.sets, μ E = 0 → E = ∅ := fun E _ h0 => by
    classical
    change (if h : E.Finite then finite (h.toFinset.card : ℝ) (Nat.cast_nonneg _) else posInf) = 0 at h0
    split_ifs at h0 with hfin
    · have hc : hfin.toFinset.card = 0 := by
        have h1 : (hfin.toFinset.card : ℝ) = 0 := congrArg TINT_DEF_00015_NNExtReal.toReal h0
        exact_mod_cast h1
      exact hfin.toFinset_eq_empty.mp (Finset.card_eq_zero.mp hc)
  have hcnt1 : ∀ x : X, μ {x} = 1 := fun x => by
    classical change (if h : ({x} : Set X).Finite then _ else _) = 1
    rw [dif_pos (Set.finite_singleton x)]; simp [one_def]
  have hL1_summ : ∀ (f : X → TINT_DEF_00015_ExtReal), TINT_DEF_00034_InLp μ (.fin 1 le_rfl) f →
      Summable (fun x : X => |TINT_PRO_00037_realRep f x|) ∧
      ∑' x : X, |TINT_PRO_00037_realRep f x| = (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) f).toReal := fun f hf => by
    have hrf := TINT_PRO_00037_finite_ae_and_realRep μ hf
    have hI_fin : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) < posInf := by
      have h := hf.2; rw [← hrf.2.2.2] at h
      have h1 : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) 1 one_pos) =
          fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x) := funext fun _ => nnPow_one_right _
      change TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / 1) (by norm_num) < posInf at h
      rw [h1] at h; exact (nnPow_lt_posInf_iff _ (by norm_num)).mp h
    obtain ⟨I, hI0, hIeq⟩ := (lt_posInf_iff_exists_finite _).mp hI_fin
    have hfin_sum : ∀ s : Finset X, ∑ x ∈ s, |TINT_PRO_00037_realRep f x| ≤ I := fun s => by
      have hpt : ∀ x, ∑ y ∈ s, ofReal |TINT_PRO_00037_realRep f y| * TINT_DEF_00024_nnIndicator {y} x ≤
          extAbs (ofRealFun (TINT_PRO_00037_realRep f) x) := fun x => by
        by_cases hx : x ∈ s
        · rw [Finset.sum_eq_single x]
          · simp [TINT_DEF_00024_nnIndicator, ofRealFun]
          · intro y _ hne; simp [TINT_DEF_00024_nnIndicator, Ne.symm hne]
          · intro h; exact absurd hx h
        · rw [Finset.sum_eq_zero]
          · exact zero_le _
          · intro y hy; simp [TINT_DEF_00024_nnIndicator, show x ≠ y from fun e => hx (e ▸ hy)]
      have hlin : ∀ t : Finset X,
          TINT_DEF_00026_nnIntegral μ (fun x => ∑ y ∈ t, ofReal |TINT_PRO_00037_realRep f y| * TINT_DEF_00024_nnIndicator {y} x) =
          ofReal (∑ y ∈ t, |TINT_PRO_00037_realRep f y|) := fun t => by
        classical induction t using Finset.induction with
        | empty => simp only [Finset.sum_empty]; rw [show (fun _ : X => (0 : TINT_DEF_00015_NNExtReal)) = fun _ => 0 from rfl, nnIntegral_zero_eq, ofReal_zero_rn]
        | insert y t hy ih =>
          simp_rw [Finset.sum_insert hy]
          have hm_hd := nnMeasurable_mul (nnMeasurable_const_rn M (ofReal |TINT_PRO_00037_realRep f y|)) (nnMeasurable_nnIndicator (hsingle_m y))
          have hm_tl : TINT_DEF_00023_NNMeasurable M (fun x => ∑ z ∈ t, ofReal |TINT_PRO_00037_realRep f z| * TINT_DEF_00024_nnIndicator {z} x) := by
            clear ih hy; induction t using Finset.induction with
            | empty => simp [nnMeasurable_const_rn]
            | insert z t hz iht =>
              simp_rw [Finset.sum_insert hz]
              exact nnMeasurable_add (nnMeasurable_mul (nnMeasurable_const_rn M _) (nnMeasurable_nnIndicator (hsingle_m z))) iht
          rw [(TINT_COR_00007_add_and_linear μ hm_hd hm_tl).1, ih,
              (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator {y}) (TINT_DEF_00024_nnIndicator {y})).2.2.1 _ (abs_nonneg _),
              nnIntegral_indicator_eq μ (hsingle_m y), hcnt1 y, mul_one,
              ofReal_of_nonneg (abs_nonneg _),
              ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
              ofReal_of_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
          rfl
      have hle := (TINT_PRO_00032_mono_homog_null μ _ _).1 hpt
      rw [hlin s, hIeq, ofReal_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hle
      exact hle
    have hsm : Summable (fun x : X => |TINT_PRO_00037_realRep f x|) :=
      summable_of_sum_le (fun _ => abs_nonneg _) hfin_sum
    have hnorm_eq : (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) f).toReal = I := by
      rw [← hrf.2.2.2]
      have h1 : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) 1 one_pos) =
          fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x) := funext fun _ => nnPow_one_right _
      change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ _) (1 / 1) (by norm_num)).toReal = I
      rw [h1, hIeq]
      exact show TINT_LEM_00011_rpow I (1 / 1) = I by rw [div_one]; exact rpow_one_right_c8 hI0
    refine ⟨hsm, le_antisymm (hnorm_eq ▸ Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hfin_sum) ?_⟩
    rw [hnorm_eq]
    have hle_I : TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) ≤
        ofReal (∑' x : X, |TINT_PRO_00037_realRep f x|) := by
      refine nnSup_le ?_; rintro _ ⟨u, hu, rfl⟩
      unfold TINT_DEF_00025_simpleIntegral
      have hcv_bd : ∀ c ∈ u.canonicalValues, 0 < c → (u.fiber c).Finite := fun c hc hcp => by
        by_contra hinf
        have hterm_inf : ofReal c * μ (u.fiber c) = posInf := by
          classical
          change ofReal c * (if h : (u.fiber c).Finite then _ else posInf) = posInf
          rw [dif_neg hinf, ofReal_of_nonneg (le_of_lt hcp)]
          show (if c = 0 then (0 : TINT_DEF_00015_NNExtReal) else posInf) = posInf
          exact if_neg (ne_of_gt hcp)
        have hle_u : ofReal c * μ (u.fiber c) ≤ TINT_DEF_00026_nnIntegral μ (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x)) := by
          have hsingle : ∀ (t : Finset ℝ), c ∈ t → ofReal c * μ (u.fiber c) ≤ ∑ d ∈ t, ofReal d * μ (u.fiber d) := by
            intro t; induction t using Finset.induction with
            | empty => intro h; cases h
            | insert d t hd ih =>
              intro hm; rw [Finset.sum_insert hd]
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact nn_le_add_right_rn _ _
              · exact le_trans (ih hm') (nn_le_add_left_rn _ _)
          exact le_trans (hsingle u.canonicalValues hc)
            (le_trans (le_of_eq (TINT_PRO_00032_consistent_simple μ u).symm)
              ((TINT_PRO_00032_mono_homog_null μ u.toNNFun (fun x => extAbs (ofRealFun (TINT_PRO_00037_realRep f) x))).1 hu))
        rw [hterm_inf, hIeq] at hle_u; cases hle_u
      let Pvals : Finset ℝ := u.canonicalValues.filter (fun c => 0 < c)
      have hP_pos : ∀ c ∈ Pvals, 0 < c := fun c hc => (Finset.mem_filter.mp hc).2
      have hP_fin : ∀ c ∈ Pvals, (u.fiber c).Finite := fun c hc => hcv_bd c (Finset.mem_filter.mp hc).1 (hP_pos c hc)
      have hsum_P : ∑ c ∈ u.canonicalValues, ofReal c * μ (u.fiber c) = ∑ c ∈ Pvals, ofReal c * μ (u.fiber c) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnc => ?_
        have hnn := u.mem_canonicalValues_nonneg hc
        have h0 : c = 0 := le_antisymm (le_of_not_gt fun hpos => hnc (Finset.mem_filter.mpr ⟨hc, hpos⟩)) hnn
        rw [h0, ofReal_zero_rn, zero_mul]
      let Sfin : Finset X := Pvals.biUnion fun c => (by classical exact if h : (u.fiber c).Finite then h.toFinset else ∅)
      rw [hsum_P]
      calc ∑ c ∈ Pvals, ofReal c * μ (u.fiber c)
          ≤ ofReal (∑ x ∈ Sfin, |TINT_PRO_00037_realRep f x|) := by
            have h1 : ∑ c ∈ Pvals, ofReal c * μ (u.fiber c) =
                ofReal (∑ c ∈ Pvals, c * (if h : (u.fiber c).Finite then (h.toFinset.card : ℝ) else 0)) := by
              classical
              have haux : ∀ (t : Finset ℝ), (∀ d ∈ t, d ∈ Pvals) →
                  ∑ c ∈ t, ofReal c * μ (u.fiber c) =
                  ofReal (∑ c ∈ t, c * (if h : (u.fiber c).Finite then (h.toFinset.card : ℝ) else 0)) := by
                intro t; induction t using Finset.induction with
                | empty => intro _; simp only [Finset.sum_empty]; rw [ofReal_zero_rn, zero_def]
                | insert c t hc ih =>
                  intro hsub
                  rw [Finset.sum_insert hc, Finset.sum_insert hc, ih fun d hd => hsub d (Finset.mem_insert_of_mem hd)]
                  have hfc : (u.fiber c).Finite := hP_fin c (hsub c (Finset.mem_insert_self c t))
                  have hcp : 0 < c := hP_pos c (hsub c (Finset.mem_insert_self c t))
                  have hs0 : 0 ≤ ∑ d ∈ t, d * (if h : (u.fiber d).Finite then (h.toFinset.card : ℝ) else 0) :=
                    Finset.sum_nonneg fun d hd => mul_nonneg (le_of_lt (hP_pos d (hsub d (Finset.mem_insert_of_mem hd))))
                      (by split_ifs <;> positivity)
                  have hμc : μ (u.fiber c) = finite (hfc.toFinset.card : ℝ) (Nat.cast_nonneg _) := by
                    change (if h : (u.fiber c).Finite then _ else _) = _; exact dif_pos hfc
                  rw [hμc, dif_pos hfc, ofReal_of_nonneg (le_of_lt hcp), ofReal_of_nonneg hs0,
                      ofReal_of_nonneg (add_nonneg (mul_nonneg (le_of_lt hcp) (Nat.cast_nonneg _)) hs0)]
                  rfl
              exact haux Pvals fun _ h => h
            rw [h1]; refine ofReal_mono_rn ?_
            have hsum_f : ∑ c ∈ Pvals, c * (if h : (u.fiber c).Finite then (h.toFinset.card : ℝ) else 0) ≤
                ∑ c ∈ Pvals, ∑ x ∈ (if h : (u.fiber c).Finite then h.toFinset else ∅), |TINT_PRO_00037_realRep f x| :=
              Finset.sum_le_sum fun c hc => by
                have hfc := hP_fin c hc; rw [dif_pos hfc, dif_pos hfc]
                calc c * (hfc.toFinset.card : ℝ)
                    = ∑ _x ∈ hfc.toFinset, c := by simp [mul_comm]
                  _ ≤ ∑ x ∈ hfc.toFinset, |TINT_PRO_00037_realRep f x| := Finset.sum_le_sum fun x hx => by
                      have hxu : u.toFun x = c := hfc.mem_toFinset.mp hx
                      have hle := hu x; dsimp only [ofRealFun] at hle; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at hle
                      have hler : u.toFun x ≤ |TINT_PRO_00037_realRep f x| := hle
                      linarith
            have hdisj : (Pvals : Set ℝ).PairwiseDisjoint fun c => (if h : (u.fiber c).Finite then h.toFinset else ∅) :=
              fun c1 hc1 c2 hc2 hne => Finset.disjoint_left.mpr fun x h1 h2 => by
                dsimp only at h1 h2
                rw [dif_pos (hP_fin c1 hc1)] at h1; rw [dif_pos (hP_fin c2 hc2)] at h2
                exact Set.disjoint_left.mp (u.fiber_pairwise_disjoint hne)
                  ((hP_fin c1 hc1).mem_toFinset.mp h1) ((hP_fin c2 hc2).mem_toFinset.mp h2)
            rw [← Finset.sum_biUnion hdisj] at hsum_f; exact hsum_f
        _ ≤ ofReal (∑' x : X, |TINT_PRO_00037_realRep f x|) :=
            ofReal_mono_rn (hsm.sum_le_tsum Sfin fun _ _ => abs_nonneg _)
    rw [hIeq, ofReal_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)] at hle_I; exact hle_I
  -- Definir `Λ([f]) := ∑' x ∈ [0, 1], if x ≤ 1/2 then f(x) else 0`
  let Λ_fn : TINT_DEF_00035_LpQuotient μ (.fin 1 le_rfl) → ℝ :=
    Quotient.lift (fun f => ∑' x : X, if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f.1 x else 0)
      fun f1 f2 hrel => by
        obtain ⟨Z, hZ, h0, hPZ⟩ := hrel
        have hZe : Z = ∅ := hcnt0 Z hZ h0
        congr 1; funext x
        have hx : f1.1 x = f2.1 x := hPZ x (by simp [hZe])
        simp [TINT_PRO_00037_realRep, hx]
  have hfin_all : ∀ (f : X → TINT_DEF_00015_ExtReal), TINT_DEF_00034_InLp μ (.fin 1 le_rfl) f →
      ∀ x : X, f x = ofRealFun (TINT_PRO_00037_realRep f) x := fun f hf x => by
    obtain ⟨Z, hZ, h0, hPZ⟩ := (TINT_PRO_00037_finite_ae_and_realRep μ hf).2.2.1
    exact (hPZ x (by simp [hcnt0 Z hZ h0])).symm
  let Λ : TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)) := {
    toFun := Λ_fn
    map_add := fun F1 F2 => by
      induction F1 using Quotient.inductionOn with | h f1 =>
      induction F2 using Quotient.inductionOn with | h f2 =>
      have hs1 : Summable (fun x : X => if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f1.1 x else 0) :=
        Summable.of_norm_bounded (hL1_summ f1.1 f1.2).1 fun x => by
          rw [Real.norm_eq_abs]; split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg _
      have hs2 : Summable (fun x : X => if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f2.1 x else 0) :=
        Summable.of_norm_bounded (hL1_summ f2.1 f2.2).1 fun x => by
          rw [Real.norm_eq_abs]; split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg _
      change (∑' x : X, if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f1.1 f2.1) x else 0) = _
      have heq : (fun x : X => if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f1.1 f2.1) x else 0) =
          fun x : X => (if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f1.1 x else 0) +
            (if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f2.1 x else 0) := funext fun x => by
        by_cases hx : x.1 ≤ 1 / 2
        · simp only [if_pos hx]
          have h1 := hfin_all f1.1 f1.2 x; have h2 := hfin_all f2.1 f2.2 x
          change TINT_PRO_00037_realRep (fun y => TINT_THM_00042_lpAdd f1.1 f2.1 y) x =
            TINT_PRO_00037_realRep f1.1 x + TINT_PRO_00037_realRep f2.1 x
          unfold TINT_PRO_00037_realRep; dsimp only [TINT_THM_00042_lpAdd]
          rw [h1, h2]; rfl
        · simp only [if_neg hx]; ring
      rw [heq, hs1.tsum_add hs2]; rfl
    map_smul := fun a F => by
      induction F using Quotient.inductionOn with | h f =>
      change (∑' x : X, if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep (ofRealFun fun y => a * TINT_PRO_00037_realRep f.1 y) x else 0) = _
      have heq : (fun x : X => if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep (ofRealFun fun y => a * TINT_PRO_00037_realRep f.1 y) x else 0) =
          fun x : X => a * (if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f.1 x else 0) := funext fun x => by
        split_ifs <;> [rfl; ring]
      rw [heq, tsum_mul_left]; rfl
    bounded := ⟨1, zero_le_one, fun F => by
      induction F using Quotient.inductionOn with | h f =>
      rw [one_mul]; obtain ⟨hsm, hsum_eq⟩ := hL1_summ f.1 f.2
      change |∑' x : X, if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f.1 x else 0| ≤
        (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) f.1).toReal
      rw [← hsum_eq]
      have hsf : Summable (fun x : X => if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f.1 x else 0) :=
        Summable.of_norm_bounded hsm fun x => by
          rw [Real.norm_eq_abs]; split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg _
      have hb_tsum := norm_tsum_le_tsum_norm (hsf.abs.congr fun x => (Real.norm_eq_abs _).symm)
      simp only [Real.norm_eq_abs] at hb_tsum
      exact le_trans hb_tsum (hsf.abs.tsum_le_tsum (fun x => by
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _) hsm)⟩
  }
  let hx0 : X := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hnorm1 : TINT_DEF_00038_opNorm Λ = 1 := by
    refine le_antisymm (TINT_DEF_00038_opNorm_le Λ zero_le_one fun F => by
        induction F using Quotient.inductionOn with | h f =>
        rw [one_mul]; obtain ⟨hsm, hsum_eq⟩ := hL1_summ f.1 f.2
        change |∑' x : X, if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f.1 x else 0| ≤
          (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) f.1).toReal
        rw [← hsum_eq]
        have hsf : Summable (fun x : X => if x.1 ≤ 1 / 2 then TINT_PRO_00037_realRep f.1 x else 0) :=
          Summable.of_norm_bounded hsm fun x => by
            rw [Real.norm_eq_abs]; split_ifs
            · exact le_rfl
            · rw [abs_zero]; exact abs_nonneg _
        have hb_tsum := norm_tsum_le_tsum_norm (hsf.abs.congr fun x => (Real.norm_eq_abs _).symm)
        simp only [Real.norm_eq_abs] at hb_tsum
        exact le_trans hb_tsum (hsf.abs.tsum_le_tsum (fun x => by
          split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg _) hsm)) ?_
    have hin : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (ofRealFun (TINT_DEF_00024_indicator {hx0})) :=
      indicator_in_Lp μ le_rfl (hsingle_m hx0) (by rw [hcnt1 hx0]; exact finite_lt_posInf 1 zero_le_one)
    have hb := TINT_DEF_00038_opNorm_bound Λ (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun (TINT_DEF_00024_indicator {hx0}), hin⟩)
    have hn : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm
        (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun (TINT_DEF_00024_indicator {hx0}), hin⟩) = 1 := by
      change (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) (ofRealFun (TINT_DEF_00024_indicator {hx0}))).toReal = 1
      rw [indicator_Lp_norm μ le_rfl (hsingle_m hx0), hcnt1 hx0]; exact rpow_one_left_c8 _
    have hval : Λ.toFun (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun (TINT_DEF_00024_indicator {hx0}), hin⟩) = 1 := by
      change (∑' x : X, if x.1 ≤ 1 / 2 then TINT_DEF_00024_indicator {hx0} x else 0) = 1
      rw [tsum_eq_single hx0]
      · simp [hx0, TINT_DEF_00024_indicator]
      · intro x hne; simp [TINT_DEF_00024_indicator, hne]
    rw [hn, hval, abs_one, mul_one] at hb; exact hb
  refine ⟨μ, Λ, hnorm1, ?_⟩
  rintro ⟨G, hG_eq⟩
  induction G using Quotient.inductionOn with | h g =>
  let gr := TINT_PRO_00037_realRep g.1
  have hrg := TINT_PRO_00037_finite_ae_and_realRep μ g.2
  have hg_eval : ∀ x : X, gr x = if x.1 ≤ 1 / 2 then 1 else 0 := fun x => by
    have hin : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (ofRealFun (TINT_DEF_00024_indicator {x})) :=
      indicator_in_Lp μ le_rfl (hsingle_m x) (by rw [hcnt1 x]; exact finite_lt_posInf 1 zero_le_one)
    have happ := congrArg (fun φ : TINT_DEF_00038_BoundedLinearFunctional _ =>
      φ.toFun (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun (TINT_DEF_00024_indicator {x}), hin⟩)) hG_eq
    rw [dualPairing_eval_mk] at happ
    have hL : TINT_DEF_00028_l1Integral μ (ofRealFun fun y => TINT_PRO_00037_realRep (ofRealFun (TINT_DEF_00024_indicator {x})) y * gr y) = gr x := by
      have hheq : (fun y : X => TINT_PRO_00037_realRep (ofRealFun (TINT_DEF_00024_indicator {x})) y * gr y) =
          fun y => gr x * TINT_DEF_00024_indicator {x} y := funext fun y => by
        by_cases hy : y = x
        · subst hy; simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, Set.mem_singleton_iff, ↓reduceIte, mul_one]
          change (1 : ℝ) * gr y = gr y; ring
        · simp only [TINT_PRO_00037_realRep, ofRealFun, TINT_DEF_00024_indicator, Set.mem_singleton_iff, if_neg hy, mul_zero]
          change (0 : ℝ) * gr y = 0; ring
      rw [hheq]
      by_cases hnn : 0 ≤ gr x
      · rw [l1Integral_ofReal_nonneg_eq μ _ (fun y => mul_nonneg hnn (indicator_nonneg _ y))]
        have hpt_nn : (fun y => ofReal (gr x * TINT_DEF_00024_indicator {x} y)) = fun y => ofReal (gr x) * TINT_DEF_00024_nnIndicator {x} y :=
          funext fun y => by
            by_cases hy : y = x
            · subst hy; simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_singleton_iff, ↓reduceIte, mul_one]
            · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_singleton_iff, if_neg hy, mul_zero]; exact ofReal_zero_rn
        rw [hpt_nn, (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator {x}) (TINT_DEF_00024_nnIndicator {x})).2.2.1 (gr x) hnn,
            nnIntegral_indicator_eq μ (hsingle_m x), hcnt1 x, mul_one, ofReal_of_nonneg hnn]; rfl
      · push Not at hnn; unfold TINT_DEF_00028_l1Integral
        have hp0 : (fun y => extPosPart (ofRealFun (fun z => gr x * TINT_DEF_00024_indicator {x} z) y)) = fun _ => 0 :=
          funext fun y => by
            by_cases hy : y = x
            · subst hy; simp only [ofRealFun, extPosPart_finite, TINT_DEF_00024_indicator, Set.mem_singleton_iff, ↓reduceIte, mul_one, max_eq_right (le_of_lt hnn), ofReal_zero_rn]
            · simp only [ofRealFun, extPosPart_finite, TINT_DEF_00024_indicator, Set.mem_singleton_iff, if_neg hy, mul_zero, max_self, ofReal_zero_rn]
        have hn1 : (fun y => extNegPart (ofRealFun (fun z => gr x * TINT_DEF_00024_indicator {x} z) y)) =
            fun y => ofReal (-gr x) * TINT_DEF_00024_nnIndicator {x} y := funext fun y => by
          by_cases hy : y = x
          · subst hy; simp only [ofRealFun, extNegPart_finite, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_singleton_iff, ↓reduceIte, mul_one, max_eq_left (by linarith : 0 ≤ -gr y)]
          · simp only [ofRealFun, extNegPart_finite, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, Set.mem_singleton_iff, if_neg hy, mul_zero, neg_zero, max_self, ofReal_zero_rn]
        rw [hp0, hn1, nnIntegral_zero_eq μ, toReal_zero_rn, zero_sub,
            (TINT_PRO_00032_mono_homog_null μ (TINT_DEF_00024_nnIndicator {x}) (TINT_DEF_00024_nnIndicator {x})).2.2.1 (-gr x) (by linarith),
            nnIntegral_indicator_eq μ (hsingle_m x), hcnt1 x, mul_one, ofReal_of_nonneg (by linarith : 0 ≤ -gr x)]
        change -(-gr x) = gr x; ring
    have hR : Λ.toFun (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun (TINT_DEF_00024_indicator {x}), hin⟩) =
        if x.1 ≤ 1 / 2 then 1 else 0 := by
      change (∑' y : X, if y.1 ≤ 1 / 2 then TINT_DEF_00024_indicator {x} y else 0) = _
      rw [tsum_eq_single x]
      · simp [TINT_DEF_00024_indicator]
      · intro y hne; simp [TINT_DEF_00024_indicator, hne]
    linarith
  -- `{gr > 1/2} = {x ∈ [0, 1] | x ≤ 1/2}` debe estar en `M`, pero ni él ni su complemento son numerables
  have hmem : { x : X | x.1 ≤ 1 / 2 } ∈ M.sets := by
    convert hrg.2.1 (1 / 2) using 1; ext x
    simp only [Set.mem_setOf_eq]
    change x.1 ≤ 1 / 2 ↔ (1 / 2 : ℝ) < gr x
    rw [hg_eval x]
    by_cases hx : x.1 ≤ 1 / 2
    · rw [if_pos hx]; constructor <;> intro _ <;> [norm_num; exact hx]
    · rw [if_neg hx]; constructor <;> intro h <;> [exact absurd h hx; norm_num at h]
  have hIcc_unc : ∀ a b : ℝ, a < b → ¬ (Set.Icc a b).Countable := fun a b hab hc => by
    obtain ⟨e, he⟩ := hc.exists_eq_range (show (Set.Icc a b).Nonempty from ⟨a, le_rfl, le_of_lt hab⟩)
    let step : (ℝ × ℝ) → ℕ → ℝ × ℝ := fun ⟨u, v⟩ n =>
      let l := u + (v - u) / 3
      let r := v - (v - u) / 3
      if e n ≤ (u + v) / 2 then (r, v) else (u, l)
    let iv : ℕ → ℝ × ℝ := fun n => Nat.rec (a, b) (fun k p => step p k) n
    have hord : ∀ n, a ≤ (iv n).1 ∧ (iv n).1 < (iv n).2 ∧ (iv n).2 ≤ b := fun n => by
      induction n with
      | zero => exact ⟨le_rfl, hab, le_rfl⟩
      | succ k ih =>
        dsimp [iv, step]; split_ifs <;> refine ⟨by linarith [ih.1, ih.2.1], by linarith [ih.2.1], by linarith [ih.2.1, ih.2.2]⟩
    have hmono_l : ∀ m n, m ≤ n → (iv m).1 ≤ (iv n).1 := fun m n hmn => by
      induction hmn with
      | refl => exact le_rfl
      | @step k _ ih =>
        have hk := hord k
        have hstep : (iv k).1 ≤ (iv (k + 1)).1 := by
          dsimp [iv, step]; split_ifs <;> linarith [hk.2.1]
        exact le_trans ih hstep
    have hmono_r : ∀ m n, m ≤ n → (iv n).2 ≤ (iv m).2 := fun m n hmn => by
      induction hmn with
      | refl => exact le_rfl
      | @step k _ ih =>
        have hk := hord k
        have hstep : (iv (k + 1)).2 ≤ (iv k).2 := by
          dsimp [iv, step]; split_ifs <;> linarith [hk.2.1]
        exact le_trans hstep ih
    let z : ℝ := sSup (Set.range fun n => (iv n).1)
    have hbdd : BddAbove (Set.range fun n => (iv n).1) := ⟨b, by rintro _ ⟨n, rfl⟩; linarith [(hord n).2.1, (hord n).2.2]⟩
    have hne : (Set.range fun n => (iv n).1).Nonempty := ⟨a, 0, rfl⟩
    have hz_mem : ∀ n, (iv n).1 ≤ z ∧ z ≤ (iv n).2 := fun n =>
      ⟨le_csSup hbdd ⟨n, rfl⟩, csSup_le hne (by
        rintro _ ⟨m, rfl⟩
        rcases le_total m n with hmn | hnm
        · exact le_trans (hmono_l m n hmn) (le_of_lt (hord n).2.1)
        · exact le_trans (le_of_lt (hord m).2.1) (hmono_r n m hnm))⟩
    have hz_in : z ∈ Set.Icc a b := ⟨le_trans (hord 0).1 (hz_mem 0).1, le_trans (hz_mem 0).2 (hord 0).2.2⟩
    rw [he] at hz_in
    obtain ⟨n0, hn0⟩ := hz_in
    have hzn := hz_mem (n0 + 1)
    have ho := hord n0
    dsimp [iv, step] at hzn
    split_ifs at hzn with hif
    · linarith [hzn.1, ho.2.1, hn0]
    · linarith [hzn.2, ho.2.1, hn0]
  rcases hmem with hleft | hright
  · have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Subtype.val '' { x : X | x.1 ≤ 1 / 2 } := fun t ht =>
      ⟨⟨t, ⟨ht.1, by linarith [ht.2]⟩⟩, ht.2, rfl⟩
    exact hIcc_unc 0 (1 / 2) (by norm_num) ((hleft.image Subtype.val).mono hsub)
  · have hsub : Set.Icc (3 / 4 : ℝ) 1 ⊆ Subtype.val '' { x : X | x.1 ≤ 1 / 2 }ᶜ := fun t ht =>
      ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩⟩, by show ¬ t ≤ 1 / 2; linarith [ht.1], rfl⟩
    exact hIcc_unc (3 / 4) 1 (by norm_num) ((hright.image Subtype.val).mono hsub)

end TratadoIntegracion.Chapter11.LpDualityComplete
