import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter8.RieszFischer

/-!
# Capítulo 8, Sección 8.6 — Geometría de `L²(μ)`, Riesz–Fréchet y dualidad básica `L^q ↪ (L^p)*`

Certificación en nivel `lean-structural` sobre `ℝ` de los cinco resultados de §8.6 de
`TINT-C08 v1.0.0` (100 % libre de elección plena, sin atajos externos y sin referencias a Vitali):

- `TINT-DEF-00038` (`choice-use: none`): Funcionales lineales acotados, norma de operador,
  espacio dual `V*`, ortogonalidad y complemento ortogonal `M^⊥`.
- `TINT-THM-00047` (`choice-use: AC_omega`): Ley del paralelogramo, proyección ortogonal única
  sobre un subespacio vectorial cerrado `M ⊆ L²(μ)` y descomposición ortogonal `L² = M ⊕ M^⊥`.
- `TINT-THM-00048` (`choice-use: AC_omega`): Teorema de representación de Riesz–Fréchet (1907):
  `G ↦ Λ_G` es un isomorfismo lineal isométrico `L²(μ) ≃ (L²(μ))*`.
- `TINT-PRO-00042` (`choice-use: none`): Inmersión canónica `Φ : L^q(μ) → (L^p(μ))*`, acotación
  `‖Φ_G‖ ≤ ‖G‖_q`, isometría para `1 < p ≤ ∞` (sin hipótesis sobre `μ`) e isometría para
  `p = 1, q = ∞` bajo `σ`-finitud de `μ`.
- `TINT-CEX-00023` (`choice-use: AC_omega`): Inmersión isométrica cerrada
  `C([0, 1]) ↪ L^∞([0, 1], λ₁)` y no representabilidad de `δ₀` por ninguna `g ∈ ℒ¹([0, 1], λ₁)`
  (sin Hahn–Banach ni elección plena).
-/

namespace TratadoIntegracion.Chapter8.HilbertDuality

open Filter
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter8.RieszFischer

/-! ### Auxiliares locales para espacios normados y con producto interno -/

private lemma normed_add_zero {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.add u N.zero = u := by
  rw [N.add_comm, N.zero_add]

private lemma normed_add_neg_cancel {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.add u (N.neg u) = N.zero := by
  rw [N.add_comm, N.neg_add_cancel]

private lemma normed_zero_smul {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.smul 0 u = N.zero := by
  refine (N.norm_eq_zero_iff _).mp ?_
  rw [N.norm_smul, abs_zero, zero_mul]

private lemma normed_neg_eq_neg_one_smul {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.neg u = N.smul (-1) u := by
  have h1 : N.add u (N.smul (-1) u) = N.zero := by
    calc N.add u (N.smul (-1) u)
        = N.add (N.smul 1 u) (N.smul (-1) u) := by rw [N.one_smul]
      _ = N.smul (1 + (-1)) u := (N.add_smul 1 (-1) u).symm
      _ = N.smul 0 u := by norm_num
      _ = N.zero := normed_zero_smul N u
  calc N.neg u
      = N.add (N.neg u) N.zero := (normed_add_zero N _).symm
    _ = N.add (N.neg u) (N.add u (N.smul (-1) u)) := by rw [h1]
    _ = N.add (N.add (N.neg u) u) (N.smul (-1) u) := (N.add_assoc _ _ _).symm
    _ = N.add N.zero (N.smul (-1) u) := by rw [N.neg_add_cancel]
    _ = N.smul (-1) u := N.zero_add _

private lemma normed_norm_neg {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.norm (N.neg u) = N.norm u := by
  rw [normed_neg_eq_neg_one_smul, N.norm_smul]; norm_num

private lemma normed_norm_sub_comm {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u v : V) :
    N.norm (N.add u (N.neg v)) = N.norm (N.add v (N.neg u)) := by
  have heq : N.neg (N.add u (N.neg v)) = N.add v (N.neg u) := by
    rw [normed_neg_eq_neg_one_smul N (N.add u (N.neg v)), N.smul_add,
      ← normed_neg_eq_neg_one_smul N u, normed_neg_eq_neg_one_smul N v,
      ← N.mul_smul, show (-1 : ℝ) * (-1) = 1 by norm_num, N.one_smul, N.add_comm]
  rw [← normed_norm_neg N (N.add u (N.neg v)), heq]

private lemma normed_sub_self {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u : V) :
    N.add u (N.neg u) = N.zero :=
  normed_add_neg_cancel N u

private lemma normed_norm_sub_le {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u v w : V) :
    N.norm (N.add u (N.neg w)) ≤ N.norm (N.add u (N.neg v)) + N.norm (N.add v (N.neg w)) := by
  have hdec : N.add u (N.neg w) = N.add (N.add u (N.neg v)) (N.add v (N.neg w)) := by
    rw [N.add_assoc, ← N.add_assoc (N.neg v) v (N.neg w), N.neg_add_cancel, N.zero_add]
  rw [hdec]; exact N.norm_add_le _ _

private lemma normed_abs_norm_sub_le {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) (u v : V) :
    |N.norm u - N.norm v| ≤ N.norm (N.add u (N.neg v)) := by
  rw [abs_le]; constructor
  · have h : N.norm v ≤ N.norm u + N.norm (N.add v (N.neg u)) := by
      have hd : v = N.add u (N.add v (N.neg u)) := by
        rw [N.add_comm v (N.neg u), ← N.add_assoc, normed_add_neg_cancel, N.zero_add]
      conv_lhs => rw [hd]
      exact N.norm_add_le _ _
    rw [normed_norm_sub_comm] at h; linarith
  · have h : N.norm u ≤ N.norm v + N.norm (N.add u (N.neg v)) := by
      have hd : u = N.add v (N.add u (N.neg v)) := by
        rw [N.add_comm u (N.neg v), ← N.add_assoc, normed_add_neg_cancel, N.zero_add]
      conv_lhs => rw [hd]
      exact N.norm_add_le _ _
    linarith

private lemma normed_limit_unique {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V)
    {u : ℕ → V} {v w : V}
    (hv : TINT_DEF_00035_TendstoNorm N u v) (hw : TINT_DEF_00035_TendstoNorm N u w) :
    v = w := by
  have hn0 : N.norm (N.add v (N.neg w)) = 0 := by
    apply le_antisymm _ (N.norm_nonneg _)
    by_contra hpos; push Not at hpos
    have hε : 0 < N.norm (N.add v (N.neg w)) / 2 := by linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hv) _ hε
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hw) _ hε
    let k := max N₁ N₂
    have h1 := hN₁ k (le_max_left _ _); rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at h1
    have h2 := hN₂ k (le_max_right _ _); rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at h2
    have htri := normed_norm_sub_le N v (u k) w
    rw [normed_norm_sub_comm N v (u k)] at htri
    linarith
  have h0 : N.add v (N.neg w) = N.zero := (N.norm_eq_zero_iff _).mp hn0
  calc v = N.add v N.zero := (normed_add_zero N v).symm
    _ = N.add v (N.add (N.neg w) w) := by rw [N.neg_add_cancel]
    _ = N.add (N.add v (N.neg w)) w := (N.add_assoc _ _ _).symm
    _ = N.add N.zero w := by rw [h0]
    _ = w := N.zero_add w

private lemma inner_add_right_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V)
    (u v w : V) : H.inner u (H.add v w) = H.inner u v + H.inner u w := by
  rw [H.inner_symm, H.inner_add_left, H.inner_symm v u, H.inner_symm w u]

private lemma inner_smul_right_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V)
    (a : ℝ) (u v : V) : H.inner u (H.smul a v) = a * H.inner u v := by
  rw [H.inner_symm, H.inner_smul_left, H.inner_symm v u]

private lemma inner_zero_left_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (v : V) :
    H.inner H.zero v = 0 := by
  have h := H.inner_add_left H.zero H.zero v
  rw [H.zero_add] at h; linarith

private lemma inner_zero_right_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u : V) :
    H.inner u H.zero = 0 := by
  rw [H.inner_symm, inner_zero_left_hd]

private lemma inner_neg_left_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u v : V) :
    H.inner (H.neg u) v = -H.inner u v := by
  have h := H.inner_add_left (H.neg u) u v
  rw [H.neg_add_cancel, inner_zero_left_hd] at h; linarith

private lemma inner_neg_right_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u v : V) :
    H.inner u (H.neg v) = -H.inner u v := by
  rw [H.inner_symm, inner_neg_left_hd, H.inner_symm]

private lemma inner_norm_sq_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u : V) :
    (innerInducedNorm H u) ^ 2 = H.inner u u :=
  Real.sq_sqrt (H.inner_self_nonneg u)

private lemma inner_norm_add_sq_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u v : V) :
    (innerInducedNorm H (H.add u v)) ^ 2 =
      (innerInducedNorm H u) ^ 2 + 2 * H.inner u v + (innerInducedNorm H v) ^ 2 := by
  rw [inner_norm_sq_hd, inner_norm_sq_hd, inner_norm_sq_hd,
    H.inner_add_left, inner_add_right_hd, inner_add_right_hd, H.inner_symm v u]; ring

private lemma inner_norm_sub_sq_hd {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V) (u v : V) :
    (innerInducedNorm H (H.add u (H.neg v))) ^ 2 =
      (innerInducedNorm H u) ^ 2 - 2 * H.inner u v + (innerInducedNorm H v) ^ 2 := by
  rw [inner_norm_sq_hd, inner_norm_sq_hd, inner_norm_sq_hd,
    H.inner_add_left, inner_add_right_hd, inner_add_right_hd,
    inner_neg_right_hd, inner_neg_left_hd, inner_neg_left_hd, inner_neg_right_hd, H.inner_symm v u]; ring

private lemma ofReal_zero_hd : ofReal 0 = 0 := by
  rw [ofReal_of_nonneg (le_rfl : (0 : ℝ) ≤ 0)]; rfl

private lemma ofReal_one_hd : ofReal 1 = 1 := by
  rw [ofReal_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)]; rfl

private lemma ofReal_mono_hd {a b : ℝ} (h : a ≤ b) : ofReal a ≤ ofReal b :=
  max_le_max h le_rfl

private lemma rpow_pos_hd {x : ℝ} (hx : 0 < x) (p : ℝ) : 0 < TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; rw [if_pos hx]; exact TINT_LEM_00011_exp_pos _

private lemma rpow_nonneg_hd (x p : ℝ) : 0 ≤ TINT_LEM_00011_rpow x p := by
  unfold TINT_LEM_00011_rpow; split_ifs
  · exact le_of_lt (TINT_LEM_00011_exp_pos _)
  · exact le_rfl

private lemma rpow_mul_hd {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hq : 0 < q) :
    TINT_LEM_00011_rpow (TINT_LEM_00011_rpow x p) q = TINT_LEM_00011_rpow x (p * q) :=
  TINT_LEM_00011_rpow_properties.2.2.2.2.1 x p q hx hp hq

private lemma rpow_one_right_hd {x : ℝ} (hx : 0 ≤ x) : TINT_LEM_00011_rpow x 1 = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
  · unfold TINT_LEM_00011_rpow; rw [if_pos hpos, one_mul, TINT_LEM_00011_ln_properties.1 x hpos]

private lemma rpow_add_hd {x : ℝ} (hx : 0 < x) (p q : ℝ) :
    TINT_LEM_00011_rpow x (p + q) = TINT_LEM_00011_rpow x p * TINT_LEM_00011_rpow x q := by
  unfold TINT_LEM_00011_rpow; rw [if_pos hx, if_pos hx, if_pos hx, add_mul, TINT_LEM_00011_exp_add]

private noncomputable def simpleIndicatorHD {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    {E : Set X} (hE : E ∈ M.sets) : TINT_DEF_00024_SimpleNNFun M where
  toFun := TINT_DEF_00024_indicator E
  nonneg := indicator_nonneg E
  measurable := realMeasurable_indicator hE
  finite_range := (({0, 1} : Set ℝ).toFinite).subset fun _ ⟨x, hx⟩ => by
    subst hx; unfold TINT_DEF_00024_indicator; split_ifs <;> simp

private lemma nnIntegral_indicator_hd {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {E : Set X} (hE : E ∈ M.sets) :
    TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator E) = μ E := by
  let hs := simpleIndicatorHD M hE
  have hcons := TINT_PRO_00032_consistent_simple μ hs
  have heq : hs.toNNFun = TINT_DEF_00024_nnIndicator E := by
    funext x; unfold TINT_DEF_00024_SimpleNNFun.toNNFun TINT_DEF_00024_nnIndicator
    by_cases hx : x ∈ E
    · rw [if_pos hx]; apply ext_finite; show TINT_DEF_00024_indicator E x = 1; exact if_pos hx
    · rw [if_neg hx]; apply ext_finite; show TINT_DEF_00024_indicator E x = 0; exact if_neg hx
  rw [← heq, hcons]
  have hrepr := TINT_PRO_00031_repr_independent μ hs ({0} : Finset ℕ) (fun _ => 1)
    (fun _ => E) (fun _ _ => zero_le_one) (fun _ _ => hE) fun x => by
    simp only [Finset.sum_singleton, one_mul]; rfl
  rw [hrepr, Finset.sum_singleton, ofReal_one_hd, one_mul]

private lemma realMeasurable_const_hd {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) (c : ℝ) :
    TINT_DEF_00023_RealMeasurable M (fun _ => c) :=
  extMeasurable_const M (.finite c)

private lemma realMeasurable_sign {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → ℝ} (hg : TINT_DEF_00023_RealMeasurable M g) :
    TINT_DEF_00023_RealMeasurable M (fun x => if 0 < g x then 1 else if g x < 0 then -1 else 0) := by
  have hpos_m : { x | 0 < g x } ∈ M.sets := hg 0
  have hneg_m : { x | g x < 0 } ∈ M.sets := by
    have h1 : TINT_DEF_00023_RealMeasurable M (fun x => (-1 : ℝ) * g x) :=
      realMeasurable_mul (realMeasurable_const_hd M (-1)) hg
    convert h1 0 using 1; ext x; simp only [Set.mem_setOf_eq]
    change g x < 0 ↔ 0 < (-1 : ℝ) * g x; constructor <;> intro h <;> linarith
  have heq : (fun x => if 0 < g x then (1 : ℝ) else if g x < 0 then -1 else 0) =
      fun x => TINT_DEF_00024_indicator { y | 0 < g y } x +
        (-1 : ℝ) * TINT_DEF_00024_indicator { y | g y < 0 } x := by
    funext x; unfold TINT_DEF_00024_indicator
    by_cases h1 : 0 < g x
    · simp only [if_pos h1, Set.mem_setOf_eq, if_neg (show ¬ g x < 0 by linarith)]; ring
    · by_cases h2 : g x < 0
      · simp only [if_neg h1, if_pos h2, Set.mem_setOf_eq]; ring
      · simp only [if_neg h1, if_neg h2, Set.mem_setOf_eq]; ring
  rw [heq]
  exact realMeasurable_add (realMeasurable_indicator hpos_m)
    (realMeasurable_mul (realMeasurable_const_hd M (-1)) (realMeasurable_indicator hneg_m))

private lemma realMeasurable_rpow_abs {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    {g : X → ℝ} (hg : TINT_DEF_00023_RealMeasurable M g) {r : ℝ} (hr : 0 < r) :
    TINT_DEF_00023_RealMeasurable M (fun x => TINT_LEM_00011_rpow |g x| r) := fun c => by
  by_cases hc : c < 0
  · have : { x | TINT_DEF_00015_ExtReal.finite c < .finite (TINT_LEM_00011_rpow |g x| r) } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      show c < TINT_LEM_00011_rpow |g x| r
      exact lt_of_lt_of_le hc (rpow_nonneg_hd _ _)
    rw [this]; exact M.univ_mem
  · push Not at hc
    have h1 : { x | TINT_DEF_00015_ExtReal.finite c < .finite (TINT_LEM_00011_rpow |g x| r) } =
        { x | TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow c (1 / r)) (rpow_nonneg_hd _ _) <
          extAbs (ofRealFun g x) } := by
      ext x; simp only [Set.mem_setOf_eq]
      change c < TINT_LEM_00011_rpow |g x| r ↔
        TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow c (1 / r)) (rpow_nonneg_hd _ _) <
          extAbs (.finite (g x))
      rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
      constructor
      · intro hlt
        have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 (1 / r) (by positivity))
          (Set.mem_Ici.mpr hc) (Set.mem_Ici.mpr (rpow_nonneg_hd _ _)) hlt
        dsimp only at h
        rwa [rpow_mul_hd (abs_nonneg _) hr (by positivity), mul_one_div_cancel (ne_of_gt hr),
          rpow_one_right_hd (abs_nonneg _)] at h
      · intro hlt
        have h := (TINT_LEM_00011_rpow_properties.2.2.2.2.2.2.2 r hr)
          (Set.mem_Ici.mpr (rpow_nonneg_hd _ _)) (Set.mem_Ici.mpr (abs_nonneg _)) hlt
        dsimp only at h
        rwa [rpow_mul_hd hc (by positivity) hr, one_div_mul_cancel (ne_of_gt hr),
          rpow_one_right_hd hc] at h
    rw [h1]
    exact nnMeasurable_extAbs (f := ofRealFun g) hg (TINT_LEM_00011_rpow c (1 / r))

/-! ### `TINT-DEF-00038` (§8.6.1): Funcionales lineales acotados, dual `V*` y ortogonalidad -/

/-- `TINT-DEF-00038` (Parte 1a): Funcional lineal acotado `Λ : V → ℝ` sobre un espacio normado real. -/
structure TINT_DEF_00038_BoundedLinearFunctional {V : Type*}
    (N : TINT_DEF_00035_RealNormedSpace V) where
  toFun : V → ℝ
  map_add : ∀ u v, toFun (N.add u v) = toFun u + toFun v
  map_smul : ∀ a u, toFun (N.smul a u) = a * toFun u
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |toFun v| ≤ C * N.norm v

/-- `TINT-DEF-00038` (Parte 1b): Norma de operador `‖Λ‖_{V*}`. -/
noncomputable def TINT_DEF_00038_opNorm {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    (Λ : TINT_DEF_00038_BoundedLinearFunctional N) : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧ ∀ v, |Λ.toFun v| ≤ C * N.norm v }

private lemma opNorm_set_bddBelow {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    (Λ : TINT_DEF_00038_BoundedLinearFunctional N) :
    BddBelow { C : ℝ | 0 ≤ C ∧ ∀ v, |Λ.toFun v| ≤ C * N.norm v } :=
  ⟨0, fun _ h => h.1⟩

private lemma opNorm_set_nonempty {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    (Λ : TINT_DEF_00038_BoundedLinearFunctional N) :
    { C : ℝ | 0 ≤ C ∧ ∀ v, |Λ.toFun v| ≤ C * N.norm v }.Nonempty :=
  let ⟨C, hC0, hCb⟩ := Λ.bounded; ⟨C, hC0, hCb⟩

lemma TINT_DEF_00038_opNorm_nonneg {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    (Λ : TINT_DEF_00038_BoundedLinearFunctional N) :
    0 ≤ TINT_DEF_00038_opNorm Λ :=
  le_csInf (opNorm_set_nonempty Λ) fun _ h => h.1

lemma TINT_DEF_00038_opNorm_le {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    (Λ : TINT_DEF_00038_BoundedLinearFunctional N) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v, |Λ.toFun v| ≤ C * N.norm v) :
    TINT_DEF_00038_opNorm Λ ≤ C :=
  csInf_le (opNorm_set_bddBelow Λ) ⟨hC, hb⟩

lemma TINT_DEF_00038_opNorm_bound {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    (Λ : TINT_DEF_00038_BoundedLinearFunctional N) (v : V) :
    |Λ.toFun v| ≤ TINT_DEF_00038_opNorm Λ * N.norm v := by
  by_cases hv : N.norm v = 0
  · have hv0 : v = N.zero := (N.norm_eq_zero_iff v).mp hv
    have hΛ0 : Λ.toFun N.zero = 0 := by
      have h := Λ.map_add N.zero N.zero; rw [N.zero_add] at h; linarith
    rw [hv0, hΛ0, abs_zero, (N.norm_eq_zero_iff N.zero).mpr rfl, mul_zero]
  · have hpos : 0 < N.norm v := lt_of_le_of_ne (N.norm_nonneg v) (Ne.symm hv)
    have hle : |Λ.toFun v| / N.norm v ≤ TINT_DEF_00038_opNorm Λ :=
      le_csInf (opNorm_set_nonempty Λ) fun C hC => (div_le_iff₀ hpos).mpr (hC.2 v)
    exact (div_le_iff₀ hpos).mp hle

private lemma functional_ext {V : Type*} {N : TINT_DEF_00035_RealNormedSpace V}
    {Λ₁ Λ₂ : TINT_DEF_00038_BoundedLinearFunctional N}
    (h : ∀ v, Λ₁.toFun v = Λ₂.toFun v) : Λ₁ = Λ₂ := by
  cases Λ₁; cases Λ₂; congr; exact funext h

/-- `TINT-DEF-00038` (Parte 1c): Espacio dual normado `V*`. -/
noncomputable def TINT_DEF_00038_dualSpace {V : Type*} (N : TINT_DEF_00035_RealNormedSpace V) :
    TINT_DEF_00035_RealNormedSpace (TINT_DEF_00038_BoundedLinearFunctional N) where
  zero := {
    toFun := fun _ => 0
    map_add := fun _ _ => by ring
    map_smul := fun _ _ => by ring
    bounded := ⟨0, le_rfl, fun _ => by simp⟩
  }
  add := fun Λ₁ Λ₂ => {
    toFun := fun v => Λ₁.toFun v + Λ₂.toFun v
    map_add := fun u v => by rw [Λ₁.map_add, Λ₂.map_add]; ring
    map_smul := fun a u => by rw [Λ₁.map_smul, Λ₂.map_smul]; ring
    bounded := by
      obtain ⟨C₁, hC₁, hb₁⟩ := Λ₁.bounded
      obtain ⟨C₂, hC₂, hb₂⟩ := Λ₂.bounded
      exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun v => by
        have := abs_add_le (Λ₁.toFun v) (Λ₂.toFun v)
        linarith [hb₁ v, hb₂ v]⟩
  }
  neg := fun Λ => {
    toFun := fun v => -Λ.toFun v
    map_add := fun u v => by rw [Λ.map_add]; ring
    map_smul := fun a u => by rw [Λ.map_smul]; ring
    bounded := by
      obtain ⟨C, hC, hb⟩ := Λ.bounded
      exact ⟨C, hC, fun v => by rw [abs_neg]; exact hb v⟩
  }
  smul := fun a Λ => {
    toFun := fun v => a * Λ.toFun v
    map_add := fun u v => by rw [Λ.map_add]; ring
    map_smul := fun b u => by rw [Λ.map_smul]; ring
    bounded := by
      obtain ⟨C, hC, hb⟩ := Λ.bounded
      exact ⟨|a| * C, mul_nonneg (abs_nonneg _) hC, fun v => by
        rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _)⟩
  }
  add_assoc := fun _ _ _ => functional_ext fun _ => add_assoc _ _ _
  add_comm := fun _ _ => functional_ext fun _ => add_comm _ _
  zero_add := fun _ => functional_ext fun _ => zero_add _
  neg_add_cancel := fun _ => functional_ext fun _ => neg_add_cancel _
  one_smul := fun _ => functional_ext fun _ => one_mul _
  mul_smul := fun _ _ _ => functional_ext fun _ => mul_assoc _ _ _
  smul_add := fun _ _ _ => functional_ext fun _ => mul_add _ _ _
  add_smul := fun _ _ _ => functional_ext fun _ => add_mul _ _ _
  norm := TINT_DEF_00038_opNorm
  norm_nonneg := TINT_DEF_00038_opNorm_nonneg
  norm_eq_zero_iff := fun Λ => ⟨fun h0 => functional_ext fun v => by
    have hb := TINT_DEF_00038_opNorm_bound Λ v
    rw [h0, zero_mul] at hb
    exact abs_nonpos_iff.mp hb, fun h0 => by
    rw [h0]; exact le_antisymm (TINT_DEF_00038_opNorm_le _ le_rfl fun _ => by simp)
      (TINT_DEF_00038_opNorm_nonneg _)⟩
  norm_smul := fun a Λ => by
    by_cases ha : a = 0
    · subst ha
      rw [show |0| * TINT_DEF_00038_opNorm Λ = 0 by simp]
      exact le_antisymm (TINT_DEF_00038_opNorm_le _ le_rfl fun v => by simp)
        (TINT_DEF_00038_opNorm_nonneg _)
    · apply le_antisymm
      · exact TINT_DEF_00038_opNorm_le _ (mul_nonneg (abs_nonneg _) (TINT_DEF_00038_opNorm_nonneg Λ))
          fun v => by
            show |a * Λ.toFun v| ≤ |a| * TINT_DEF_00038_opNorm Λ * N.norm v
            rw [abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (TINT_DEF_00038_opNorm_bound Λ v) (abs_nonneg _)
      · have hpos : 0 < |a| := abs_pos.mpr ha
        have hle : TINT_DEF_00038_opNorm Λ ≤
            |a|⁻¹ * TINT_DEF_00038_opNorm
              ⟨fun v => a * Λ.toFun v, fun u v => by rw [Λ.map_add]; ring,
                fun b u => by rw [Λ.map_smul]; ring,
                let ⟨C, hC, hb⟩ := Λ.bounded
                ⟨|a| * C, mul_nonneg (abs_nonneg _) hC, fun v => by
                  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _)⟩⟩ :=
          TINT_DEF_00038_opNorm_le Λ (mul_nonneg (inv_nonneg.mpr (le_of_lt hpos))
            (TINT_DEF_00038_opNorm_nonneg _)) fun v => by
            have hb := TINT_DEF_00038_opNorm_bound
              (⟨fun w => a * Λ.toFun w, fun u w => by rw [Λ.map_add]; ring,
                fun b u => by rw [Λ.map_smul]; ring,
                let ⟨C, hC, hb⟩ := Λ.bounded
                ⟨|a| * C, mul_nonneg (abs_nonneg _) hC, fun w => by
                  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb w) (abs_nonneg _)⟩⟩ :
                TINT_DEF_00038_BoundedLinearFunctional N) v
            change |a * Λ.toFun v| ≤ _ at hb
            rw [abs_mul] at hb
            calc |Λ.toFun v| = |a|⁻¹ * (|a| * |Λ.toFun v|) := by field_simp [ne_of_gt hpos]
              _ ≤ |a|⁻¹ * (_ * N.norm v) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hpos))
              _ = (|a|⁻¹ * _) * N.norm v := by ring
        calc |a| * TINT_DEF_00038_opNorm Λ
            ≤ |a| * (|a|⁻¹ * _) := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
          _ = _ := by field_simp [ne_of_gt hpos]
  norm_add_le := fun Λ₁ Λ₂ =>
    TINT_DEF_00038_opNorm_le _
      (add_nonneg (TINT_DEF_00038_opNorm_nonneg Λ₁) (TINT_DEF_00038_opNorm_nonneg Λ₂)) fun v => by
        show |Λ₁.toFun v + Λ₂.toFun v| ≤ (TINT_DEF_00038_opNorm Λ₁ + TINT_DEF_00038_opNorm Λ₂) * N.norm v
        have h := abs_add_le (Λ₁.toFun v) (Λ₂.toFun v)
        linarith [TINT_DEF_00038_opNorm_bound Λ₁ v, TINT_DEF_00038_opNorm_bound Λ₂ v]

/-- `TINT-DEF-00038` (Parte 2a): Relación de ortogonalidad `u ⊥ v`. -/
def TINT_DEF_00038_IsOrthogonal {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V)
    (u v : V) : Prop :=
  H.inner u v = 0

/-- `TINT-DEF-00038` (Parte 2b): Complemento ortogonal `M^⊥`. -/
def TINT_DEF_00038_orthComplement {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V)
    (S : Set V) : Set V :=
  { u | ∀ v ∈ S, H.inner u v = 0 }

/-! ### `TINT-THM-00047` (§8.6.2): Ley del paralelogramo y proyección ortogonal en `L²(μ)` -/

/-- `TINT-THM-00047` (Parte 1): Ley del paralelogramo en `L²(μ)`. -/
theorem TINT_THM_00047_parallelogram_L2 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (F G : TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num))) :
    let H := TINT_PRO_00038_l2Quot_innerProductSpace μ
    let N := innerToNormedSpace H
    (N.norm (N.add F G)) ^ 2 + (N.norm (N.add F (N.neg G))) ^ 2 =
      2 * (N.norm F) ^ 2 + 2 * (N.norm G) ^ 2 := by
  intro H N
  change (innerInducedNorm H (H.add F G)) ^ 2 + (innerInducedNorm H (H.add F (H.neg G))) ^ 2 =
    2 * (innerInducedNorm H F) ^ 2 + 2 * (innerInducedNorm H G) ^ 2
  rw [inner_norm_add_sq_hd, inner_norm_sub_sq_hd]
  ring

/-- Predicado de subespacio vectorial real de un espacio con producto interno. -/
def IsLinearSubspaceH {V : Type*} (H : TINT_DEF_00035_RealInnerProductSpace V)
    (S : Set V) : Prop :=
  H.zero ∈ S ∧ (∀ u ∈ S, ∀ v ∈ S, H.add u v ∈ S) ∧ (∀ a : ℝ, ∀ u ∈ S, H.smul a u ∈ S)

private lemma subspace_neg_mem {V : Type*} {H : TINT_DEF_00035_RealInnerProductSpace V}
    {S : Set V} (hS : IsLinearSubspaceH H S) {u : V} (hu : u ∈ S) : H.neg u ∈ S := by
  have h := normed_neg_eq_neg_one_smul (innerToNormedSpace H) u
  change H.neg u = H.smul (-1) u at h
  rw [h]; exact hS.2.2 (-1) u hu

private lemma one_le_two_hd : (1 : ℝ) ≤ 2 := by norm_num

/-- `TINT-THM-00047` (Parte 2): Existencia, unicidad y caracterización ortogonal de la
proyección `P_M F` sobre un subespacio vectorial cerrado `M ⊆ L²(μ)`. -/
theorem TINT_THM_00047_orthogonal_projection_L2 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (S : Set (TINT_DEF_00035_LpQuotient μ (.fin 2 one_le_two_hd)))
    (hS_sub : IsLinearSubspaceH (TINT_PRO_00038_l2Quot_innerProductSpace μ) S)
    (hS_cl : TINT_DEF_00035_IsClosedSet
      (innerToNormedSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ)) S)
    (F : TINT_DEF_00035_LpQuotient μ (.fin 2 one_le_two_hd)) :
    let H := TINT_PRO_00038_l2Quot_innerProductSpace μ
    let N := innerToNormedSpace H
    let d := sInf ((fun G => N.norm (N.add F (N.neg G))) '' S)
    ∃! P : TINT_DEF_00035_LpQuotient μ (.fin 2 one_le_two_hd),
      P ∈ S ∧ N.norm (N.add F (N.neg P)) = d ∧
      ∀ P' ∈ S, (P' = P ↔ H.add F (H.neg P') ∈ TINT_DEF_00038_orthComplement H S) := by
  intro H N d
  have hhilb := TINT_THM_00043_l2_hilbert μ
  have hd_ne : ((fun G => N.norm (N.add F (N.neg G))) '' S).Nonempty :=
    ⟨_, H.zero, hS_sub.1, rfl⟩
  have hd_bdd : BddBelow ((fun G => N.norm (N.add F (N.neg G))) '' S) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact N.norm_nonneg _⟩
  have hd_nn : 0 ≤ d := le_csInf hd_ne (by rintro _ ⟨_, _, rfl⟩; exact N.norm_nonneg _)
  have hd_le : ∀ G ∈ S, d ≤ N.norm (N.add F (N.neg G)) :=
    fun G hG => csInf_le hd_bdd ⟨G, hG, rfl⟩
  -- Identidad clave del paralelogramo para dos vectores `G₁, G₂ ∈ S`
  have hpara_dist : ∀ G₁ ∈ S, ∀ G₂ ∈ S,
      (N.norm (N.add G₁ (N.neg G₂))) ^ 2 ≤
        2 * (N.norm (N.add F (N.neg G₁))) ^ 2 + 2 * (N.norm (N.add F (N.neg G₂))) ^ 2 - 4 * d ^ 2 := by
    intro G₁ hG₁ G₂ hG₂
    let u := N.add F (N.neg G₁)
    let v := N.add F (N.neg G₂)
    have hpara := TINT_THM_00047_parallelogram_L2 μ u v
    have hsub_eq : N.norm (N.add u (N.neg v)) = N.norm (N.add G₁ (N.neg G₂)) := by
      have heq : N.add u (N.neg v) = N.add G₂ (N.neg G₁) := by
        dsimp only [u, v]
        rw [normed_neg_eq_neg_one_smul N (N.add F (N.neg G₂)), N.smul_add,
          ← normed_neg_eq_neg_one_smul N F, normed_neg_eq_neg_one_smul N G₂, ← N.mul_smul,
          show (-1 : ℝ) * (-1) = 1 by norm_num, N.one_smul]
        rw [N.add_assoc, ← N.add_assoc (N.neg G₁), N.add_comm (N.neg G₁) (N.neg F),
          N.add_assoc (N.neg F), ← N.add_assoc F (N.neg F), normed_add_neg_cancel, N.zero_add,
          N.add_comm]
      rw [heq, normed_norm_sub_comm]
    let mid := N.smul (1 / 2) (N.add G₁ G₂)
    have hmid_mem : mid ∈ S := hS_sub.2.2 (1 / 2) _ (hS_sub.2.1 G₁ hG₁ G₂ hG₂)
    have hadd_eq : N.add u v = N.smul 2 (N.add F (N.neg mid)) := by
      dsimp only [u, v, mid]
      rw [N.smul_add, normed_neg_eq_neg_one_smul N (N.smul (1 / 2) (N.add G₁ G₂)),
        ← N.mul_smul, ← N.mul_smul, show (2 : ℝ) * -1 * (1 / 2) = -1 by norm_num,
        N.smul_add, ← normed_neg_eq_neg_one_smul N G₁, ← normed_neg_eq_neg_one_smul N G₂]
      have h2F : N.smul (2 : ℝ) F = N.add F F := by
        calc N.smul (2 : ℝ) F = N.smul ((1 : ℝ) + 1) F := by norm_num
          _ = N.add (N.smul 1 F) (N.smul 1 F) := N.add_smul 1 1 F
          _ = N.add F F := by rw [N.one_smul]
      rw [h2F]
      simp only [N.add_assoc]
      congr 1; rw [N.add_comm (N.neg G₁), N.add_assoc]; congr 1; exact N.add_comm _ _
    have hadd_norm : 4 * d ^ 2 ≤ (N.norm (N.add u v)) ^ 2 := by
      rw [hadd_eq, N.norm_smul, abs_of_pos two_pos, mul_pow]
      have hdm := hd_le mid hmid_mem
      nlinarith
    have hpara' : (N.norm (N.add u v)) ^ 2 + (N.norm (N.add u (N.neg v))) ^ 2 =
        2 * (N.norm u) ^ 2 + 2 * (N.norm v) ^ 2 := hpara
    rw [hsub_eq] at hpara'
    linarith
  -- Sucesión minimizante (elección numerable `AC_omega`)
  have hex_seq : ∀ k : ℕ, ∃ G ∈ S, N.norm (N.add F (N.neg G)) < d + 1 / ((k : ℝ) + 1) := fun k => by
    have hlt : d < d + 1 / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨G, hG, rfl⟩, hGl⟩ := exists_lt_of_csInf_lt hd_ne hlt
    exact ⟨G, hG, hGl⟩
  choose Gseq hGmem hGlt using hex_seq
  have hGlim : Tendsto (fun k => N.norm (N.add F (N.neg (Gseq k)))) atTop (nhds d) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hd_le (Gseq k) (hGmem k)
    have h2 := hGlt k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h3 : 1 / ((k : ℝ) + 1) < ε := by
      have : 1 / ε < (k : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast Nat.le_trans hk (Nat.le_succ k))
      exact (div_lt_iff₀ hpos).mpr (by have := (div_lt_iff₀ hε).mp this; linarith)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have hGsq_lim : Tendsto (fun k => 2 * (N.norm (N.add F (N.neg (Gseq k)))) ^ 2) atTop (nhds (2 * d ^ 2)) :=
    (hGlim.pow 2).const_mul 2
  have hG_cauchy : TINT_DEF_00035_IsCauchy N Gseq := by
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hGsq_lim) _ hε2
    refine ⟨K, fun k hk m hm => ?_⟩
    have h1 := hK k hk; rw [Real.dist_eq, abs_lt] at h1
    have h2 := hK m hm; rw [Real.dist_eq, abs_lt] at h2
    have hp := hpara_dist (Gseq k) (hGmem k) (Gseq m) (hGmem m)
    have hsq_lt : (N.norm (N.add (Gseq k) (N.neg (Gseq m)))) ^ 2 < ε ^ 2 := by linarith
    nlinarith [N.norm_nonneg (N.add (Gseq k) (N.neg (Gseq m)))]
  obtain ⟨P, hP_tend⟩ := hhilb Gseq hG_cauchy
  have hP_mem : P ∈ S := hS_cl Gseq hGmem P hP_tend
  have hP_dist : N.norm (N.add F (N.neg P)) = d := by
    have ht : Tendsto (fun k => N.norm (N.add F (N.neg (Gseq k)))) atTop (nhds (N.norm (N.add F (N.neg P)))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hP_tend) ε hε
      refine ⟨K, fun k hk => ?_⟩
      have hd := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at hd
      have htri := normed_abs_norm_sub_le N (N.add F (N.neg (Gseq k))) (N.add F (N.neg P))
      have hsub_eq : N.norm (N.add (N.add F (N.neg (Gseq k))) (N.neg (N.add F (N.neg P)))) =
          N.norm (N.add (Gseq k) (N.neg P)) := by
        have heq : N.add (N.add F (N.neg (Gseq k))) (N.neg (N.add F (N.neg P))) =
            N.add P (N.neg (Gseq k)) := by
          rw [normed_neg_eq_neg_one_smul N (N.add F (N.neg P)), N.smul_add,
            ← normed_neg_eq_neg_one_smul N F, normed_neg_eq_neg_one_smul N P, ← N.mul_smul,
            show (-1 : ℝ) * (-1) = 1 by norm_num, N.one_smul]
          rw [N.add_assoc, ← N.add_assoc (N.neg (Gseq k)), N.add_comm (N.neg (Gseq k)) (N.neg F),
            N.add_assoc (N.neg F), ← N.add_assoc F (N.neg F), normed_add_neg_cancel, N.zero_add,
            N.add_comm]
        rw [heq, normed_norm_sub_comm]
      rw [hsub_eq] at htri; rw [Real.dist_eq]; exact lt_of_le_of_lt htri hd
    exact tendsto_nhds_unique ht hGlim
  -- Unicidad de minimizante
  have hmin_uniq : ∀ Q ∈ S, N.norm (N.add F (N.neg Q)) = d → Q = P := by
    intro Q hQ hQd
    have hp := hpara_dist Q hQ P hP_mem
    rw [hQd, hP_dist] at hp
    have h0 : N.norm (N.add Q (N.neg P)) = 0 := by nlinarith [N.norm_nonneg (N.add Q (N.neg P))]
    have hdiff0 : N.add Q (N.neg P) = N.zero := (N.norm_eq_zero_iff _).mp h0
    calc Q = N.add Q N.zero := (normed_add_zero N Q).symm
      _ = N.add Q (N.add (N.neg P) P) := by rw [N.neg_add_cancel]
      _ = N.add (N.add Q (N.neg P)) P := (N.add_assoc _ _ _).symm
      _ = N.add N.zero P := by rw [hdiff0]
      _ = P := N.zero_add P
  -- Caracterización ortogonal
  have horth_P : H.add F (H.neg P) ∈ TINT_DEF_00038_orthComplement H S := by
    intro W hW
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (innerInducedNorm H W) ^ 2 -
        2 * t * H.inner (H.add F (H.neg P)) W := fun t => by
      have hm : H.add P (H.smul t W) ∈ S := hS_sub.2.1 P hP_mem _ (hS_sub.2.2 t W hW)
      have hdm := hd_le _ hm
      have hsq : d ^ 2 ≤ (N.norm (N.add F (N.neg (H.add P (H.smul t W))))) ^ 2 := by nlinarith
      have hrew : N.add F (N.neg (H.add P (H.smul t W))) =
          H.add (H.add F (H.neg P)) (H.neg (H.smul t W)) := by
        change H.add F (H.neg (H.add P (H.smul t W))) = _
        have hneg_add : H.neg (H.add P (H.smul t W)) = H.add (H.neg P) (H.neg (H.smul t W)) := by
          change N.neg (N.add P (N.smul t W)) = N.add (N.neg P) (N.neg (N.smul t W))
          rw [normed_neg_eq_neg_one_smul N (N.add P (N.smul t W)), N.smul_add,
            ← normed_neg_eq_neg_one_smul N P, ← normed_neg_eq_neg_one_smul N (N.smul t W)]
        rw [hneg_add, ← H.add_assoc]
      rw [hrew] at hsq
      change d ^ 2 ≤ (innerInducedNorm H (H.add (H.add F (H.neg P)) (H.neg (H.smul t W)))) ^ 2 at hsq
      rw [inner_norm_sub_sq_hd, inner_smul_right_hd] at hsq
      have hsn : (innerInducedNorm H (H.smul t W)) ^ 2 = t ^ 2 * (innerInducedNorm H W) ^ 2 := by
        change (N.norm (N.smul t W)) ^ 2 = t ^ 2 * (N.norm W) ^ 2
        rw [N.norm_smul, mul_pow, sq_abs]
      have hPn : (innerInducedNorm H (H.add F (H.neg P))) ^ 2 = d ^ 2 := by
        change (N.norm (N.add F (N.neg P))) ^ 2 = d ^ 2; rw [hP_dist]
      linarith
    by_cases hW0 : W = H.zero
    · rw [hW0, inner_zero_right_hd]
    · have hWn_pos : 0 < (innerInducedNorm H W) ^ 2 := by
        have hpos : 0 < innerInducedNorm H W :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (fun h => hW0 ((N.norm_eq_zero_iff W).mp h)))
        exact sq_pos_of_pos hpos
      have h := hquad (H.inner (H.add F (H.neg P)) W / (innerInducedNorm H W) ^ 2)
      have hcalc : (H.inner (H.add F (H.neg P)) W / (innerInducedNorm H W) ^ 2) ^ 2 *
            (innerInducedNorm H W) ^ 2 -
          2 * (H.inner (H.add F (H.neg P)) W / (innerInducedNorm H W) ^ 2) *
            H.inner (H.add F (H.neg P)) W =
          -(H.inner (H.add F (H.neg P)) W) ^ 2 / (innerInducedNorm H W) ^ 2 := by
        field_simp [ne_of_gt hWn_pos]; ring
      rw [hcalc] at h
      have hsq_le : (H.inner (H.add F (H.neg P)) W) ^ 2 ≤ 0 := by
        have := (le_div_iff₀ hWn_pos).mp h; linarith
      nlinarith
  have hchar : ∀ P' ∈ S, (P' = P ↔ H.add F (H.neg P') ∈ TINT_DEF_00038_orthComplement H S) := by
    intro P' hP'
    constructor
    · rintro rfl; exact horth_P
    · intro ho'
      refine hmin_uniq P' hP' (le_antisymm ?_ (hd_le P' hP'))
      have hdiff_m : H.add P' (H.neg P) ∈ S := hS_sub.2.1 P' hP' _ (subspace_neg_mem hS_sub hP_mem)
      have hor : H.inner (H.add F (H.neg P')) (H.add P' (H.neg P)) = 0 := ho' _ hdiff_m
      have hdecomp : H.add F (H.neg P) = H.add (H.add F (H.neg P')) (H.add P' (H.neg P)) := by
        rw [H.add_assoc, ← H.add_assoc (H.neg P'), H.neg_add_cancel, H.zero_add]
      have hpyth : d ^ 2 = (innerInducedNorm H (H.add F (H.neg P'))) ^ 2 +
          (innerInducedNorm H (H.add P' (H.neg P))) ^ 2 := by
        have := inner_norm_add_sq_hd H (H.add F (H.neg P')) (H.add P' (H.neg P))
        rw [← hdecomp, hor, mul_zero, add_zero] at this
        change (N.norm (N.add F (N.neg P))) ^ 2 = _ at this
        rw [hP_dist] at this; exact this
      have hsq_le : (N.norm (N.add F (N.neg P'))) ^ 2 ≤ d ^ 2 := by
        change (innerInducedNorm H (H.add F (H.neg P'))) ^ 2 ≤ d ^ 2
        linarith [sq_nonneg (innerInducedNorm H (H.add P' (H.neg P)))]
      nlinarith [N.norm_nonneg (N.add F (N.neg P'))]
  exact ⟨P, ⟨hP_mem, hP_dist, hchar⟩, fun Q ⟨hQm, hQd, _⟩ => hmin_uniq Q hQm hQd⟩

/-- `TINT-THM-00047` (Parte 3): Descomposición ortogonal, Pitágoras y linealidad/contractividad
del proyector `P_M`. -/
theorem TINT_THM_00047_orthogonal_decomposition_L2 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (S : Set (TINT_DEF_00035_LpQuotient μ (.fin 2 one_le_two_hd)))
    (hS_sub : IsLinearSubspaceH (TINT_PRO_00038_l2Quot_innerProductSpace μ) S)
    (_hS_cl : TINT_DEF_00035_IsClosedSet
      (innerToNormedSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ)) S) :
    let H := TINT_PRO_00038_l2Quot_innerProductSpace μ
    let N := innerToNormedSpace H
    let Sperp := TINT_DEF_00038_orthComplement H S
    IsLinearSubspaceH H Sperp ∧
    TINT_DEF_00035_IsClosedSet N Sperp ∧
    S ∩ Sperp = {H.zero} ∧
    ∀ (F : TINT_DEF_00035_LpQuotient μ (.fin 2 one_le_two_hd))
      (P : TINT_DEF_00035_LpQuotient μ (.fin 2 one_le_two_hd)),
      P ∈ S → H.add F (H.neg P) ∈ Sperp →
      (∀ G ∈ S, ∀ U ∈ Sperp, F = H.add G U → G = P ∧ U = H.add F (H.neg P)) ∧
      (N.norm F) ^ 2 = (N.norm P) ^ 2 + (N.norm (H.add F (H.neg P))) ^ 2 ∧
      N.norm P ≤ N.norm F := by
  intro H N Sperp
  have hSperp_sub : IsLinearSubspaceH H Sperp :=
    ⟨fun v _ => inner_zero_left_hd H v,
     fun u hu v hv w hw => by rw [H.inner_add_left, hu w hw, hv w hw, add_zero],
     fun a u hu w hw => by rw [H.inner_smul_left, hu w hw, mul_zero]⟩
  have hSperp_cl : TINT_DEF_00035_IsClosedSet N Sperp := by
    intro u hu v hv w hw
    have hle0 : |H.inner v w| ≤ 0 := by
      by_contra hpos; push Not at hpos
      let ε := |H.inner v w| / (N.norm w + 1)
      have hε : 0 < ε := div_pos hpos (by linarith [N.norm_nonneg w])
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hv) ε hε
      have hd := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at hd
      have heq : H.inner v w = H.inner (H.add v (H.neg (u K))) w := by
        rw [H.inner_add_left, inner_neg_left_hd, hu K w hw, neg_zero, add_zero]
      have hcs := inner_cauchy_schwarz H (H.add v (H.neg (u K))) w
      rw [← heq] at hcs
      have hsw : innerInducedNorm H (H.add v (H.neg (u K))) = N.norm (N.add (u K) (N.neg v)) :=
        normed_norm_sub_comm N v (u K)
      rw [hsw] at hcs
      have h1 : N.norm (N.add (u K) (N.neg v)) * N.norm w < ε * (N.norm w + 1) := by
        have hnn := N.norm_nonneg (N.add (u K) (N.neg v))
        calc N.norm (N.add (u K) (N.neg v)) * N.norm w
            ≤ N.norm (N.add (u K) (N.neg v)) * (N.norm w + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hnn
          _ < ε * (N.norm w + 1) := mul_lt_mul_of_pos_right hd (by linarith [N.norm_nonneg w])
      have h2 : ε * (N.norm w + 1) = |H.inner v w| := by
        dsimp only [ε]; field_simp [show N.norm w + 1 ≠ 0 by linarith [N.norm_nonneg w]]
      have hcs' : |H.inner v w| ≤ N.norm (N.add (u K) (N.neg v)) * N.norm w := hcs
      linarith
    exact abs_nonpos_iff.mp hle0
  have hinter : S ∩ Sperp = {H.zero} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact (H.inner_self_eq_zero_iff u).mp (h2 u h1)
    · rintro rfl; exact ⟨hS_sub.1, hSperp_sub.1⟩
  refine ⟨hSperp_sub, hSperp_cl, hinter, fun F P hPS hRperp => ?_⟩
  have huniq : ∀ G ∈ S, ∀ U ∈ Sperp, F = H.add G U → G = P ∧ U = H.add F (H.neg P) := by
    intro G hG U hU hF
    have hdiff_eq : H.add G (H.neg P) = H.add (H.add F (H.neg P)) (H.neg U) := by
      rw [hF, H.add_comm G U, H.add_assoc, H.add_assoc,
        H.add_comm (H.neg P) (H.neg U)]
      symm
      calc H.add U (H.add G (H.add (H.neg U) (H.neg P)))
          = H.add U (H.add (H.add G (H.neg U)) (H.neg P)) := by rw [← H.add_assoc G]
        _ = H.add U (H.add (H.add (H.neg U) G) (H.neg P)) := by rw [H.add_comm G (H.neg U)]
        _ = H.add U (H.add (H.neg U) (H.add G (H.neg P))) := by rw [H.add_assoc (H.neg U)]
        _ = H.add (H.add U (H.neg U)) (H.add G (H.neg P)) := (H.add_assoc _ _ _).symm
        _ = H.add H.zero (H.add G (H.neg P)) := by rw [show H.add U (H.neg U) = H.zero from normed_add_neg_cancel N U]
        _ = H.add G (H.neg P) := H.zero_add _
    have hmem1 : H.add G (H.neg P) ∈ S := hS_sub.2.1 G hG _ (subspace_neg_mem hS_sub hPS)
    have hmem2 : H.add G (H.neg P) ∈ Sperp := by
      rw [hdiff_eq]; exact hSperp_sub.2.1 _ hRperp _ (subspace_neg_mem hSperp_sub hU)
    have hz : H.add G (H.neg P) = H.zero := by
      have : H.add G (H.neg P) ∈ ({H.zero} : Set _) := hinter ▸ ⟨hmem1, hmem2⟩
      exact this
    have hGP : G = P := by
      calc G = H.add G H.zero := (normed_add_zero N G).symm
        _ = H.add G (H.add (H.neg P) P) := by rw [H.neg_add_cancel]
        _ = H.add (H.add G (H.neg P)) P := (H.add_assoc _ _ _).symm
        _ = H.add H.zero P := by rw [hz]
        _ = P := H.zero_add P
    refine ⟨hGP, ?_⟩
    subst hGP
    rw [hF, H.add_comm G U, H.add_assoc, show H.add G (H.neg G) = H.zero from normed_add_neg_cancel N G]
    exact (normed_add_zero N U).symm
  have hpyth : (N.norm F) ^ 2 = (N.norm P) ^ 2 + (N.norm (H.add F (H.neg P))) ^ 2 := by
    have hdec : F = H.add P (H.add F (H.neg P)) := by
      rw [H.add_comm F (H.neg P), ← H.add_assoc, show H.add P (H.neg P) = H.zero from normed_add_neg_cancel N P,
        H.zero_add]
    have h := inner_norm_add_sq_hd H P (H.add F (H.neg P))
    rw [← hdec, H.inner_symm P (H.add F (H.neg P)), hRperp P hPS, mul_zero, add_zero] at h
    exact h
  exact ⟨huniq, hpyth, by nlinarith [N.norm_nonneg P, N.norm_nonneg F, N.norm_nonneg (H.add F (H.neg P))]⟩

/-! ### `TINT-THM-00048` (§8.6.3): Teorema de representación de Riesz–Fréchet (1907) en `L²(μ)` -/

/-- Aplicación canónica `Λ_G(F) := ⟨F, G⟩_{L²}` en `(L²(μ))*`. -/
noncomputable def TINT_THM_00048_rieszMap {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (G : TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num))) :
    TINT_DEF_00038_BoundedLinearFunctional
      (innerToNormedSpace (TINT_PRO_00038_l2Quot_innerProductSpace μ)) :=
  let H := TINT_PRO_00038_l2Quot_innerProductSpace μ
  { toFun := fun F => H.inner F G
    map_add := fun u v => H.inner_add_left u v G
    map_smul := fun a u => H.inner_smul_left a u G
    bounded := ⟨innerInducedNorm H G, Real.sqrt_nonneg _, fun F => by
      have h := inner_cauchy_schwarz H F G
      change |H.inner F G| ≤ innerInducedNorm H G * innerInducedNorm H F
      rwa [mul_comm] at h⟩ }

/-- `TINT-THM-00048`: Teorema de representación de Riesz–Fréchet (1907) en `L²(μ)`.
La aplicación `G ↦ Λ_G` es un isomorfismo lineal isométrico `L²(μ) ≃ (L²(μ))*`. -/
theorem TINT_THM_00048_riesz_frechet_L2 {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) :
    let H := TINT_PRO_00038_l2Quot_innerProductSpace μ
    let N := innerToNormedSpace H
    let D := TINT_DEF_00038_dualSpace N
    (∀ G₁ G₂, TINT_THM_00048_rieszMap μ (H.add G₁ G₂) =
      D.add (TINT_THM_00048_rieszMap μ G₁) (TINT_THM_00048_rieszMap μ G₂)) ∧
    (∀ a G, TINT_THM_00048_rieszMap μ (H.smul a G) =
      D.smul a (TINT_THM_00048_rieszMap μ G)) ∧
    (∀ G, TINT_DEF_00038_opNorm (TINT_THM_00048_rieszMap μ G) = N.norm G) ∧
    (∀ Λ : TINT_DEF_00038_BoundedLinearFunctional N,
      ∃! G : TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num)),
        TINT_THM_00048_rieszMap μ G = Λ ∧ TINT_DEF_00038_opNorm Λ = N.norm G) := by
  intro H N D
  have hnorm_eq : ∀ G, TINT_DEF_00038_opNorm (TINT_THM_00048_rieszMap μ G) = N.norm G := fun G => by
    apply le_antisymm
    · exact TINT_DEF_00038_opNorm_le _ (N.norm_nonneg G) fun F => by
        show |H.inner F G| ≤ N.norm G * N.norm F
        have h := inner_cauchy_schwarz H F G
        change |H.inner F G| ≤ innerInducedNorm H G * innerInducedNorm H F
        rwa [mul_comm] at h
    · by_cases hG0 : G = H.zero
      · rw [hG0, show N.norm H.zero = 0 from (N.norm_eq_zero_iff _).mpr rfl]
        exact TINT_DEF_00038_opNorm_nonneg _
      · have hpos : 0 < N.norm G :=
          lt_of_le_of_ne (N.norm_nonneg G) (Ne.symm fun h => hG0 ((N.norm_eq_zero_iff G).mp h))
        have hb := TINT_DEF_00038_opNorm_bound (TINT_THM_00048_rieszMap μ G) G
        change |H.inner G G| ≤ TINT_DEF_00038_opNorm (TINT_THM_00048_rieszMap μ G) * N.norm G at hb
        rw [abs_of_nonneg (H.inner_self_nonneg G), ← inner_norm_sq_hd H G] at hb
        have hb' : (N.norm G) ^ 2 ≤ TINT_DEF_00038_opNorm (TINT_THM_00048_rieszMap μ G) * N.norm G := hb
        nlinarith
  refine ⟨fun G₁ G₂ => functional_ext fun F => inner_add_right_hd H F G₁ G₂,
    fun a G => functional_ext fun F => inner_smul_right_hd H a F G,
    hnorm_eq, fun Λ => ?_⟩
  -- Unicidad
  have huniq : ∀ G₁ G₂, TINT_THM_00048_rieszMap μ G₁ = TINT_THM_00048_rieszMap μ G₂ → G₁ = G₂ := by
    intro G₁ G₂ heq
    have h0 : H.inner (H.add G₁ (H.neg G₂)) (H.add G₁ (H.neg G₂)) = 0 := by
      have h1 : H.inner (H.add G₁ (H.neg G₂)) G₁ = H.inner (H.add G₁ (H.neg G₂)) G₂ :=
        congrArg (fun L => L.toFun (H.add G₁ (H.neg G₂))) heq
      rw [inner_add_right_hd, inner_neg_right_hd, h1, add_neg_cancel]
    have hdiff0 := (H.inner_self_eq_zero_iff _).mp h0
    calc G₁ = H.add G₁ H.zero := (normed_add_zero N G₁).symm
      _ = H.add G₁ (H.add (H.neg G₂) G₂) := by rw [H.neg_add_cancel]
      _ = H.add (H.add G₁ (H.neg G₂)) G₂ := (H.add_assoc _ _ _).symm
      _ = H.add H.zero G₂ := by rw [hdiff0]
      _ = G₂ := H.zero_add G₂
  -- Existencia vía proyección ortogonal sobre `ker Λ`
  let K : Set (TINT_DEF_00035_LpQuotient μ (.fin 2 (by norm_num))) := { F | Λ.toFun F = 0 }
  have hΛ0 : Λ.toFun H.zero = 0 := by
    have h := Λ.map_add H.zero H.zero
    change Λ.toFun (H.add H.zero H.zero) = Λ.toFun H.zero + Λ.toFun H.zero at h
    rw [H.zero_add] at h; linarith
  have hK_sub : IsLinearSubspaceH H K :=
    ⟨hΛ0, fun u hu v hv => by
        show Λ.toFun (N.add u v) = 0; rw [Λ.map_add, hu, hv, add_zero],
      fun a u hu => by
        show Λ.toFun (N.smul a u) = 0; rw [Λ.map_smul, hu, mul_zero]⟩
  have hK_cl : TINT_DEF_00035_IsClosedSet N K := by
    intro u hu v hv
    show Λ.toFun v = 0
    have hle0 : |Λ.toFun v| ≤ 0 := by
      by_contra hpos; push Not at hpos
      let ε := |Λ.toFun v| / (TINT_DEF_00038_opNorm Λ + 1)
      have hε : 0 < ε := div_pos hpos (by linarith [TINT_DEF_00038_opNorm_nonneg Λ])
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hv) ε hε
      have hd := hN₀ N₀ le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at hd
      have heq : Λ.toFun v = Λ.toFun (N.add v (N.neg (u N₀))) := by
        have hneg : Λ.toFun (N.neg (u N₀)) = 0 := by
          rw [normed_neg_eq_neg_one_smul N, Λ.map_smul, hu N₀, mul_zero]
        rw [Λ.map_add, hneg, add_zero]
      have hb := TINT_DEF_00038_opNorm_bound Λ (N.add v (N.neg (u N₀)))
      rw [← heq, normed_norm_sub_comm N v (u N₀)] at hb
      have h1 : TINT_DEF_00038_opNorm Λ * N.norm (N.add (u N₀) (N.neg v)) <
          (TINT_DEF_00038_opNorm Λ + 1) * ε := by
        calc TINT_DEF_00038_opNorm Λ * N.norm (N.add (u N₀) (N.neg v))
            ≤ (TINT_DEF_00038_opNorm Λ + 1) * N.norm (N.add (u N₀) (N.neg v)) :=
              mul_le_mul_of_nonneg_right (by linarith) (N.norm_nonneg _)
          _ < (TINT_DEF_00038_opNorm Λ + 1) * ε :=
              mul_lt_mul_of_pos_left hd (by linarith [TINT_DEF_00038_opNorm_nonneg Λ])
      have h2 : (TINT_DEF_00038_opNorm Λ + 1) * ε = |Λ.toFun v| := by
        have hne : TINT_DEF_00038_opNorm Λ + 1 ≠ 0 := by linarith [TINT_DEF_00038_opNorm_nonneg Λ]
        dsimp only [ε]; field_simp [hne]
      linarith
    exact abs_nonpos_iff.mp hle0
  by_cases htriv : ∀ F, Λ.toFun F = 0
  · refine ⟨H.zero, ⟨functional_ext fun F => by
        show H.inner F H.zero = Λ.toFun F; rw [inner_zero_right_hd, htriv F],
      by
        have heq0 : Λ = TINT_THM_00048_rieszMap μ H.zero := functional_ext fun F => by
          show Λ.toFun F = H.inner F H.zero; rw [inner_zero_right_hd, htriv F]
        rw [heq0, hnorm_eq H.zero]⟩,
      fun G ⟨hG, _⟩ => huniq G H.zero (hG.trans (functional_ext fun F => by
        show Λ.toFun F = H.inner F H.zero; rw [inner_zero_right_hd, htriv F]))⟩
  · push Not at htriv
    obtain ⟨F₀, hF₀⟩ := htriv
    obtain ⟨P, ⟨hPK, _, hchar⟩, _⟩ := TINT_THM_00047_orthogonal_projection_L2 μ K hK_sub hK_cl F₀
    let W := H.add F₀ (H.neg P)
    have hW_perp : W ∈ TINT_DEF_00038_orthComplement H K := (hchar P hPK).mp rfl
    have hΛW : Λ.toFun W ≠ 0 := by
      have heq : Λ.toFun W = Λ.toFun F₀ := by
        have hneg : Λ.toFun (H.neg P) = 0 := by
          change Λ.toFun (N.neg P) = 0
          rw [normed_neg_eq_neg_one_smul N, Λ.map_smul, hPK, mul_zero]
        change Λ.toFun (N.add F₀ (N.neg P)) = _
        rw [Λ.map_add, show Λ.toFun (N.neg P) = 0 from hneg, add_zero]
      rwa [heq]
    have hW_ne : W ≠ H.zero := fun hz => hΛW (by rw [hz, hΛ0])
    have hWn_pos : 0 < H.inner W W :=
      lt_of_le_of_ne (H.inner_self_nonneg W) (Ne.symm fun h => hW_ne ((H.inner_self_eq_zero_iff W).mp h))
    let G := H.smul (Λ.toFun W / H.inner W W) W
    have hrep : TINT_THM_00048_rieszMap μ G = Λ := functional_ext fun F => by
      show H.inner F G = Λ.toFun F
      let Z := H.add (H.smul (Λ.toFun W) F) (H.neg (H.smul (Λ.toFun F) W))
      have hZK : Z ∈ K := by
        show Λ.toFun Z = 0
        change Λ.toFun (N.add (N.smul (Λ.toFun W) F) (N.neg (N.smul (Λ.toFun F) W))) = 0
        rw [Λ.map_add, Λ.map_smul, normed_neg_eq_neg_one_smul N, Λ.map_smul, Λ.map_smul]; ring
      have hor : H.inner W Z = 0 := hW_perp Z hZK
      dsimp only [Z] at hor
      rw [inner_add_right_hd, inner_smul_right_hd, inner_neg_right_hd, inner_smul_right_hd] at hor
      dsimp only [G]
      rw [inner_smul_right_hd, H.inner_symm F W]
      field_simp [ne_of_gt hWn_pos]
      linarith
    refine ⟨G, ⟨hrep, by rw [← hrep, hnorm_eq]⟩, fun G' ⟨hG', _⟩ => huniq G' G (hG'.trans hrep.symm)⟩

/-! ### `TINT-PRO-00042` (§8.6.4): Inmersión canónica `Φ : L^q(μ) → (L^p(μ))*` e isometría -/

/-- `TINT-PRO-00042` (Parte 1a): Funcional `Φ_G([f]) := ∫ f̃ g̃ dμ` asociado a `G ∈ L^q(μ)`. -/
noncomputable def TINT_PRO_00042_dualPairing {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (p : TINT_DEF_00034_Exponent)
    (G : TINT_DEF_00035_LpQuotient μ (TINT_DEF_00034_conjExponent p)) :
    TINT_DEF_00038_BoundedLinearFunctional (TINT_PRO_00038_lpQuot_normedSpace μ p) :=
  let q := TINT_DEF_00034_conjExponent p
  let hfn : TINT_DEF_00035_LpQuotient μ p → ℝ :=
    Quotient.lift (fun f => TINT_DEF_00028_l1Integral μ
        (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x *
          TINT_PRO_00037_realRep (Quotient.out G).1 x)) fun f₁ f₂ hrel => by
      have hrf₁ := TINT_PRO_00037_finite_ae_and_realRep μ f₁.2
      have hrf₂ := TINT_PRO_00037_finite_ae_and_realRep μ f₂.2
      have hrg := TINT_PRO_00037_finite_ae_and_realRep μ (Quotient.out G).2
      have hh := TINT_THM_00041_holder_l1 μ p f₁.2 (Quotient.out G).2
      have hae_eq : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
          ofRealFun (fun y => TINT_PRO_00037_realRep f₂.1 y *
            TINT_PRO_00037_realRep (Quotient.out G).1 y) x =
          ofRealFun (fun y => TINT_PRO_00037_realRep f₁.1 y *
            TINT_PRO_00037_realRep (Quotient.out G).1 y) x) :=
        ae_mono hrel fun x h12 => by
          show TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f₂.1 x * _) =
            .finite (TINT_PRO_00037_realRep f₁.1 x * _)
          congr 1; congr 1
          unfold TINT_PRO_00037_realRep; rw [h12]
      exact (TINT_PRO_00033_ae_invariance μ hh.1
        (realMeasurable_mul hrf₂.2.1 hrg.2.1) hae_eq).2.symm
  { toFun := hfn
    map_add := fun F₁ F₂ => by
      induction F₁ using Quotient.inductionOn with | h f₁ =>
      induction F₂ using Quotient.inductionOn with | h f₂ =>
      have h1 := (TINT_THM_00041_holder_l1 μ p f₁.2 (Quotient.out G).2).1
      have h2 := (TINT_THM_00041_holder_l1 μ p f₂.2 (Quotient.out G).2).1
      have hlin := (TINT_PRO_00033_linearity μ h1 h2 1 1).2
      rw [one_mul, one_mul] at hlin
      show TINT_DEF_00028_l1Integral μ (ofRealFun fun x =>
          TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f₁.1 f₂.1) x *
            TINT_PRO_00037_realRep (Quotient.out G).1 x) =
        TINT_DEF_00028_l1Integral μ (ofRealFun fun x =>
          TINT_PRO_00037_realRep f₁.1 x * TINT_PRO_00037_realRep (Quotient.out G).1 x) +
        TINT_DEF_00028_l1Integral μ (ofRealFun fun x =>
          TINT_PRO_00037_realRep f₂.1 x * TINT_PRO_00037_realRep (Quotient.out G).1 x)
      have heq : (ofRealFun fun x => TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd f₁.1 f₂.1) x *
            TINT_PRO_00037_realRep (Quotient.out G).1 x) =
          TINT_DEF_00028_l1Add
            (fun x => extSmul 1 (ofRealFun (fun y => TINT_PRO_00037_realRep f₁.1 y *
              TINT_PRO_00037_realRep (Quotient.out G).1 y) x))
            (fun x => extSmul 1 (ofRealFun (fun y => TINT_PRO_00037_realRep f₂.1 y *
              TINT_PRO_00037_realRep (Quotient.out G).1 y) x)) := by
        funext x; dsimp only [ofRealFun, TINT_DEF_00028_l1Add, extSmul, TINT_PRO_00037_realRep, extToReal,
          TINT_THM_00042_lpAdd]
        congr 1; ring
      rw [heq, hlin]
    map_smul := fun a F => by
      induction F using Quotient.inductionOn with | h f =>
      have h1 := (TINT_THM_00041_holder_l1 μ p f.2 (Quotient.out G).2).1
      have hlin := (TINT_PRO_00033_linearity μ h1 h1 a 0).2
      rw [zero_mul, add_zero] at hlin
      show TINT_DEF_00028_l1Integral μ (ofRealFun fun x =>
          TINT_PRO_00037_realRep (ofRealFun fun y => a * TINT_PRO_00037_realRep f.1 y) x *
            TINT_PRO_00037_realRep (Quotient.out G).1 x) =
        a * TINT_DEF_00028_l1Integral μ (ofRealFun fun x =>
          TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep (Quotient.out G).1 x)
      have heq : (ofRealFun fun x => TINT_PRO_00037_realRep (ofRealFun fun y => a * TINT_PRO_00037_realRep f.1 y) x *
            TINT_PRO_00037_realRep (Quotient.out G).1 x) =
          TINT_DEF_00028_l1Add
            (fun x => extSmul a (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
              TINT_PRO_00037_realRep (Quotient.out G).1 y) x))
            (fun x => extSmul 0 (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
              TINT_PRO_00037_realRep (Quotient.out G).1 y) x)) := by
        funext x
        have hrhs : TINT_DEF_00028_l1Add
            (fun y => extSmul a (ofRealFun (fun z => TINT_PRO_00037_realRep f.1 z *
              TINT_PRO_00037_realRep (Quotient.out G).1 z) y))
            (fun y => extSmul 0 (ofRealFun (fun z => TINT_PRO_00037_realRep f.1 z *
              TINT_PRO_00037_realRep (Quotient.out G).1 z) y)) x =
            TINT_DEF_00015_ExtReal.finite (a * (TINT_PRO_00037_realRep f.1 x *
              TINT_PRO_00037_realRep (Quotient.out G).1 x)) := by
          dsimp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_CNV_00002_mulMeasure,
            TINT_DEF_00015_mulPartial]; simp
        change TINT_DEF_00015_ExtReal.finite _ = _; rw [hrhs]
        congr 1; dsimp only [TINT_PRO_00037_realRep, ofRealFun, extToReal]; ring
      rw [heq, hlin]
    bounded := ⟨TINT_PRO_00038_lpQuot_norm μ q G, by
        induction G using Quotient.inductionOn with | h g =>
        exact TINT_DEF_00015_NNExtReal.toReal_nonneg _, fun F => by
      induction F using Quotient.inductionOn with | h f =>
      have hGeq : G = Quotient.mk (lpSetoid μ q) (Quotient.out G) := (Quotient.out_eq G).symm
      have hh := TINT_THM_00041_holder_l1 μ p f.2 (Quotient.out G).2
      have hgn : TINT_PRO_00038_lpQuot_norm μ q G =
          (TINT_DEF_00034_lpNorm μ q (Quotient.out G).1).toReal := by
        conv_lhs => rw [hGeq]
        rfl
      have hfn' : (TINT_PRO_00038_lpQuot_normedSpace μ p).norm (Quotient.mk (lpSetoid μ p) f) =
          (TINT_DEF_00034_lpNorm μ p f.1).toReal := rfl
      rw [hgn, hfn', mul_comm]
      exact hh.2⟩ }

private lemma dualPairing_eval_mk {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (p : TINT_DEF_00034_Exponent)
    (f : { h : X → TINT_DEF_00015_ExtReal // TINT_DEF_00034_InLp μ p h })
    (g : { h : X → TINT_DEF_00015_ExtReal //
      TINT_DEF_00034_InLp μ (TINT_DEF_00034_conjExponent p) h }) :
    (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ _) g)).toFun
      (Quotient.mk (lpSetoid μ p) f) =
      TINT_DEF_00028_l1Integral μ (ofRealFun fun x =>
        TINT_PRO_00037_realRep f.1 x * TINT_PRO_00037_realRep g.1 x) := by
  have hrel : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
      (Quotient.out (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g)).1 x = g.1 x) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (lpSetoid μ (TINT_DEF_00034_conjExponent p)) g))
  have hrf := TINT_PRO_00037_finite_ae_and_realRep μ f.2
  have hrg' := TINT_PRO_00037_finite_ae_and_realRep μ (Quotient.out (Quotient.mk (lpSetoid μ _) g)).2
  have hh := TINT_THM_00041_holder_l1 μ p f.2 g.2
  have hae : TINT_DEF_00027_AlmostEverywhere μ (fun x =>
      ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
        TINT_PRO_00037_realRep (Quotient.out (Quotient.mk (lpSetoid μ _) g)).1 y) x =
      ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y * TINT_PRO_00037_realRep g.1 y) x) :=
    ae_mono hrel fun x hx => by
      show TINT_DEF_00015_ExtReal.finite (TINT_PRO_00037_realRep f.1 x * _) =
        .finite (TINT_PRO_00037_realRep f.1 x * _)
      congr 1; congr 1; unfold TINT_PRO_00037_realRep; rw [hx]
  exact (TINT_PRO_00033_ae_invariance μ hh.1 (realMeasurable_mul hrf.2.1 hrg'.2.1) hae).2

/-- `TINT-PRO-00042` (Parte 1b): Buena definición, linealidad de `G ↦ Φ_G` y cota `‖Φ_G‖ ≤ ‖G‖_q`. -/
theorem TINT_PRO_00042_pairing_bounded_linear {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (p : TINT_DEF_00034_Exponent) :
    let q := TINT_DEF_00034_conjExponent p
    let Nq := TINT_PRO_00038_lpQuot_normedSpace μ q
    let D := TINT_DEF_00038_dualSpace (TINT_PRO_00038_lpQuot_normedSpace μ p)
    (∀ G, TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ p G) ≤ Nq.norm G) ∧
    (∀ G₁ G₂, TINT_PRO_00042_dualPairing μ p (Nq.add G₁ G₂) =
      D.add (TINT_PRO_00042_dualPairing μ p G₁) (TINT_PRO_00042_dualPairing μ p G₂)) ∧
    (∀ a G, TINT_PRO_00042_dualPairing μ p (Nq.smul a G) =
      D.smul a (TINT_PRO_00042_dualPairing μ p G)) := by
  intro q Nq D
  refine ⟨fun G => TINT_DEF_00038_opNorm_le _ (Nq.norm_nonneg G) fun F => ?_, ?_, ?_⟩
  · induction G using Quotient.inductionOn with | h g =>
    induction F using Quotient.inductionOn with | h f =>
    rw [dualPairing_eval_mk μ p f g]
    have hh := TINT_THM_00041_holder_l1 μ p f.2 g.2
    have h1 : Nq.norm (Quotient.mk (lpSetoid μ q) g) =
        (TINT_DEF_00034_lpNorm μ q g.1).toReal := rfl
    have h2 : (TINT_PRO_00038_lpQuot_normedSpace μ p).norm (Quotient.mk (lpSetoid μ p) f) =
        (TINT_DEF_00034_lpNorm μ p f.1).toReal := rfl
    rw [h1, h2, mul_comm]; exact hh.2
  · intro G₁ G₂; refine functional_ext fun F => ?_
    induction G₁ using Quotient.inductionOn with | h g₁ =>
    induction G₂ using Quotient.inductionOn with | h g₂ =>
    induction F using Quotient.inductionOn with | h f =>
    change (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ q) _)).toFun _ =
      (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ q) g₁)).toFun _ +
      (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ q) g₂)).toFun _
    rw [dualPairing_eval_mk, dualPairing_eval_mk, dualPairing_eval_mk]
    have h1 := (TINT_THM_00041_holder_l1 μ p f.2 g₁.2).1
    have h2 := (TINT_THM_00041_holder_l1 μ p f.2 g₂.2).1
    have hlin := (TINT_PRO_00033_linearity μ h1 h2 1 1).2
    rw [one_mul, one_mul] at hlin
    have heq : (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x *
          TINT_PRO_00037_realRep (TINT_THM_00042_lpAdd g₁.1 g₂.1) x) =
        TINT_DEF_00028_l1Add
          (fun x => extSmul 1 (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
            TINT_PRO_00037_realRep g₁.1 y) x))
          (fun x => extSmul 1 (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
            TINT_PRO_00037_realRep g₂.1 y) x)) := by
      funext x; dsimp only [ofRealFun, TINT_DEF_00028_l1Add, extSmul, TINT_PRO_00037_realRep,
        extToReal, TINT_THM_00042_lpAdd]
      congr 1; ring
    rw [heq, hlin]
  · intro a G; refine functional_ext fun F => ?_
    induction G using Quotient.inductionOn with | h g =>
    induction F using Quotient.inductionOn with | h f =>
    change (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ q) _)).toFun _ =
      a * (TINT_PRO_00042_dualPairing μ p (Quotient.mk (lpSetoid μ q) g)).toFun _
    rw [dualPairing_eval_mk, dualPairing_eval_mk]
    have h1 := (TINT_THM_00041_holder_l1 μ p f.2 g.2).1
    have hlin := (TINT_PRO_00033_linearity μ h1 h1 a 0).2
    rw [zero_mul, add_zero] at hlin
    have heq : (ofRealFun fun x => TINT_PRO_00037_realRep f.1 x *
          TINT_PRO_00037_realRep (ofRealFun fun y => a * TINT_PRO_00037_realRep g.1 y) x) =
        TINT_DEF_00028_l1Add
          (fun x => extSmul a (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
            TINT_PRO_00037_realRep g.1 y) x))
          (fun x => extSmul 0 (ofRealFun (fun y => TINT_PRO_00037_realRep f.1 y *
            TINT_PRO_00037_realRep g.1 y) x)) := by
      funext x
      have hrhs : TINT_DEF_00028_l1Add
          (fun y => extSmul a (ofRealFun (fun z => TINT_PRO_00037_realRep f.1 z *
            TINT_PRO_00037_realRep g.1 z) y))
          (fun y => extSmul 0 (ofRealFun (fun z => TINT_PRO_00037_realRep f.1 z *
            TINT_PRO_00037_realRep g.1 z) y)) x =
          TINT_DEF_00015_ExtReal.finite (a * (TINT_PRO_00037_realRep f.1 x *
            TINT_PRO_00037_realRep g.1 x)) := by
        dsimp only [TINT_DEF_00028_l1Add, extSmul, ofRealFun, TINT_CNV_00002_mulMeasure,
          TINT_DEF_00015_mulPartial]; simp
      change TINT_DEF_00015_ExtReal.finite _ = _; rw [hrhs]
      congr 1; dsimp only [TINT_PRO_00037_realRep, ofRealFun, extToReal]; ring
    rw [heq, hlin]

/-- `TINT-PRO-00042` (Parte 2): Isometría `‖Φ_G‖_{(L^p)*} = ‖G‖_q` para todo `1 < p ≤ ∞`,
sin hipótesis adicionales sobre `μ`. -/
theorem TINT_PRO_00042_pairing_isometry_gt_one {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (p : TINT_DEF_00034_Exponent)
    (hgt : match p with | .fin r _ => 1 < r | .infty => True)
    (G : TINT_DEF_00035_LpQuotient μ (TINT_DEF_00034_conjExponent p)) :
    TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ p G) =
      TINT_PRO_00038_lpQuot_norm μ (TINT_DEF_00034_conjExponent p) G := by
  let q := TINT_DEF_00034_conjExponent p
  have hle := (TINT_PRO_00042_pairing_bounded_linear μ p).1 G
  apply le_antisymm hle
  induction G using Quotient.inductionOn with | h g =>
  set gr := TINT_PRO_00037_realRep g.1
  have hrg := TINT_PRO_00037_finite_ae_and_realRep μ g.2
  have hgn_eq : TINT_PRO_00038_lpQuot_norm μ q (Quotient.mk (lpSetoid μ q) g) =
      (TINT_DEF_00034_lpNorm μ q (ofRealFun gr)).toReal := by
    dsimp only [TINT_PRO_00038_lpQuot_norm]; rw [Quotient.lift_mk, ← hrg.2.2.2]
  change TINT_PRO_00038_lpQuot_norm μ q (Quotient.mk (lpSetoid μ q) g) ≤ _
  rw [hgn_eq]
  by_cases hgn0 : (TINT_DEF_00034_lpNorm μ q (ofRealFun gr)).toReal = 0
  · rw [hgn0]; exact TINT_DEF_00038_opNorm_nonneg _
  · have hgn_pos : 0 < (TINT_DEF_00034_lpNorm μ q (ofRealFun gr)).toReal :=
      lt_of_le_of_ne (TINT_DEF_00015_NNExtReal.toReal_nonneg _) (Ne.symm hgn0)
    have hgr_lp : TINT_DEF_00034_InLp μ q (ofRealFun gr) := ⟨hrg.2.1, by rw [hrg.2.2.2]; exact g.2.2⟩
    cases p with
    | infty =>
      -- `p = ∞`, `q = 1`, testigo `f = sgn(g)`
      let sgn : X → ℝ := fun x => if 0 < gr x then 1 else if gr x < 0 then -1 else 0
      have hsgn_m : TINT_DEF_00023_RealMeasurable M sgn := realMeasurable_sign hrg.2.1
      have hsgn_le1 : TINT_DEF_00034_essSup μ (ofRealFun sgn) ≤ .finite 1 zero_le_one :=
        TINT_PRO_00037_essSup_le_of_ae_bound μ hsgn_m zero_le_one (ae_of_all μ fun x => by
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
          dsimp only [sgn]; split_ifs <;> show _ ≤ (1 : ℝ) <;> norm_num)
      have hsgn_lp : TINT_DEF_00034_InLp μ .infty (ofRealFun sgn) :=
        ⟨hsgn_m, lt_of_le_of_lt hsgn_le1 trivial⟩
      have hval : (TINT_PRO_00042_dualPairing μ .infty (Quotient.mk (lpSetoid μ q) g)).toFun
          (Quotient.mk (lpSetoid μ .infty) ⟨ofRealFun sgn, hsgn_lp⟩) =
          (TINT_DEF_00034_lpNorm μ q (ofRealFun gr)).toReal := by
        rw [dualPairing_eval_mk]
        have hprod : (fun x => TINT_PRO_00037_realRep (ofRealFun sgn) x * gr x) =
            fun x => |gr x| := by
          funext x; change sgn x * gr x = |gr x|
          dsimp only [sgn]; split_ifs with h1 h2
          · rw [one_mul, abs_of_pos h1]
          · rw [neg_one_mul, abs_of_neg h2]
          · have h0 : gr x = 0 := by linarith
            rw [h0, zero_mul, abs_zero]
        rw [hprod]
        change l1IntegralR μ (fun x => |gr x|) = _
        rw [l1IntegralR_of_nonneg μ (fun _ => abs_nonneg _)]
        change (TINT_DEF_00026_nnIntegral μ (fun x => ofReal |gr x|)).toReal =
          (TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) (ofRealFun gr)).toReal
        congr 1
        dsimp only [TINT_DEF_00034_lpNorm]
        have h1 : ∀ (a : TINT_DEF_00015_NNExtReal) (hp : 0 < (1 / 1 : ℝ)),
            TINT_DEF_00034_nnPow a (1 / 1) hp = a := fun a hp => by
          cases a with
          | posInf => rfl
          | finite r hr =>
            change TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow r (1 / 1)) _ = .finite r hr
            congr 1; rw [show (1 / 1 : ℝ) = 1 by norm_num]; exact rpow_one_right_hd hr
        rw [h1]
        congr 1; funext x; rw [ofRealFun, extAbs_fin, nnPow_one_right]
      have hb := TINT_DEF_00038_opNorm_bound
        (TINT_PRO_00042_dualPairing μ .infty (Quotient.mk (lpSetoid μ q) g))
        (Quotient.mk (lpSetoid μ .infty) ⟨ofRealFun sgn, hsgn_lp⟩)
      rw [hval, abs_of_pos hgn_pos] at hb
      have hfn_le1 : (TINT_PRO_00038_lpQuot_normedSpace μ .infty).norm
          (Quotient.mk (lpSetoid μ .infty) ⟨ofRealFun sgn, hsgn_lp⟩) ≤ 1 := by
        dsimp only [TINT_PRO_00038_lpQuot_normedSpace, TINT_PRO_00038_lpQuot_norm]
        rw [Quotient.lift_mk]; exact toReal_le_toReal (by trivial) hsgn_le1
      nlinarith [TINT_DEF_00038_opNorm_nonneg (TINT_PRO_00042_dualPairing μ .infty (Quotient.mk (lpSetoid μ q) g))]
    | fin r hr =>
      -- `1 < r < ∞`, `1 < q' < ∞`, testigo `f = sgn(g) · |g|^{q' - 1}`
      change 1 < r at hgt
      have hr0 : 0 < r := by linarith
      let q' : ℝ := r / (r - 1)
      have hq'_gt1 : 1 < q' := by dsimp only [q']; rw [one_lt_div (by linarith)]; linarith
      have hq'0 : 0 < q' := by linarith
      have hqm1_pos : 0 < q' - 1 := by linarith
      have hpqm1 : r * (q' - 1) = q' := by dsimp only [q']; field_simp [show r - 1 ≠ 0 by linarith]; ring
      have hq_eq : q = .fin q' (le_of_lt hq'_gt1) := by
        dsimp only [q, TINT_DEF_00034_conjExponent]; rw [dif_pos hgt]
      let f : X → ℝ := fun x =>
        (if 0 < gr x then (1 : ℝ) else if gr x < 0 then -1 else 0) *
          TINT_LEM_00011_rpow |gr x| (q' - 1)
      have hf_m : TINT_DEF_00023_RealMeasurable M f :=
        realMeasurable_mul (realMeasurable_sign hrg.2.1) (realMeasurable_rpow_abs hrg.2.1 hqm1_pos)
      have hfp_eq : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) r hr0) =
          fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) q' hq'0 := by
        funext x
        rw [ofRealFun, ofRealFun, extAbs_fin, extAbs_fin,
          ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _)]
        apply ext_finite
        show TINT_LEM_00011_rpow |f x| r = TINT_LEM_00011_rpow |gr x| q'
        have habs_f : |f x| = TINT_LEM_00011_rpow |gr x| (q' - 1) := by
          dsimp only [f]; rw [abs_mul, abs_of_nonneg (rpow_nonneg_hd _ _)]
          split_ifs with h1 h2
          · simp
          · simp
          · have h0 : gr x = 0 := by linarith
            rw [h0, abs_zero, show TINT_LEM_00011_rpow 0 (q' - 1) = 0 by
              unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)], mul_zero]
        rw [habs_f, rpow_mul_hd (abs_nonneg _) hqm1_pos hr0, mul_comm, hpqm1]
      set I := TINT_DEF_00026_nnIntegral μ (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) q' hq'0)
      have hI_fin : I < posInf := by
        have hlt := hgr_lp.2; rw [hq_eq] at hlt
        dsimp only [TINT_DEF_00034_lpNorm] at hlt
        rwa [nnPow_lt_posInf_iff _ (div_pos one_pos hq'0)] at hlt
      obtain ⟨Ig, hIg0, hIgeq⟩ := (lt_posInf_iff_exists_finite _).mp hI_fin
      have hf_lp : TINT_DEF_00034_InLp μ (.fin r hr) (ofRealFun f) :=
        ⟨hf_m, by
          dsimp only [TINT_DEF_00034_lpNorm]; rw [hfp_eq]
          exact (nnPow_lt_posInf_iff _ (div_pos one_pos hr0)).mpr hI_fin⟩
      have hIg_eq : (TINT_DEF_00034_lpNorm μ q (ofRealFun gr)).toReal =
          TINT_LEM_00011_rpow Ig (1 / q') := by
        rw [hq_eq]
        change (TINT_DEF_00034_nnPow I (1 / q') (div_pos one_pos hq'0)).toReal = _
        rw [hIgeq]; rfl
      have hfp_norm : (TINT_DEF_00034_lpNorm μ (.fin r hr) (ofRealFun f)).toReal =
          TINT_LEM_00011_rpow Ig (1 / r) := by
        change (TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ
          (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) r hr0)) (1 / r)
          (div_pos one_pos hr0)).toReal = _
        rw [hfp_eq]; change (TINT_DEF_00034_nnPow I (1 / r) (div_pos one_pos hr0)).toReal = _
        rw [hIgeq]; rfl
      have hIg_pos : 0 < Ig := by
        by_contra hle; push Not at hle
        have h0 : Ig = 0 := le_antisymm hle hIg0
        rw [hIg_eq, h0, show TINT_LEM_00011_rpow 0 (1 / q') = 0 by
          unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]] at hgn_pos
        linarith
      have hval : (TINT_PRO_00042_dualPairing μ (.fin r hr) (Quotient.mk (lpSetoid μ q) g)).toFun
          (Quotient.mk (lpSetoid μ (.fin r hr)) ⟨ofRealFun f, hf_lp⟩) = Ig := by
        rw [dualPairing_eval_mk]
        have hprod : (fun x => TINT_PRO_00037_realRep (ofRealFun f) x * gr x) =
            fun x => TINT_LEM_00011_rpow |gr x| q' := by
          funext x; change f x * gr x = _; dsimp only [f]
          have hsgn_g : (if 0 < gr x then (1 : ℝ) else if gr x < 0 then -1 else 0) * gr x = |gr x| := by
            split_ifs with h1 h2
            · rw [one_mul, abs_of_pos h1]
            · rw [neg_one_mul, abs_of_neg h2]
            · have h0 : gr x = 0 := by linarith
              rw [h0, zero_mul, abs_zero]
          calc (if 0 < gr x then (1 : ℝ) else if gr x < 0 then -1 else 0) *
                  TINT_LEM_00011_rpow |gr x| (q' - 1) * gr x
              = TINT_LEM_00011_rpow |gr x| (q' - 1) *
                  ((if 0 < gr x then (1 : ℝ) else if gr x < 0 then -1 else 0) * gr x) := by ring
            _ = TINT_LEM_00011_rpow |gr x| (q' - 1) * |gr x| := by rw [hsgn_g]
            _ = TINT_LEM_00011_rpow |gr x| q' := by
              by_cases h0 : gr x = 0
              · rw [h0, abs_zero, mul_zero]
                unfold TINT_LEM_00011_rpow; rw [if_neg (lt_irrefl 0)]
              · have hap : 0 < |gr x| := abs_pos.mpr h0
                conv_lhs => arg 2; rw [← rpow_one_right_hd (le_of_lt hap)]
                rw [← rpow_add_hd hap (q' - 1) 1, show q' - 1 + 1 = q' by ring]
        rw [hprod]
        change l1IntegralR μ (fun x => TINT_LEM_00011_rpow |gr x| q') = Ig
        rw [l1IntegralR_of_nonneg μ (fun _ => rpow_nonneg_hd _ _)]
        have heq_nn : (fun x => ofReal (TINT_LEM_00011_rpow |gr x| q')) =
            fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) q' hq'0 := by
          funext x; rw [ofReal_of_nonneg (rpow_nonneg_hd _ _), ofRealFun, extAbs_fin,
            ofReal_of_nonneg (abs_nonneg _)]; rfl
        rw [heq_nn]
        change I.toReal = Ig
        rw [hIgeq]; rfl
      have hconj : 1 / q' + 1 / r = 1 := by
        dsimp only [q']; field_simp [ne_of_gt hr0, show r - 1 ≠ 0 by linarith]; ring
      have hIg_prod : TINT_LEM_00011_rpow Ig (1 / q') * TINT_LEM_00011_rpow Ig (1 / r) = Ig := by
        rw [← rpow_add_hd hIg_pos, hconj, rpow_one_right_hd (le_of_lt hIg_pos)]
      have hb := TINT_DEF_00038_opNorm_bound
        (TINT_PRO_00042_dualPairing μ (.fin r hr) (Quotient.mk (lpSetoid μ q) g))
        (Quotient.mk (lpSetoid μ (.fin r hr)) ⟨ofRealFun f, hf_lp⟩)
      rw [hval, abs_of_pos hIg_pos] at hb
      have hfn_eq : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin r hr)).norm
          (Quotient.mk (lpSetoid μ (.fin r hr)) ⟨ofRealFun f, hf_lp⟩) =
          TINT_LEM_00011_rpow Ig (1 / r) := by
        dsimp only [TINT_PRO_00038_lpQuot_normedSpace, TINT_PRO_00038_lpQuot_norm]
        rw [Quotient.lift_mk]; exact hfp_norm
      rw [hfn_eq] at hb
      rw [hIg_eq]
      have hpos_r : 0 < TINT_LEM_00011_rpow Ig (1 / r) := rpow_pos_hd hIg_pos _
      nlinarith

/-- `TINT-PRO-00042` (Parte 3): Isometría `‖Φ_G‖_{(L¹)*} = ‖G‖_∞` bajo `σ`-finitud de `μ`. -/
theorem TINT_PRO_00042_pairing_isometry_p_one_sigmaFinite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) (hsf : TINT_DEF_00020_IsSigmaFinite μ)
    (G : TINT_DEF_00035_LpQuotient μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl))) :
    TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl) G) =
      TINT_PRO_00038_lpQuot_norm μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl)) G := by
  have hle := (TINT_PRO_00042_pairing_bounded_linear μ (.fin 1 le_rfl)).1 G
  apply le_antisymm hle
  have hq1 : TINT_DEF_00034_conjExponent (.fin 1 le_rfl) = .infty := by
    dsimp only [TINT_DEF_00034_conjExponent]; rw [dif_neg (lt_irrefl 1)]
  induction G using Quotient.inductionOn with | h g =>
  set gr := TINT_PRO_00037_realRep g.1
  have hrg := TINT_PRO_00037_finite_ae_and_realRep μ g.2
  have hgn_eq : TINT_PRO_00038_lpQuot_norm μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl))
      (Quotient.mk (lpSetoid μ _) g) =
      (TINT_DEF_00034_essSup μ (ofRealFun gr)).toReal := by
    dsimp only [TINT_PRO_00038_lpQuot_norm]; rw [Quotient.lift_mk]
    congr 1; rw [← hrg.2.2.2]
    have hmatch : ∀ (q : TINT_DEF_00034_Exponent) (_ : q = .infty),
        TINT_DEF_00034_lpNorm μ q (ofRealFun gr) = TINT_DEF_00034_essSup μ (ofRealFun gr) := by
      rintro _ rfl; rfl
    exact hmatch _ hq1
  change TINT_PRO_00038_lpQuot_norm μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl))
      (Quotient.mk (lpSetoid μ _) g) ≤ _
  rw [hgn_eq]
  set normG := (TINT_DEF_00034_essSup μ (ofRealFun gr)).toReal
  by_contra hlt; push Not at hlt
  let α := (TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl)
    (Quotient.mk (lpSetoid μ _) g)) + normG) / 2
  have hα_pos : 0 < α := by
    dsimp only [α]; linarith [TINT_DEF_00038_opNorm_nonneg
      (TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl) (Quotient.mk (lpSetoid μ _) g))]
  have hα_lt : α < normG := by dsimp only [α]; linarith
  have hα_gt : TINT_DEF_00038_opNorm (TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl)
      (Quotient.mk (lpSetoid μ _) g)) < α := by dsimp only [α]; linarith
  -- `E_α := {|gr| > α}` tiene medida positiva
  let Eα : Set X := { x | α < |gr x| }
  have hEα_m : Eα ∈ M.sets := by
    have heq : Eα = { x | TINT_DEF_00015_NNExtReal.finite α (le_of_lt hα_pos) <
        extAbs (ofRealFun gr x) } := by
      ext x; simp only [Eα, Set.mem_setOf_eq]
      dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
      rfl
    rw [heq]; exact nnMeasurable_extAbs hrg.2.1 α
  have hEα_pos : 0 < μ Eα := by
    by_contra hle0; push Not at hle0
    have h0 : μ Eα = 0 := le_antisymm hle0 (zero_le _)
    have hae : TINT_DEF_00027_AlmostEverywhere μ
        (fun x => extAbs (ofRealFun gr x) ≤ .finite α (le_of_lt hα_pos)) :=
      ⟨Eα, hEα_m, h0, fun x hx => by
        dsimp only [ofRealFun]; rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
        exact le_of_not_gt hx⟩
    have hsup_le := TINT_PRO_00037_essSup_le_of_ae_bound μ hrg.2.1 (le_of_lt hα_pos) hae
    have : normG ≤ α := toReal_le_toReal (by trivial) hsup_le
    linarith
  -- Agotamiento creciente `X_m = ⋃_{j ≤ m} W_j` por `σ`-finitud
  obtain ⟨W, hWm, hWuniv, hWfin⟩ := hsf
  let Xm : ℕ → Set X := fun m => ⋃ j ∈ Finset.range (m + 1), W j
  have hXm_m : ∀ m, Xm m ∈ M.sets := fun m => M.biUnion_finset_mem _ W fun j _ => hWm j
  have hXm_fin : ∀ m, μ (Xm m) < posInf := fun m => by
    have hle_sum : ∀ s : Finset ℕ, μ (⋃ j ∈ s, W j) < posInf := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simp [μ.empty]; trivial
      | @insert j s hj ih =>
        have hU : (⋃ i ∈ insert j s, W i) = W j ∪ ⋃ i ∈ s, W i := by ext x; simp
        rw [hU]
        have hu := measure_union_le μ (hWm j) (M.biUnion_finset_mem s W fun i _ => hWm i)
        obtain ⟨r1, hr1, hr1eq⟩ := (lt_posInf_iff_exists_finite _).mp (hWfin j)
        obtain ⟨r2, hr2, hr2eq⟩ := (lt_posInf_iff_exists_finite _).mp ih
        rw [hr1eq, hr2eq, finite_add_finite] at hu
        exact lt_of_le_of_lt hu trivial
    exact hle_sum _
  have hEm_m : ∀ m, Eα ∩ Xm m ∈ M.sets := fun m => M.inter_mem hEα_m (hXm_m m)
  have hEm_mono : Monotone (fun m => Eα ∩ Xm m) := fun m n hmn x ⟨hx1, hx2⟩ => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx2
    obtain ⟨hjr, hxj⟩ := Set.mem_iUnion.mp hj
    exact ⟨hx1, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp hjr) (Nat.succ_le_succ hmn)), hxj⟩⟩⟩
  have hEm_union : (⋃ m, Eα ∩ Xm m) = Eα := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      have huniv : x ∈ ⋃ j, W j := by rw [hWuniv]; trivial
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp huniv
      exact ⟨j, hx, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), hxj⟩⟩⟩
  have hcont := TINT_PRO_00026_continuity_from_below μ (fun m => Eα ∩ Xm m) hEm_m hEm_mono
  rw [hEm_union] at hcont
  have hex_m : ∃ m : ℕ, 0 < μ (Eα ∩ Xm m) := by
    by_contra hall; push Not at hall
    have h0 : μ Eα = 0 := by
      rw [hcont]; exact le_antisymm (nnSup_le fun _ h => by obtain ⟨m, rfl⟩ := h; exact hall m) (zero_le _)
    exact not_lt.mpr (le_of_eq h0) hEα_pos
  obtain ⟨m, hm_pos⟩ := hex_m
  let A := Eα ∩ Xm m
  have hAm : A ∈ M.sets := hEm_m m
  have hAfin : μ A < posInf :=
    lt_of_le_of_lt (TINT_PRO_00026_mono_and_sdiff μ hAm (hXm_m m) Set.inter_subset_right).2.1 (hXm_fin m)
  obtain ⟨μA, hμA0, hμAeq⟩ := (lt_posInf_iff_exists_finite _).mp hAfin
  have hμA_pos : 0 < μA := by rw [hμAeq] at hm_pos; exact hm_pos
  -- Testigo `f := sgn(gr) · 1_A ∈ ℒ¹(μ)` con `‖f‖₁ = μ(A) > 0`
  let f : X → ℝ := fun x =>
    (if 0 < gr x then (1 : ℝ) else if gr x < 0 then -1 else 0) * TINT_DEF_00024_indicator A x
  have hf_m : TINT_DEF_00023_RealMeasurable M f :=
    realMeasurable_mul (realMeasurable_sign hrg.2.1) (realMeasurable_indicator hAm)
  have hfabs : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) 1 one_pos) =
      TINT_DEF_00024_nnIndicator A := by
    funext x; rw [ofRealFun, extAbs_fin, nnPow_one_right]
    dsimp only [f, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator]
    by_cases hx : x ∈ A
    · have hgt : α < |gr x| := hx.1
      rw [if_pos hx, if_pos hx, mul_one]
      split_ifs with h1 h2
      · rw [abs_one, ofReal_one_hd]
      · rw [abs_neg, abs_one, ofReal_one_hd]
      · have h0 : gr x = 0 := by linarith
        rw [h0, abs_zero] at hgt; linarith
    · rw [if_neg hx, if_neg hx, mul_zero, abs_zero, ofReal_zero_hd]
  have hf_norm_eq : TINT_DEF_00034_lpNorm μ (.fin 1 le_rfl) (ofRealFun f) = μ A := by
    have he1 : ∀ (a : TINT_DEF_00015_NNExtReal) (hp : 0 < (1 / 1 : ℝ)),
        TINT_DEF_00034_nnPow a (1 / 1) hp = a := fun a hp => by
      cases a with
      | posInf => rfl
      | finite r hr =>
        change TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow r (1 / 1)) _ = .finite r hr
        congr 1; rw [show (1 / 1 : ℝ) = 1 by norm_num]; exact rpow_one_right_hd hr
    show TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral μ
      (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun f x)) 1 one_pos)) (1 / 1) (by norm_num) = μ A
    rw [he1, hfabs, nnIntegral_indicator_hd μ hAm]
  have hf_lp : TINT_DEF_00034_InLp μ (.fin 1 le_rfl) (ofRealFun f) :=
    ⟨hf_m, by rw [hf_norm_eq]; exact hAfin⟩
  have hval_ge : α * μA ≤ (TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl)
      (Quotient.mk (lpSetoid μ _) g)).toFun
      (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun f, hf_lp⟩) := by
    rw [dualPairing_eval_mk]
    have hprod_nn : ∀ x, 0 ≤ TINT_PRO_00037_realRep (ofRealFun f) x * gr x := fun x => by
      change 0 ≤ f x * gr x; dsimp only [f]
      by_cases hx : x ∈ A
      · rw [TINT_DEF_00024_indicator, if_pos hx, mul_one]
        split_ifs with h1 h2
        · linarith
        · linarith
        · simp
      · rw [TINT_DEF_00024_indicator, if_neg hx, mul_zero, zero_mul]
    change α * μA ≤ l1IntegralR μ (fun x => TINT_PRO_00037_realRep (ofRealFun f) x * gr x)
    rw [l1IntegralR_of_nonneg μ hprod_nn]
    have hpt : ∀ x, ofReal α * TINT_DEF_00024_nnIndicator A x ≤
        ofReal (TINT_PRO_00037_realRep (ofRealFun f) x * gr x) := fun x => by
      by_cases hx : x ∈ A
      · rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
        apply ofReal_mono_hd
        change α ≤ f x * gr x; dsimp only [f]
        rw [TINT_DEF_00024_indicator, if_pos hx, mul_one]
        have hgt : α < |gr x| := hx.1
        split_ifs with h1 h2
        · rw [one_mul]; rw [abs_of_pos h1] at hgt; linarith
        · rw [neg_one_mul]; rw [abs_of_neg h2] at hgt; linarith
        · have h0 : gr x = 0 := by linarith
          rw [h0, abs_zero] at hgt; linarith
      · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        exact zero_le _
    have hmono := (TINT_PRO_00032_ae_invariance μ).1 (ae_of_all μ hpt)
    have hnn_ind_m : TINT_DEF_00023_NNMeasurable M (TINT_DEF_00024_nnIndicator A) := by
      have heq_i : TINT_DEF_00024_nnIndicator A = fun x => extAbs (ofRealFun (TINT_DEF_00024_indicator A) x) :=
        funext fun x => by
          dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_indicator, ofRealFun]
          rw [extAbs_fin]; split_ifs <;> [rw [abs_one, ← ofReal_one_hd]; rw [abs_zero, ← ofReal_zero_hd]]
      rw [heq_i]; exact nnMeasurable_extAbs (realMeasurable_indicator hAm)
    have hscale : (TINT_DEF_00026_nnIntegral μ fun x => ofReal α * TINT_DEF_00024_nnIndicator A x) =
        ofReal α * TINT_DEF_00026_nnIntegral μ (TINT_DEF_00024_nnIndicator A) := by
      have h := (TINT_COR_00007_add_and_linear μ hnn_ind_m hnn_ind_m).2 α 0 (le_of_lt hα_pos) le_rfl
      have hz0 : TINT_DEF_00015_NNExtReal.finite 0 le_rfl = 0 := rfl
      have h0 : ofReal 0 = (0 : TINT_DEF_00015_NNExtReal) := ofReal_zero_hd
      rw [h0] at h
      simpa only [zero_mul, add_zero] using h
    rw [hscale, nnIntegral_indicator_hd μ hAm, hμAeq, ofReal_of_nonneg (le_of_lt hα_pos), finite_mul_finite] at hmono
    have hint_fin : TINT_DEF_00026_nnIntegral μ
        (fun x => ofReal (TINT_PRO_00037_realRep (ofRealFun f) x * gr x)) < posInf := by
      have hh := TINT_THM_00041_holder_l1 μ (.fin 1 le_rfl) hf_lp
        ⟨hrg.2.1, by
          change TINT_DEF_00034_lpNorm μ (TINT_DEF_00034_conjExponent (.fin 1 le_rfl))
            (ofRealFun (TINT_PRO_00037_realRep g.1)) < posInf
          rw [hrg.2.2.2]; exact g.2.2⟩
      have heq_abs : (fun x => ofReal (TINT_PRO_00037_realRep (ofRealFun f) x * gr x)) =
          fun x => extAbs (ofRealFun (fun y => TINT_PRO_00037_realRep (ofRealFun f) y * gr y) x) := by
        funext x; rw [ofRealFun, extAbs_fin, abs_of_nonneg (hprod_nn x)]
      rw [heq_abs]
      exact ((TINT_DEF_00028_l1Integrable_iff_abs μ _).mp hh.1).2
    exact toReal_le_toReal hint_fin hmono
  have hb := TINT_DEF_00038_opNorm_bound
    (TINT_PRO_00042_dualPairing μ (.fin 1 le_rfl) (Quotient.mk (lpSetoid μ _) g))
    (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun f, hf_lp⟩)
  have hfn_eq : (TINT_PRO_00038_lpQuot_normedSpace μ (.fin 1 le_rfl)).norm
      (Quotient.mk (lpSetoid μ (.fin 1 le_rfl)) ⟨ofRealFun f, hf_lp⟩) = μA := by
    dsimp only [TINT_PRO_00038_lpQuot_normedSpace, TINT_PRO_00038_lpQuot_norm]
    rw [Quotient.lift_mk, hf_norm_eq, hμAeq]; rfl
  rw [hfn_eq] at hb
  have hge := le_trans hval_ge (le_trans (le_abs_self _) hb)
  nlinarith

/-! ### `TINT-CEX-00023` (§8.6.5): Obstrucción a `L¹ ≅ (L^∞)*` sobre `C([0, 1]) ↪ L^∞([0, 1])` -/

private lemma Icc01_mem_lebesgue1D_hd :
    Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
  borelR_subset_lebesgue1D (by
    have hco : (Set.Icc (0 : ℝ) 1)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
    simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)

private lemma lebesgueIcc01_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < lebesgueIcc01 (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : lebesgueIcc01 (Set.Ioo a b) = TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) := by
    show TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b ∩ Set.Icc 0 1) = _
    rw [Set.inter_eq_left.mpr hsub]
  rw [h1]
  have hbox := TINT_THM_00025_box_vol.2.1 (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (fun _ => hab)
  have h2 : TINT_DEF_00022_embed1D '' Set.Ioo a b =
      TINT_DEF_00018_openBox (fun _ : Fin 1 => a) (fun _ => b) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioo, TINT_DEF_00018_openBox]
    constructor
    · rintro ⟨y, hy, rfl⟩ _; exact hy
    · intro hv; exact ⟨v 0, hv 0, by funext i; fin_cases i; rfl⟩
  rw [show TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo a b) =
      TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Ioo a b) from rfl, h2, hbox,
    Fin.prod_univ_one, ofReal_of_nonneg (by linarith)]
  show (0 : ℝ) < b - a; linarith

private lemma cont_sup_norm_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    0 ≤ sSup ((fun x => |f x|) '' Set.Icc (0 : ℝ) 1) := by
  have hne : ((fun x => |f x|) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨|f 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd := (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  exact le_trans (abs_nonneg (f 0)) (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

private lemma cont_in_LInf_Icc01 {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    TINT_DEF_00034_InLp lebesgueIcc01 .infty (ofRealFun fun x => f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x) := by
  let g := fun x => f x * TINT_DEF_00024_indicator (Set.Icc 0 1) x
  have hgm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g := fun c => by
    have h1 : { x ∈ Set.Icc (0 : ℝ) 1 | c < f x } ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      have ho : IsOpen { x : Set.Icc (0 : ℝ) 1 | c < f x.1 } :=
        isOpen_lt continuous_const (continuousOn_iff_continuous_restrict.mp hf)
      obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp ho
      have heq : { x ∈ Set.Icc (0 : ℝ) 1 | c < f x } = U ∩ Set.Icc 0 1 := by
        ext x; constructor
        · intro ⟨hxI, hxc⟩
          have : (⟨x, hxI⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' U := by
            rw [hUeq]; exact hxc
          exact ⟨this, hxI⟩
        · rintro ⟨hxU, hxI⟩
          have : (⟨x, hxI⟩ : Set.Icc (0 : ℝ) 1) ∈ { y : Set.Icc (0 : ℝ) 1 | c < f y.1 } := by
            rw [← hUeq]; exact hxU
          exact ⟨hxI, this⟩
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.inter_mem
        (borelR_subset_lebesgue1D fun _ hM => hM (Set.mem_setOf_eq.mpr hUopen)) Icc01_mem_lebesgue1D_hd
    by_cases hc : c < 0
    · have heq : { x | TINT_DEF_00015_ExtReal.finite c < .finite (g x) } =
          { x ∈ Set.Icc (0 : ℝ) 1 | c < f x } ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · have hgx : g x = f x := by dsimp only [g, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
          change c < g x ↔ (x ∈ Set.Icc 0 1 ∧ c < f x) ∨ x ∉ Set.Icc 0 1
          rw [hgx]; exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim And.right (fun hn => absurd hx hn)⟩
        · have hgx : g x = 0 := by dsimp only [g, TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
          change c < g x ↔ (x ∈ Set.Icc 0 1 ∧ c < f x) ∨ x ∉ Set.Icc 0 1
          rw [hgx]; exact ⟨fun _ => Or.inr hx, fun _ => hc⟩
      rw [heq]
      exact TINT_DEF_00022_lebesgueSigma1D.union_mem h1 (TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D_hd)
    · have heq : { x | TINT_DEF_00015_ExtReal.finite c < .finite (g x) } =
          { x ∈ Set.Icc (0 : ℝ) 1 | c < f x } := by
        ext x; simp only [Set.mem_setOf_eq]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · have hgx : g x = f x := by dsimp only [g, TINT_DEF_00024_indicator]; rw [if_pos hx, mul_one]
          change c < g x ↔ x ∈ Set.Icc 0 1 ∧ c < f x
          rw [hgx]; exact ⟨fun h => ⟨hx, h⟩, And.right⟩
        · have hgx : g x = 0 := by dsimp only [g, TINT_DEF_00024_indicator]; rw [if_neg hx, mul_zero]
          change c < g x ↔ x ∈ Set.Icc 0 1 ∧ c < f x
          rw [hgx]; exact ⟨fun h => absurd h hc, fun h => absurd h.1 hx⟩
      rw [heq]; exact h1
  let M := sSup ((fun x => |f x|) '' Set.Icc (0 : ℝ) 1)
  have hM0 : 0 ≤ M := cont_sup_norm_nonneg hf
  have hbdd := (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  refine ⟨hgm, lt_of_le_of_lt (TINT_PRO_00037_essSup_le_of_ae_bound lebesgueIcc01 hgm hM0
    (ae_of_all lebesgueIcc01 fun x => by
      rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
      show |g x| ≤ M
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [g, TINT_DEF_00024_indicator, if_pos hx, mul_one]
        exact le_csSup hbdd ⟨x, hx, rfl⟩
      · simp only [g, TINT_DEF_00024_indicator, if_neg hx, mul_zero, abs_zero]; exact hM0)) trivial⟩

/-- `TINT-CEX-00023` (Parte 1a): Inmersión canónica `ι : C([0, 1]) → L^∞([0, 1], λ₁)`. -/
noncomputable def TINT_CEX_00023_contEmbedIcc01
    (f : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 }) :
    TINT_DEF_00035_LpQuotient lebesgueIcc01 .infty :=
  Quotient.mk (lpSetoid lebesgueIcc01 .infty)
    ⟨ofRealFun (fun x => f.1 x * TINT_DEF_00024_indicator (Set.Icc 0 1) x),
      cont_in_LInf_Icc01 f.2.1⟩

/-- `TINT-CEX-00023` (Parte 1b): `ι` es una inmersión lineal isométrica (`‖ι(f)‖_∞ = ‖f‖_sup`),
inyectiva, y su imagen `M := ι(C([0, 1]))` es un subespacio vectorial cerrado de `L^∞([0, 1], λ₁)`. -/
theorem TINT_CEX_00023_cont_isometric_closed_subspace :
    let N := TINT_PRO_00038_lpQuot_normedSpace lebesgueIcc01 .infty
    let ι := TINT_CEX_00023_contEmbedIcc01
    let M : Set (TINT_DEF_00035_LpQuotient lebesgueIcc01 .infty) := Set.range ι
    (∀ f : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 },
      N.norm (ι f) = sSup ((fun x => |f.1 x|) '' Set.Icc (0 : ℝ) 1)) ∧
    Function.Injective ι ∧
    TINT_DEF_00035_IsClosedSet N M := by
  intro N ι M
  have hisom : ∀ f : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 },
      N.norm (ι f) = sSup ((fun x => |f.1 x|) '' Set.Icc (0 : ℝ) 1) := fun f => by
    let g := fun x => f.1 x * TINT_DEF_00024_indicator (Set.Icc 0 1) x
    let S := sSup ((fun x => |f.1 x|) '' Set.Icc (0 : ℝ) 1)
    have hS0 : 0 ≤ S := cont_sup_norm_nonneg f.2.1
    have hbdd := (isCompact_Icc.image_of_continuousOn f.2.1.abs).bddAbove
    have hne : ((fun x => |f.1 x|) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨|f.1 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hgm := (cont_in_LInf_Icc01 f.2.1).1
    have hle : TINT_DEF_00034_essSup lebesgueIcc01 (ofRealFun g) ≤ .finite S hS0 :=
      TINT_PRO_00037_essSup_le_of_ae_bound lebesgueIcc01 hgm hS0
        (ae_of_all lebesgueIcc01 fun x => by
          change extAbs (.finite (g x)) ≤ .finite S hS0
          rw [extAbs_fin, ofReal_of_nonneg (abs_nonneg _)]
          show |g x| ≤ S
          by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
          · simp only [g, TINT_DEF_00024_indicator, if_pos hx, mul_one]
            exact le_csSup hbdd ⟨x, hx, rfl⟩
          · simp only [g, TINT_DEF_00024_indicator, if_neg hx, mul_zero, abs_zero]; exact hS0)
    have hge : .finite S hS0 ≤ TINT_DEF_00034_essSup lebesgueIcc01 (ofRealFun g) := by
      by_contra hlt; push Not at hlt
      obtain ⟨r, hr0, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (lt_trans hlt trivial)
      rw [hreq] at hlt
      have hr_lt : r < S := hlt
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup hne hr_lt
      obtain ⟨δ, hδ, hδspec⟩ := Metric.continuousWithinAt_iff.mp (f.2.1.abs x₀ hx₀)
        (|f.1 x₀| - r) (sub_pos.mpr hx₀_gt)
      have hae := TINT_PRO_00037_essSup_ae_bound lebesgueIcc01 hgm
        (by rw [hreq]; trivial)
      obtain ⟨N0, hN0m, hN0z, hN0le⟩ := hae
      let a := max 0 (x₀ - δ / 2)
      let b := min 1 (x₀ + δ / 2)
      have hab : a < b := by
        dsimp only [a, b]
        have h1 : x₀ - δ / 2 < 1 := by linarith [hx₀.2]
        have h2 : 0 < x₀ + δ / 2 := by linarith [hx₀.1]
        exact max_lt (lt_min zero_lt_one h2) (lt_min h1 (by linarith))
      have hsub : Set.Ioo a b ⊆ N0 := fun x hx => by
        by_contra hxN
        have hxI : x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (le_max_left _ _) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (min_le_left _ _)⟩
        have hdist : dist x x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_trans (le_max_right _ _) (le_of_lt hx.1)],
            by linarith [le_trans (le_of_lt hx.2) (min_le_right _ _)]⟩
        have hd := hδspec hxI hdist; rw [Real.dist_eq, abs_lt] at hd
        have hfx_gt : r < |f.1 x| := by linarith
        have h1 := hN0le x hxN
        change extAbs (.finite (g x)) ≤ TINT_DEF_00034_essSup lebesgueIcc01 (ofRealFun g) at h1
        rw [hreq, extAbs_fin, ofReal_of_nonneg (abs_nonneg _)] at h1
        have hgx : g x = f.1 x := by
          dsimp only [g, TINT_DEF_00024_indicator]; rw [if_pos hxI, mul_one]
        rw [hgx] at h1; linarith [show |f.1 x| ≤ r from h1]
      have hIoo_m : Set.Ioo a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        borelR_subset_lebesgue1D fun _ hM' => hM' (Set.mem_setOf_eq.mpr isOpen_Ioo)
      have hle0 := hN0z ▸ (TINT_PRO_00026_mono_and_sdiff lebesgueIcc01 hIoo_m hN0m hsub).2.1
      exact not_lt.mpr hle0 (lebesgueIcc01_Ioo_pos (le_max_left _ _) hab (min_le_left _ _))
    have heq := le_antisymm hle hge
    change (TINT_DEF_00034_essSup lebesgueIcc01 (ofRealFun g)).toReal = S
    rw [heq]; rfl
  have hinj : Function.Injective ι := fun f₁ f₂ heq => by
    let df : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 } :=
      ⟨fun x => f₁.1 x - f₂.1 x, f₁.2.1.sub f₂.2.1, fun x hx => by dsimp only; rw [f₁.2.2 x hx, f₂.2.2 x hx, sub_self]⟩
    have hdiff_eq : N.add (ι f₁) (N.neg (ι f₂)) = ι df := by
      dsimp only [N, ι, TINT_CEX_00023_contEmbedIcc01, TINT_PRO_00038_lpQuot_normedSpace,
        TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
      rw [Quotient.lift_mk, Quotient.lift₂_mk]
      refine Quotient.sound (ae_of_all lebesgueIcc01 fun x => ?_)
      dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal, df]
      congr 1; ring
    have h0 : N.norm (ι df) = 0 := by
      rw [← hdiff_eq, heq, normed_add_neg_cancel, (N.norm_eq_zero_iff _).mpr rfl]
    rw [hisom] at h0
    have hbdd := (isCompact_Icc.image_of_continuousOn df.2.1.abs).bddAbove
    exact Subtype.ext (funext fun x => by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · have hle : |f₁.1 x - f₂.1 x| ≤ 0 := by
          calc |f₁.1 x - f₂.1 x| ≤ sSup ((fun y => |df.1 y|) '' Set.Icc (0 : ℝ) 1) :=
                le_csSup hbdd ⟨x, hx, rfl⟩
            _ = 0 := h0
        linarith [abs_nonpos_iff.mp hle]
      · rw [f₁.2.2 x hx, f₂.2.2 x hx])
  refine ⟨hisom, hinj, ?_⟩
  intro u hu F hlim
  choose fseq hfseq using hu
  have hdiff_norm : ∀ k m, sSup ((fun x => |(fseq k).1 x - (fseq m).1 x|) '' Set.Icc (0 : ℝ) 1) =
      N.norm (N.add (u k) (N.neg (u m))) := fun k m => by
    rw [← hfseq k, ← hfseq m]
    let dkm : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 } :=
      ⟨fun x => (fseq k).1 x - (fseq m).1 x, (fseq k).2.1.sub (fseq m).2.1,
        fun x hx => by dsimp only; rw [(fseq k).2.2 x hx, (fseq m).2.2 x hx, sub_self]⟩
    have hdiff_eq : N.add (ι (fseq k)) (N.neg (ι (fseq m))) = ι dkm := by
      dsimp only [N, ι, TINT_CEX_00023_contEmbedIcc01, TINT_PRO_00038_lpQuot_normedSpace,
        TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
      rw [Quotient.lift_mk, Quotient.lift₂_mk]
      refine Quotient.sound (ae_of_all lebesgueIcc01 fun x => ?_)
      dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal, dkm]
      congr 1; ring
    rw [hdiff_eq, hisom]
  have hcauchy_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, CauchySeq (fun k => (fseq k).1 x) := fun x hx => by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by linarith)
    refine ⟨K, fun k hk m hm => ?_⟩
    have h1 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at h1
    have h2 := hK m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at h2
    have htri := normed_norm_sub_le N (u k) F (u m)
    rw [normed_norm_sub_comm N F (u m)] at htri
    have hsup := hdiff_norm k m
    have hbdd := (isCompact_Icc.image_of_continuousOn ((fseq k).2.1.sub (fseq m).2.1).abs).bddAbove
    have hpt := le_csSup hbdd ⟨x, hx, rfl⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (le_trans hpt (le_of_eq hsup)) (by linarith [htri, h1, h2])
  let f : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Icc (0 : ℝ) 1 then limUnder atTop (fun k => (fseq k).1 x) else 0
  have hf_tend : ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => (fseq k).1 x) atTop (nhds (f x)) := fun x hx => by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt x hx)
    dsimp only [f]; rw [dif_pos hx, hL.limUnder_eq]; exact hL
  have hunif : TendstoUniformlyOn (fun k => (fseq k).1) f atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by linarith)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk x hx => ?_⟩
    have h1 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at h1
    have hle_m : ∀ m ≥ K, |(fseq k).1 x - (fseq m).1 x| ≤ ε / 2 := fun m hm => by
      have h2 := hK m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _)] at h2
      have htri := normed_norm_sub_le N (u k) F (u m)
      rw [normed_norm_sub_comm N F (u m)] at htri
      have hbdd := (isCompact_Icc.image_of_continuousOn ((fseq k).2.1.sub (fseq m).2.1).abs).bddAbove
      have hpt := le_csSup hbdd ⟨x, hx, rfl⟩
      have hsup_lt : sSup ((fun x => |(fseq k).1 x - (fseq m).1 x|) '' Set.Icc (0 : ℝ) 1) < ε / 2 := by
        rw [hdiff_norm k m]; linarith
      exact le_of_lt (lt_of_le_of_lt hpt hsup_lt)
    have hlim_abs : Tendsto (fun m => |(fseq k).1 x - (fseq m).1 x|) atTop
        (nhds |(fseq k).1 x - f x|) :=
      (tendsto_const_nhds.sub (hf_tend x hx)).abs
    have hle_lim : |(fseq k).1 x - f x| ≤ ε / 2 :=
      le_of_tendsto hlim_abs (Filter.eventually_atTop.mpr ⟨K, hle_m⟩)
    rw [Real.dist_eq, abs_sub_comm]; linarith
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    hunif.continuousOn (Filter.Eventually.of_forall (f := atTop) fun k => (fseq k).2.1).frequently
  have hf_zero : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0 := fun x hx => dif_neg hx
  have hlim_f : TINT_DEF_00035_TendstoNorm N u (ι ⟨f, hf_cont, hf_zero⟩) := by
    unfold TINT_DEF_00035_TendstoNorm
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (by linarith))
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.norm_nonneg _), ← hfseq k]
    let dkf : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 } :=
      ⟨fun x => (fseq k).1 x - f x, (fseq k).2.1.sub hf_cont,
        fun x hx => by dsimp only; rw [(fseq k).2.2 x hx, hf_zero x hx, sub_self]⟩
    have hdiff_eq : N.add (ι (fseq k)) (N.neg (ι ⟨f, hf_cont, hf_zero⟩)) = ι dkf := by
      dsimp only [N, ι, TINT_CEX_00023_contEmbedIcc01, TINT_PRO_00038_lpQuot_normedSpace,
        TINT_PRO_00038_lpQuot_add, TINT_PRO_00038_lpQuot_neg, TINT_PRO_00038_lpQuot_smul]
      rw [Quotient.lift_mk, Quotient.lift₂_mk]
      refine Quotient.sound (ae_of_all lebesgueIcc01 fun x => ?_)
      dsimp only [TINT_THM_00042_lpAdd, ofRealFun, TINT_PRO_00037_realRep, extToReal, dkf]
      congr 1; ring
    rw [hdiff_eq, hisom]
    have hne : ((fun x => |(fseq k).1 x - f x|) '' Set.Icc (0 : ℝ) 1).Nonempty :=
      ⟨|(fseq k).1 0 - f 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hle : sSup ((fun x => |(fseq k).1 x - f x|) '' Set.Icc (0 : ℝ) 1) ≤ ε / 2 :=
      csSup_le hne fun _ ⟨x, hx, hxeq⟩ => by
        rw [← hxeq]; have := hK k hk x hx; rw [Real.dist_eq, abs_sub_comm] at this; exact le_of_lt this
    linarith
  exact ⟨⟨f, hf_cont, hf_zero⟩, normed_limit_unique N hlim_f hlim⟩

/-- `TINT-CEX-00023` (Parte 2): No existe ninguna función `g ∈ ℒ¹([0, 1], λ₁)` que represente
el funcional de evaluación `δ₀(f) = f(0)` sobre `C([0, 1])`. -/
theorem TINT_CEX_00023_evalZero_not_L1_representable :
    (∀ f : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 },
      |f.1 0| ≤ TINT_PRO_00038_lpQuot_norm lebesgueIcc01 .infty (TINT_CEX_00023_contEmbedIcc01 f)) ∧
    TINT_PRO_00038_lpQuot_norm lebesgueIcc01 .infty
      (TINT_CEX_00023_contEmbedIcc01 ⟨TINT_DEF_00024_indicator (Set.Icc 0 1),
        continuousOn_const.congr fun _ hx => if_pos hx,
        fun _ hx => if_neg hx⟩) = 1 ∧
    (¬ ∃ g : ℝ → TINT_DEF_00015_ExtReal,
      TINT_DEF_00028_L1Integrable lebesgueIcc01 g ∧
      ∀ f : { h : ℝ → ℝ // ContinuousOn h (Set.Icc 0 1) ∧ ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 },
        f.1 0 = TINT_DEF_00028_l1Integral lebesgueIcc01
          (ofRealFun fun x => f.1 x * TINT_PRO_00037_realRep g x)) := by
  have hisom := TINT_CEX_00023_cont_isometric_closed_subspace.1
  refine ⟨fun f => ?_, ?_, ?_⟩
  · have h := hisom f
    dsimp only [TINT_PRO_00038_lpQuot_normedSpace] at h
    rw [h]
    exact le_csSup (isCompact_Icc.image_of_continuousOn f.2.1.abs).bddAbove
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · have h := hisom ⟨TINT_DEF_00024_indicator (Set.Icc 0 1),
        continuousOn_const.congr fun x hx => if_pos hx,
        fun x hx => if_neg hx⟩
    dsimp only [TINT_PRO_00038_lpQuot_normedSpace] at h
    rw [h]
    have hne : ((fun x : ℝ => |TINT_DEF_00024_indicator (Set.Icc 0 1) x|) '' Set.Icc (0 : ℝ) 1).Nonempty :=
      ⟨1, 0, ⟨le_rfl, zero_le_one⟩, by simp [TINT_DEF_00024_indicator]⟩
    apply le_antisymm
    · exact csSup_le hne fun _ ⟨x, hx, heq⟩ => by rw [← heq]; simp [TINT_DEF_00024_indicator, hx]
    · exact le_csSup ⟨1, fun _ ⟨x, hx, heq⟩ => by rw [← heq]; simp [TINT_DEF_00024_indicator, hx]⟩
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [TINT_DEF_00024_indicator]⟩
  · rintro ⟨g, hg_int, hrep⟩
    let fk : ℕ → ℝ → ℝ := fun k x =>
      if x ∈ Set.Icc (0 : ℝ) 1 then max (1 - ((k + 1 : ℕ) : ℝ) * x) 0 else 0
    have hfk_cont : ∀ k, ContinuousOn (fk k) (Set.Icc 0 1) := fun k =>
      ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const).continuousOn.congr
        fun x hx => if_pos hx
    have hfk_zero : ∀ k x, x ∉ Set.Icc (0 : ℝ) 1 → fk k x = 0 := fun k x hx => if_neg hx
    have hfk_m : ∀ k, TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (fk k) := fun k => by
      have hm := realMeasurable_mul
        (fun c => borelR_subset_lebesgue1D fun _ hM => hM (by
          change IsOpen { x : ℝ | c < max (1 - ((k + 1 : ℕ) : ℝ) * x) 0 }
          exact isOpen_lt continuous_const
            ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)))
        (realMeasurable_indicator Icc01_mem_lebesgue1D_hd)
      have heq : (fun x => max (1 - ((k + 1 : ℕ) : ℝ) * x) 0 * TINT_DEF_00024_indicator (Set.Icc 0 1) x) = fk k := by
        funext x; dsimp only [fk, TINT_DEF_00024_indicator]; split_ifs <;> ring
      rwa [heq] at hm
    have hfk_0 : ∀ k, fk k 0 = 1 := fun k => by dsimp only [fk]; simp
    have hfk_bd : ∀ k x, 0 ≤ x → 0 ≤ fk k x ∧ fk k x ≤ 1 := fun k x hx => by
      dsimp only [fk]; split_ifs
      · exact ⟨le_max_right _ _, max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) zero_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
    let gr := TINT_PRO_00037_realRep g
    have hgr_m : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D gr := by
      have hlp : TINT_DEF_00034_InLp lebesgueIcc01 (.fin 1 le_rfl) g := by
        rw [TINT_DEF_00028_l1Integrable_iff_abs lebesgueIcc01] at hg_int
        exact ⟨hg_int.1, by
          show TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral lebesgueIcc01 fun x =>
              TINT_DEF_00034_nnPow (extAbs (g x)) 1 one_pos) (1 / 1) (by norm_num) < posInf
          have hinv : (1 / 1 : ℝ) = 1 := by norm_num
          have h1 : TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral lebesgueIcc01 fun x =>
              TINT_DEF_00034_nnPow (extAbs (g x)) 1 one_pos) (1 / 1) (by norm_num) =
              TINT_DEF_00026_nnIntegral lebesgueIcc01 fun x => extAbs (g x) := by
            have he1 : ∀ (a : TINT_DEF_00015_NNExtReal) (hp : 0 < (1 / 1 : ℝ)),
                TINT_DEF_00034_nnPow a (1 / 1) hp = a := fun a hp => by
              cases a with
              | posInf => rfl
              | finite r hr =>
                change TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow r (1 / 1)) _ = .finite r hr
                congr 1; rw [hinv]; exact rpow_one_right_hd hr
            rw [he1]
            congr 1; funext x; exact nnPow_one_right _
          rw [h1]; exact hg_int.2⟩
      exact (TINT_PRO_00037_finite_ae_and_realRep lebesgueIcc01 hlp).2.1
    have hgr_abs_fin : TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal |gr x|) < posInf := by
      have hg_lp : TINT_DEF_00034_InLp lebesgueIcc01 (.fin 1 le_rfl) g := by
        rw [TINT_DEF_00028_l1Integrable_iff_abs lebesgueIcc01] at hg_int
        exact ⟨hg_int.1, by
          show TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral lebesgueIcc01 fun x =>
              TINT_DEF_00034_nnPow (extAbs (g x)) 1 one_pos) (1 / 1) (by norm_num) < posInf
          have hinv : (1 / 1 : ℝ) = 1 := by norm_num
          have h1 : TINT_DEF_00034_nnPow (TINT_DEF_00026_nnIntegral lebesgueIcc01 fun x =>
              TINT_DEF_00034_nnPow (extAbs (g x)) 1 one_pos) (1 / 1) (by norm_num) =
              TINT_DEF_00026_nnIntegral lebesgueIcc01 fun x => extAbs (g x) := by
            have he1 : ∀ (a : TINT_DEF_00015_NNExtReal) (hp : 0 < (1 / 1 : ℝ)),
                TINT_DEF_00034_nnPow a (1 / 1) hp = a := fun a hp => by
              cases a with
              | posInf => rfl
              | finite r hr =>
                change TINT_DEF_00015_NNExtReal.finite (TINT_LEM_00011_rpow r (1 / 1)) _ = .finite r hr
                congr 1; rw [hinv]; exact rpow_one_right_hd hr
            rw [he1]
            congr 1; funext x; exact nnPow_one_right _
          rw [h1]; exact hg_int.2⟩
      have heq := (TINT_PRO_00037_finite_ae_and_realRep lebesgueIcc01 hg_lp).2.2.2
      rw [TINT_DEF_00028_l1Integrable_iff_abs lebesgueIcc01] at hg_int
      have hfin := hg_int.2
      have h1 : TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => extAbs (g x)) =
          TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun x => ofReal |gr x|) := by
        have h := congrArg (fun z => TINT_DEF_00034_nnPow z 1 one_pos) heq
        dsimp only [TINT_DEF_00034_lpNorm] at h
        rw [nnPow_inv_cancel _ one_pos, nnPow_inv_cancel _ one_pos] at h
        have hl : (fun x => TINT_DEF_00034_nnPow (extAbs (g x)) 1 one_pos) = fun x => extAbs (g x) :=
          funext fun _ => nnPow_one_right _
        have hr : (fun x => TINT_DEF_00034_nnPow (extAbs (ofRealFun gr x)) 1 one_pos) =
            fun x => ofReal |gr x| := funext fun x => by
          rw [nnPow_one_right, ofRealFun, extAbs_fin]
        rw [hl, hr] at h; exact h.symm
      rwa [← h1]
    have h0_m : ({0} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
      have : ({0} : Set ℝ) = Set.Icc 0 0 := by ext x; simp [le_antisymm_iff]
      rw [this]
      exact borelR_subset_lebesgue1D (by
        have hco : (Set.Icc (0 : ℝ) 0)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
        simpa using TINT_DEF_00019_borelSigmaR.compl_mem hco)
    have h0_zero : lebesgueIcc01 ({0} : Set ℝ) = 0 := by
      have : ({0} : Set ℝ) ∩ Set.Icc 0 1 = {0} := by ext x; simp
      show TINT_DEF_00022_lebesgueMeasure1D ({0} ∩ Set.Icc 0 1) = 0
      rw [this]
      have hbox := TINT_THM_00025_box_vol.1 (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => le_rfl)
      have h1 : TINT_DEF_00022_embed1D '' ({0} : Set ℝ) =
          TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) := by
        ext v; simp only [Set.mem_image, Set.mem_singleton_iff, TINT_DEF_00018_closedBox]
        constructor
        · rintro ⟨y, rfl, rfl⟩ _; exact ⟨le_rfl, le_rfl⟩
        · intro hv; exact ⟨0, rfl, by funext i; fin_cases i; exact le_antisymm (hv 0).2 (hv 0).1 |>.symm⟩
      rw [show TINT_DEF_00022_lebesgueMeasure1D {0} =
          TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {0}) from rfl,
        h1, hbox, Fin.prod_univ_one, sub_self, ofReal_zero_hd]
    have hconv : TINT_DEF_00027_AlmostEverywhere lebesgueIcc01
        (fun x => Tendsto (fun k => fk k x * gr x) atTop (nhds 0)) :=
      ⟨({0} : Set ℝ) ∪ (Set.Icc 0 1)ᶜ,
        TINT_DEF_00022_lebesgueSigma1D.union_mem h0_m (TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D_hd),
        by
          have hu := measure_union_le lebesgueIcc01 h0_m (TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D_hd)
          have hcz : lebesgueIcc01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
            show TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc 0 1)ᶜ ∩ Set.Icc 0 1) = 0
            rw [Set.compl_inter_self]; exact TINT_DEF_00022_lebesgueMeasure1D.empty
          rw [h0_zero, hcz, add_zero] at hu; exact le_antisymm hu (zero_le _),
        fun x hx => by
          have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
          have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by by_contra h; exact hx (Or.inr h)
          have hxpos : 0 < x := lt_of_le_of_ne hxI.1 (Ne.symm hx0)
          obtain ⟨K, hK⟩ := exists_nat_gt (1 / x)
          refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
          have h1 : 1 ≤ ((k + 1 : ℕ) : ℝ) * x := by
            have : 1 / x < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast Nat.le_trans hk (Nat.le_succ k))
            have := (div_lt_iff₀ hxpos).mp this; linarith
          dsimp only [fk]; rw [if_pos hxI, max_eq_right (by linarith), zero_mul]⟩
    have hdom : ∀ k, TINT_DEF_00027_AlmostEverywhere lebesgueIcc01
        (fun x => ofReal |fk k x * gr x| ≤ ofReal |gr x|) := fun k =>
      ⟨(Set.Icc (0 : ℝ) 1)ᶜ, TINT_DEF_00022_lebesgueSigma1D.compl_mem Icc01_mem_lebesgue1D_hd,
        by
          show TINT_DEF_00022_lebesgueMeasure1D ((Set.Icc 0 1)ᶜ ∩ Set.Icc 0 1) = 0
          rw [Set.compl_inter_self]; exact TINT_DEF_00022_lebesgueMeasure1D.empty,
        fun x hx => by
          have hxI : x ∈ Set.Icc (0 : ℝ) 1 := by by_contra h; exact hx h
          apply ofReal_mono_hd
          rw [abs_mul, abs_of_nonneg (hfk_bd k x hxI.1).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hfk_bd k x hxI.1).2⟩
    have hDCT := TINT_THM_00031_dominated_convergence_real lebesgueIcc01
      (fun k x => fk k x * gr x) (fun _ => 0) (fun x => ofReal |gr x|)
      (fun k => realMeasurable_mul (hfk_m k) hgr_m)
      (realMeasurable_const_hd _ 0)
      (by
        have heq : (fun x => ofReal |gr x|) = fun x => extAbs (ofRealFun gr x) :=
          funext fun x => by rw [ofRealFun, extAbs_fin]
        rw [heq]; exact nnMeasurable_extAbs hgr_m)
      hgr_abs_fin hconv hdom
    have hlim_val : Tendsto (fun k => l1IntegralR lebesgueIcc01 fun x => fk k x * gr x) atTop
        (nhds (l1IntegralR lebesgueIcc01 fun _ => (0 : ℝ))) := hDCT.2.2.2
    have hconst1 : (fun k => l1IntegralR lebesgueIcc01 fun x => fk k x * gr x) =
        fun _ => (1 : ℝ) := funext fun k => by
      change TINT_DEF_00028_l1Integral lebesgueIcc01 (ofRealFun fun x => fk k x * gr x) = 1
      rw [← hrep ⟨fk k, hfk_cont k, hfk_zero k⟩]; exact hfk_0 k
    have hzero0 : l1IntegralR lebesgueIcc01 (fun _ => (0 : ℝ)) = 0 := by
      rw [l1IntegralR_of_nonneg lebesgueIcc01 (fun _ => le_rfl)]
      have : (fun _ : ℝ => ofReal 0) = fun _ => (0 : TINT_DEF_00015_NNExtReal) := funext fun _ => ofReal_zero_hd
      rw [this, show TINT_DEF_00026_nnIntegral lebesgueIcc01 (fun _ => 0) = 0 from by
        have h := nnIntegral_indicator_hd lebesgueIcc01 TINT_DEF_00022_lebesgueSigma1D.empty_mem
        rw [lebesgueIcc01.empty] at h
        have heq : (fun _ : ℝ => (0 : TINT_DEF_00015_NNExtReal)) = TINT_DEF_00024_nnIndicator ∅ :=
          funext fun x => by simp [TINT_DEF_00024_nnIndicator]
        rw [heq]; exact h]; rfl
    rw [hconst1, hzero0] at hlim_val
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim_val
    norm_num at h10

end TratadoIntegracion.Chapter8.HilbertDuality
