import TratadoIntegracion.Chapter7.LinearLebesgue
import TratadoIntegracion.Chapter6.RiemannComparisonVolterra

/-!
# Capítulo 7 (§7.6) — Cambio de variables para `C¹`-difeomorfismos en `ℝⁿ` y la integral gaussiana

Certificación formal en Lean 4 de los 4 nodos de §7.6 de `TINT-C07 v1.0.0`:
- `TINT-DEF-00033` (§7.6.1, `choice-use: none`): diferenciabilidad de Fréchet en `(ℝⁿ, ‖·‖_∞)`,
  derivadas parciales, matriz jacobiana `J_Φ`, clase `C¹(U; ℝⁿ)` y `C¹`-difeomorfismo.
- `TINT-LEM-00010` (§7.6.2, `choice-use: AC_omega`): diferenciabilidad `C¹ → Fréchet` (`DΦ = J_Φ`),
  continuidad, regla de la cadena y diferencial de la inversa, cota Lipschitz aguda `L_Q` sobre
  cajas compactas, propiedad `N` de Lusin (subdivisión exacta en cubos `h = min(s, ρ/2)`) y
  distorsión cúbica local `λ_n*(Φ(Q)) ≤ (1 + ε)^n |det DΦ(x₀)| λ_n(Q)`.
- `TINT-THM-00040` (§7.6.3, `choice-use: AC_omega`): teorema de cambio de variables para
  `C¹`-difeomorfismos `Φ : U → V` en `ℝⁿ` (preservación de `ℒ(ℝⁿ)`, desigualdad superior sobre
  abiertos vía malla diádica determinista, extensión a medibles y funciones no negativas, cierre
  de la igualdad exacta vía `Φ⁻¹` y versión en `ℒ¹`).
- `TINT-COR-00013` (§7.6.4, `choice-use: AC_omega`): coordenadas polares en `ℝ²` reutilizando
  `TINT_DEF_00013_sin`, `TINT_DEF_00013_cos`, `TINT_PRO_00021_pi`, exponencial real propia
  `TINT_COR_00013_exp` por serie de potencias y evaluación exacta de la integral gaussiana
  `∫_ℝ exp(-x²) dλ₁ = √π`.
-/

namespace TratadoIntegracion.Chapter7.ChangeOfVariables

open TratadoIntegracion.Chapter1.BarrowDirichlet
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties
open TratadoIntegracion.Chapter2.FTC
open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter4.Volterra
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter5.RegularityVitali
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter6.RiemannComparisonVolterra
open TratadoIntegracion.Chapter7.ExtensionCompletion
open TratadoIntegracion.Chapter7.ProductMeasure
open TratadoIntegracion.Chapter7.FubiniTonelli
open TratadoIntegracion.Chapter7.LinearLebesgue

/-! ### `TINT-DEF-00033` (§7.6.1, `choice-use: none`): Diferenciabilidad de Fréchet, matriz jacobiana, clase `C¹` y `C¹`-difeomorfismos -/

/-- Diferenciabilidad de Fréchet de `Φ : ℝⁿ → ℝⁿ` en `x₀ ∈ U` con diferencial lineal `A ∈ M_n(ℝ)`. -/
def TINT_DEF_00033_HasFrechetDerivAtN {n : ℕ} (U : Set (Fin n → ℝ))
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) (A : TINT_DEF_00032_MatrixRn n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    (∀ y : Fin n → ℝ, (∀ i, |y i - x₀ i| < δ) → y ∈ U) ∧
    ∀ h : Fin n → ℝ, (∀ i, |h i| < δ) →
      TINT_DEF_00032_vecInfNorm
        (fun i => Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply A h i) ≤
        ε * TINT_DEF_00032_vecInfNorm h

/-- Derivada parcial `∂Φ_i/∂x_j(x₀) = d` (como derivada unidimensional en `t = 0`). -/
def TINT_DEF_00033_HasPartialDerivAt {n : ℕ} (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (i j : Fin n) (d : ℝ) : Prop :=
  HasDerivAt (fun t : ℝ => Φ (fun k => x₀ k + t * TINT_DEF_00032_stdBasis j k) i) d 0

/-- Valor canónico de la derivada parcial `∂Φ_i/∂x_j(x₀)`. -/
noncomputable def TINT_DEF_00033_partialDeriv {n : ℕ} (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (i j : Fin n) : ℝ :=
  deriv (fun t : ℝ => Φ (fun k => x₀ k + t * TINT_DEF_00032_stdBasis j k) i) 0

/-- Matriz jacobiana `J_Φ(x₀) = (∂Φ_i/∂x_j(x₀)) ∈ M_n(ℝ)`. -/
noncomputable def TINT_DEF_00033_jacobianMat {n : ℕ} (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : TINT_DEF_00032_MatrixRn n :=
  fun i j => TINT_DEF_00033_partialDeriv Φ x₀ i j

/-- Continuidad escalar en `U ⊆ ℝⁿ` respecto de la topología `𝒯_n` (`ℓ_∞`). -/
def TINT_DEF_00033_IsContinuousOnN {n : ℕ} (U : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y ∈ U, (∀ i, |y i - x₀ i| < δ) → |g y - g x₀| < ε

/-- Clase `C¹(U; ℝⁿ)`: `U` abierto y todas las derivadas parciales existen y son continuas en `U`. -/
def TINT_DEF_00033_IsC1On {n : ℕ} (U : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  TINT_DEF_00018_IsOpenN U ∧
  (∀ x ∈ U, ∀ i j : Fin n,
    TINT_DEF_00033_HasPartialDerivAt Φ x i j (TINT_DEF_00033_partialDeriv Φ x i j)) ∧
  (∀ i j : Fin n, TINT_DEF_00033_IsContinuousOnN U (fun x => TINT_DEF_00033_partialDeriv Φ x i j))

/-- `C¹`-difeomorfismo `Φ : U → V` con inversa explícita `Ψ : V → U` de clase `C¹`. -/
structure TINT_DEF_00033_IsC1Diffeo {n : ℕ} (U V : Set (Fin n → ℝ))
    (Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  openU : TINT_DEF_00018_IsOpenN U
  openV : TINT_DEF_00018_IsOpenN V
  mapsTo : ∀ x ∈ U, Φ x ∈ V
  invMapsTo : ∀ y ∈ V, Ψ y ∈ U
  left_inv : ∀ x ∈ U, Ψ (Φ x) = x
  right_inv : ∀ y ∈ V, Φ (Ψ y) = y
  c1_fwd : TINT_DEF_00033_IsC1On U Φ
  c1_inv : TINT_DEF_00033_IsC1On V Ψ

/-! ### Auxiliares topológicos y de cálculo en `(ℝⁿ, 𝒯_n)` -/

/-- Toda función constante `X → NNExtReal` es medible respecto de cualquier `σ`-álgebra. -/
private lemma nnMeasurable_const {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    (c : TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00023_NNMeasurable M (fun _ => c) := fun a => by
  by_cases h : TINT_DEF_00015_ExtReal.finite a < c.toExtReal
  · have : { _x : X | TINT_DEF_00015_ExtReal.finite a < c.toExtReal } = Set.univ := by
      ext _; simp [h]
    rw [this]; exact M.univ_mem
  · have : { _x : X | TINT_DEF_00015_ExtReal.finite a < c.toExtReal } = ∅ := by
      ext _; simp [h]
    rw [this]; exact M.empty_mem

private lemma isOpenN_union {n : ℕ} {U V : Set (Fin n → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) (hV : TINT_DEF_00018_IsOpenN V) :
    TINT_DEF_00018_IsOpenN (U ∪ V) := by
  rintro x (hx | hx)
  · obtain ⟨r, hr, hb⟩ := hU x hx
    exact ⟨r, hr, fun y hy => Or.inl (hb hy)⟩
  · obtain ⟨r, hr, hb⟩ := hV x hx
    exact ⟨r, hr, fun y hy => Or.inr (hb hy)⟩

private lemma isOpenN_inter {n : ℕ} {U V : Set (Fin n → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) (hV : TINT_DEF_00018_IsOpenN V) :
    TINT_DEF_00018_IsOpenN (U ∩ V) := by
  rintro x ⟨hxU, hxV⟩
  obtain ⟨r₁, hr₁, hb₁⟩ := hU x hxU
  obtain ⟨r₂, hr₂, hb₂⟩ := hV x hxV
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy =>
    ⟨hb₁ fun i => lt_of_lt_of_le (hy i) (min_le_left _ _),
     hb₂ fun i => lt_of_lt_of_le (hy i) (min_le_right _ _)⟩⟩

private lemma isCompactN_empty {n : ℕ} : TINT_DEF_00018_IsCompactN (∅ : Set (Fin n → ℝ)) :=
  fun _ _ _ => ⟨∅, by simp, by simp⟩

/-- Si `HasPartialDerivAt Φ x i j d`, entonces `partialDeriv Φ x i j = d`. -/
lemma partialDeriv_eq_of_hasPartialDerivAt {n : ℕ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {i j : Fin n} {d : ℝ}
    (h : TINT_DEF_00033_HasPartialDerivAt Φ x i j d) :
    TINT_DEF_00033_partialDeriv Φ x i j = d :=
  h.deriv

/-- Unicidad de la matriz de Fréchet en un punto `x₀`. -/
lemma frechet_unique {n : ℕ} {U : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {A B : TINT_DEF_00032_MatrixRn n}
    (hA : TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ A)
    (hB : TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ B) :
    A = B := by
  ext i j
  by_contra hne
  have hdiff_pos : 0 < |A i j - B i j| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |A i j - B i j| / 4
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, _, hbA⟩ := hA ε hε
  obtain ⟨δ₂, hδ₂, _, hbB⟩ := hB ε hε
  let t := min δ₁ δ₂ / 2
  have ht : 0 < t := by positivity
  have ht1 : t < δ₁ := lt_of_le_of_lt (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])
  have ht2 : t < δ₂ := lt_of_le_of_lt (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂])
  let h : Fin n → ℝ := fun k => t * TINT_DEF_00032_stdBasis j k
  have hh1 : ∀ k, |h k| < δ₁ := fun k => by
    dsimp only [h, TINT_DEF_00032_stdBasis]
    split_ifs <;> simp [abs_of_pos ht, ht1, hδ₁]
  have hh2 : ∀ k, |h k| < δ₂ := fun k => by
    dsimp only [h, TINT_DEF_00032_stdBasis]
    split_ifs <;> simp [abs_of_pos ht, ht2, hδ₂]
  have hnorm : TINT_DEF_00032_vecInfNorm h = t := by
    refine le_antisymm (vecInfNorm_le _ (le_of_lt ht) fun k => ?_) ?_
    · dsimp only [h, TINT_DEF_00032_stdBasis]
      split_ifs <;> simp [abs_of_pos ht, le_of_lt ht]
    · have hj := abs_le_vecInfNorm h j
      simpa [h, TINT_DEF_00032_stdBasis, abs_of_pos ht] using hj
  have hestA := le_trans (abs_le_vecInfNorm _ i) (hbA h hh1)
  have hestB := le_trans (abs_le_vecInfNorm _ i) (hbB h hh2)
  rw [hnorm] at hestA hestB
  have hAh : TINT_DEF_00032_matApply A h i = t * A i j := by
    simp only [TINT_DEF_00032_matApply, h, TINT_DEF_00032_stdBasis]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hkj; simp [hkj]
    · intro hk; exact False.elim (hk (Finset.mem_univ j))
  have hBh : TINT_DEF_00032_matApply B h i = t * B i j := by
    simp only [TINT_DEF_00032_matApply, h, TINT_DEF_00032_stdBasis]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hkj; simp [hkj]
    · intro hk; exact False.elim (hk (Finset.mem_univ j))
  have htri : |t * (A i j - B i j)| ≤ 2 * ε * t := by
    have heq : t * (A i j - B i j) =
        (Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply B h i) -
        (Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply A h i) := by
      rw [hAh, hBh]; ring
    rw [heq]
    calc |(Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply B h i) -
            (Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply A h i)|
        ≤ |Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply B h i| +
          |Φ (fun k => x₀ k + h k) i - Φ x₀ i - TINT_DEF_00032_matApply A h i| := abs_sub _ _
      _ ≤ ε * t + ε * t := add_le_add hestB hestA
      _ = 2 * ε * t := by ring
  rw [abs_mul, abs_of_pos ht] at htri
  have : |A i j - B i j| ≤ 2 * ε := by nlinarith
  dsimp only [ε] at this
  linarith

/-- Toda función continua escalar en `U` está acotada superiormente sobre cualquier compacto `K ⊆ U`. -/
private lemma continuousOnN_bddAbove_of_compact {n : ℕ} {U K : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : TINT_DEF_00033_IsContinuousOnN U g)
    (hK : TINT_DEF_00018_IsCompactN K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, |g z| ≤ M := by
  classical
  have hball : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ U, (∀ i, |w i - z i| < r) → |g w - g z| < 1 :=
    fun z hz => hg z (hKU hz) 1 zero_lt_one
  let rad : (Fin n → ℝ) → ℝ := fun z =>
    if hz : z ∈ K then (hball z hz).choose else 1
  have hrad_pos : ∀ z ∈ K, 0 < rad z := fun z hz => by
    simp only [rad, dif_pos hz]; exact (hball z hz).choose_spec.1
  have hrad_est : ∀ z ∈ K, ∀ w ∈ U, (∀ i, |w i - z i| < rad z) → |g w - g z| < 1 :=
    fun z hz => by simp only [rad, dif_pos hz]; exact (hball z hz).choose_spec.2
  let ballOf : (Fin n → ℝ) → Set (Fin n → ℝ) := fun z =>
    { w | ∀ i, |w i - z i| < rad z }
  have hball_open : ∀ z ∈ K, TINT_DEF_00018_IsOpenN (ballOf z) := fun z hz w hw => by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let ρ := Finset.univ.inf' hne (fun i : Fin n => rad z - |w i - z i|)
      have hρ : 0 < ρ := by
        rw [Finset.lt_inf'_iff]
        intro i _; linarith [hw i]
      refine ⟨ρ, hρ, fun u hu i => ?_⟩
      have hi : ρ ≤ rad z - |w i - z i| := Finset.inf'_le _ (Finset.mem_univ i)
      have htri : |u i - z i| ≤ |u i - w i| + |w i - z i| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u i - w i) (w i - z i)
      linarith [hu i]
  let 𝒰 : Set (Set (Fin n → ℝ)) := ballOf '' K
  have h𝒰_open : ∀ W ∈ 𝒰, TINT_DEF_00018_IsOpenN W := by
    rintro _ ⟨z, hz, rfl⟩; exact hball_open z hz
  have h𝒰_cov : K ⊆ ⋃₀ 𝒰 := fun z hz =>
    ⟨ballOf z, ⟨z, hz, rfl⟩, fun i => by simp [hrad_pos z hz]⟩
  obtain ⟨ℱ, hℱsub, hℱcov⟩ := hK 𝒰 h𝒰_open h𝒰_cov
  let center : Set (Fin n → ℝ) → Fin n → ℝ := fun W =>
    if h : W ∈ 𝒰 then h.choose else fun _ => 0
  let M : ℝ := ∑ W ∈ ℱ, (|g (center W)| + 1)
  refine ⟨M, Finset.sum_nonneg fun W _ => by positivity, fun z hz => ?_⟩
  obtain ⟨W, hWℱ, hzW⟩ := Set.mem_iUnion₂.mp (hℱcov hz)
  have hW𝒰 : W ∈ 𝒰 := hℱsub hWℱ
  let c := center W
  have hcK : c ∈ K := by
    dsimp only [c, center]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.1
  have hW_eq : ballOf c = W := by
    dsimp only [c, center]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.2
  rw [← hW_eq] at hzW
  have hdiff := hrad_est c hcK z (hKU hz) hzW
  have hgz : |g z| ≤ |g c| + 1 := by
    have htri : |g z| ≤ |g z - g c| + |g c| := by
      simpa [sub_add_cancel] using abs_add_le (g z - g c) (g c)
    linarith
  have hleM : |g c| + 1 ≤ M :=
    Finset.single_le_sum (f := fun V => |g (center V)| + 1) (fun V _ => by positivity) hWℱ
  exact le_trans hgz hleM

/-- Suma y máximo finito de funciones continuas en `U` son continuas en `U`. -/
lemma continuousOnN_sum {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (S : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (hg : ∀ j ∈ S, TINT_DEF_00033_IsContinuousOnN U (g j)) :
    TINT_DEF_00033_IsContinuousOnN U (fun x => ∑ j ∈ S, g j x) := by
  classical
  revert hg
  refine Finset.induction_on S ?_ ?_
  · intro _ x₀ _ ε hε; exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
  · intro a s ha ih hg x₀ hx₀ ε hε
    obtain ⟨δ₁, hδ₁, hb₁⟩ := hg a (Finset.mem_insert_self a s) x₀ hx₀ (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) x₀ hx₀ (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
    dsimp only
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hb₁ y hy (fun i => lt_of_lt_of_le (hdist i) (min_le_left _ _))
    have h2 := hb₂ y hy (fun i => lt_of_lt_of_le (hdist i) (min_le_right _ _))
    have htri : |(g a y + ∑ j ∈ s, g j y) - (g a x₀ + ∑ j ∈ s, g j x₀)| ≤
        |g a y - g a x₀| + |(∑ j ∈ s, g j y) - (∑ j ∈ s, g j x₀)| := by
      simpa [sub_add_sub_comm] using abs_add_le (g a y - g a x₀) ((∑ j ∈ s, g j y) - (∑ j ∈ s, g j x₀))
    linarith

lemma continuousOnN_abs {n : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : TINT_DEF_00033_IsContinuousOnN U g) :
    TINT_DEF_00033_IsContinuousOnN U (fun x => |g x|) := by
  intro x₀ hx₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := hg x₀ hx₀ ε hε
  refine ⟨δ, hδ, fun y hy hdist => lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) (hb y hy hdist)⟩

lemma continuousOnN_mul {n : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : TINT_DEF_00033_IsContinuousOnN U f) (hg : TINT_DEF_00033_IsContinuousOnN U g) :
    TINT_DEF_00033_IsContinuousOnN U (fun x => f x * g x) := by
  intro x₀ hx₀ ε hε
  have hden : 0 < |f x₀| + |g x₀| + 1 := by positivity
  let η := min 1 (ε / (2 * (|f x₀| + |g x₀| + 1)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hf x₀ hx₀ η hη
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hg x₀ hx₀ η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
  have h1 := hb₁ y hy (fun i => lt_of_lt_of_le (hdist i) (min_le_left _ _))
  have h2 := hb₂ y hy (fun i => lt_of_lt_of_le (hdist i) (min_le_right _ _))
  have hfy : |f y| ≤ |f x₀| + 1 := by
    have htri : |f y| ≤ |f y - f x₀| + |f x₀| := by
      simpa [sub_add_cancel] using abs_add_le (f y - f x₀) (f x₀)
    have hη1 : η ≤ 1 := min_le_left _ _
    linarith
  have htri : |f y * g y - f x₀ * g x₀| ≤ |f y| * |g y - g x₀| + |g x₀| * |f y - f x₀| := by
    have heq : f y * g y - f x₀ * g x₀ = f y * (g y - g x₀) + (f y - f x₀) * g x₀ := by ring
    rw [heq]
    calc |f y * (g y - g x₀) + (f y - f x₀) * g x₀|
        ≤ |f y * (g y - g x₀)| + |(f y - f x₀) * g x₀| := abs_add_le _ _
      _ = |f y| * |g y - g x₀| + |g x₀| * |f y - f x₀| := by rw [abs_mul, abs_mul]; ring
  have hη2 : η ≤ ε / (2 * (|f x₀| + |g x₀| + 1)) := min_le_right _ _
  have hterm1 : |f y| * |g y - g x₀| < (|f x₀| + 1) * η := by
    have h1' : |f y| * |g y - g x₀| ≤ (|f x₀| + 1) * |g y - g x₀| :=
      mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
    have h2' : (|f x₀| + 1) * |g y - g x₀| < (|f x₀| + 1) * η :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    exact lt_of_le_of_lt h1' h2'
  have hterm2 : |g x₀| * |f y - f x₀| ≤ |g x₀| * η :=
    mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg _)
  have hsum : (|f x₀| + 1) * η + |g x₀| * η ≤ ε / 2 := by
    have hfac : (|f x₀| + 1) * η + |g x₀| * η = (|f x₀| + |g x₀| + 1) * η := by ring
    rw [hfac]
    have := mul_le_mul_of_nonneg_left hη2 (le_of_lt hden)
    have hrhs : (|f x₀| + |g x₀| + 1) * (ε / (2 * (|f x₀| + |g x₀| + 1))) = ε / 2 := by
      field_simp [ne_of_gt hden]
    linarith
  linarith

lemma continuousOnN_prod {n : ℕ} {ι : Type*} {U : Set (Fin n → ℝ)} (S : Finset ι)
    (g : ι → (Fin n → ℝ) → ℝ) (hg : ∀ j ∈ S, TINT_DEF_00033_IsContinuousOnN U (g j)) :
    TINT_DEF_00033_IsContinuousOnN U (fun x => ∏ j ∈ S, g j x) := by
  classical
  revert hg
  refine Finset.induction_on S ?_ ?_
  · intro _ x₀ _ ε hε; exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
  · intro a s ha ih hg
    have hmul := continuousOnN_mul (hg a (Finset.mem_insert_self a s))
      (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.prod_insert ha] using hmul

/-- Continuidad de `x ↦ ‖J_Φ(x)‖_∞` y `x ↦ |det J_Φ(x)|` cuando `Φ ∈ C¹(U; ℝⁿ)`. -/
lemma continuousOnN_matInfNorm {n : ℕ} {U : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → TINT_DEF_00032_MatrixRn n}
    (hA : ∀ i j : Fin n, TINT_DEF_00033_IsContinuousOnN U (fun x => A x i j)) :
    TINT_DEF_00033_IsContinuousOnN U (fun x => TINT_DEF_00032_matInfNorm (A x)) := by
  intro x₀ hx₀ ε hε
  by_cases hn : n = 0
  · subst hn; exact ⟨1, zero_lt_one, fun y _ _ => by simp [TINT_DEF_00032_matInfNorm, hε]⟩
  · have hrow : ∀ i : Fin n, TINT_DEF_00033_IsContinuousOnN U (fun x => ∑ j : Fin n, |A x i j|) :=
      fun i => continuousOnN_sum Finset.univ _ (fun j _ => continuousOnN_abs (hA i j))
    classical
    have hdel : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
        ∀ y ∈ U, (∀ k, |y k - x₀ k| < δ) →
          |(∑ j : Fin n, |A y i j|) - (∑ j : Fin n, |A x₀ i j|)| < ε :=
      fun i => hrow i x₀ hx₀ ε hε
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let δ := Finset.univ.inf' hne (fun i : Fin n => (hdel i).choose)
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ => (hdel i).choose_spec.1
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    have hri : ∀ i : Fin n, |(∑ j : Fin n, |A y i j|) - (∑ j : Fin n, |A x₀ i j|)| < ε := fun i =>
      (hdel i).choose_spec.2 y hy fun k => lt_of_lt_of_le (hdist k) (Finset.inf'_le _ (Finset.mem_univ i))
    rw [abs_lt]
    have h1 : TINT_DEF_00032_matInfNorm (A y) < TINT_DEF_00032_matInfNorm (A x₀) + ε := by
      unfold TINT_DEF_00032_matInfNorm
      rw [dif_pos hne, dif_pos hne, Finset.sup'_lt_iff]
      intro i _
      have hi1 := (abs_lt.mp (hri i)).2
      have hi2 := Finset.le_sup' (fun r => ∑ j : Fin n, |A x₀ r j|) (Finset.mem_univ i)
      linarith
    have h2 : TINT_DEF_00032_matInfNorm (A x₀) < TINT_DEF_00032_matInfNorm (A y) + ε := by
      unfold TINT_DEF_00032_matInfNorm
      rw [dif_pos hne, dif_pos hne, Finset.sup'_lt_iff]
      intro i _
      have hi1 := (abs_lt.mp (hri i)).1
      have hi2 := Finset.le_sup' (fun r => ∑ j : Fin n, |A y r j|) (Finset.mem_univ i)
      linarith
    constructor <;> linarith

lemma continuousOnN_abs_leibnizDet {n : ℕ} {U : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → TINT_DEF_00032_MatrixRn n}
    (hA : ∀ i j : Fin n, TINT_DEF_00033_IsContinuousOnN U (fun x => A x i j)) :
    TINT_DEF_00033_IsContinuousOnN U (fun x => |TINT_DEF_00032_leibnizDet (A x)|) := by
  refine continuousOnN_abs ?_
  unfold TINT_DEF_00032_leibnizDet
  refine continuousOnN_sum Finset.univ _ fun σ _ => ?_
  refine continuousOnN_mul (fun _ _ _ hε => ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩) ?_
  exact continuousOnN_prod Finset.univ _ fun i _ => hA i (σ i)

/-- Toda función continua en un abierto `U` extendida por `0` fuera de `U` es Borel-medible. -/
private lemma borelMeasurable_of_continuousOnN {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) {g : (Fin n → ℝ) → ℝ}
    (hg : TINT_DEF_00033_IsContinuousOnN U g) (hg0 : ∀ x ∈ U, 0 ≤ g x) :
    TINT_DEF_00023_NNMeasurable (TINT_DEF_00019_borelSigma n)
      (fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator U x) := by
  intro a
  by_cases ha : a < 0
  · have heq : { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a <
        (ofReal (g x) * TINT_DEF_00024_nnIndicator U x).toExtReal } = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_cases hx : x ∈ U
      · rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, ofReal_of_nonneg (hg0 x hx)]
        change a < g x
        exact lt_of_lt_of_le ha (hg0 x hx)
      · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        exact ha
    rw [heq]; exact (TINT_DEF_00019_borelSigma n).univ_mem
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    have hopen : TINT_DEF_00018_IsOpenN { x : Fin n → ℝ | x ∈ U ∧ a < g x } := by
      rintro x ⟨hxU, hax⟩
      obtain ⟨r₁, hr₁, hball₁⟩ := hU x hxU
      obtain ⟨r₂, hr₂, hball₂⟩ := hg x hxU (g x - a) (by linarith)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy => ?_⟩
      have hyU : y ∈ U := hball₁ fun i => lt_of_lt_of_le (hy i) (min_le_left _ _)
      have hdiff := hball₂ y hyU fun i => lt_of_lt_of_le (hy i) (min_le_right _ _)
      exact ⟨hyU, by linarith [(abs_lt.mp hdiff).1]⟩
    have heq : { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a <
        (ofReal (g x) * TINT_DEF_00024_nnIndicator U x).toExtReal } =
        { x : Fin n → ℝ | x ∈ U ∧ a < g x } := by
      ext x
      simp only [Set.mem_setOf_eq]
      by_cases hx : x ∈ U
      · rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, ofReal_of_nonneg (hg0 x hx)]
        exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
      · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
        simp only [hx, false_and, iff_false]
        intro hlt
        exact not_lt.mpr ha0 hlt
    rw [heq]
    exact TINT_DEF_00019_open_mem_borel hopen

/-! ### `TINT-LEM-00010` (§7.6.2, `choice-use: AC_omega`): Diferencial `C¹`, regla de la cadena, Lipschitz, Lusin `N` y distorsión cúbica -/

/-- `TINT-LEM-00010` (Parte 1, en ZF sin elección): Toda `Φ ∈ C¹(U; ℝⁿ)` es Fréchet-diferenciable
con `DΦ(x₀) = J_Φ(x₀)` y continua en `U`; regla de la cadena y diferencial de la inversa para
`C¹`-difeomorfismos. -/
theorem TINT_LEM_00010_frechet_and_chain {n : ℕ} :
    (∀ (U : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → (Fin n → ℝ)),
      TINT_DEF_00033_IsC1On U Φ →
      (∀ x₀ ∈ U, TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ (TINT_DEF_00033_jacobianMat Φ x₀)) ∧
      (∀ W : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN W →
        TINT_DEF_00018_IsOpenN (U ∩ Φ ⁻¹' W))) ∧
    (∀ (U V : Set (Fin n → ℝ)) (Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ))
      (x₀ : Fin n → ℝ) (A B : TINT_DEF_00032_MatrixRn n),
      (∀ x ∈ U, Φ x ∈ V) →
      TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ A →
      TINT_DEF_00033_HasFrechetDerivAtN V Ψ (Φ x₀) B →
      TINT_DEF_00033_HasFrechetDerivAtN U (fun x => Ψ (Φ x)) x₀ (TINT_DEF_00032_matMul B A)) ∧
    (∀ (U V : Set (Fin n → ℝ)) (Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)),
      TINT_DEF_00033_IsC1Diffeo U V Φ Ψ →
      ∀ x ∈ U,
        TINT_DEF_00032_matMul (TINT_DEF_00033_jacobianMat Ψ (Φ x))
          (TINT_DEF_00033_jacobianMat Φ x) = TINT_DEF_00032_matId n ∧
        TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x) ≠ 0 ∧
        TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Ψ (Φ x)) =
          (TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x))⁻¹) := by
  have hc1_frechet : ∀ (U : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → (Fin n → ℝ)),
      TINT_DEF_00033_IsC1On U Φ →
      ∀ x₀ ∈ U, TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ (TINT_DEF_00033_jacobianMat Φ x₀) := by
    intro U Φ ⟨hUopen, hpart, hcont⟩ x₀ hx₀ ε hε
    obtain ⟨r₀, hr₀, hball₀⟩ := hUopen x₀ hx₀
    by_cases hn : n = 0
    · subst hn
      refine ⟨r₀, hr₀, hball₀, fun h _ => ?_⟩
      simp [TINT_DEF_00032_vecInfNorm]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      classical
      have hdel : ∀ p : Fin n × Fin n, ∃ δ : ℝ, 0 < δ ∧
          ∀ z ∈ U, (∀ k, |z k - x₀ k| < δ) →
            |TINT_DEF_00033_partialDeriv Φ z p.1 p.2 - TINT_DEF_00033_partialDeriv Φ x₀ p.1 p.2| <
              ε / (n : ℝ) :=
        fun p => hcont p.1 p.2 x₀ hx₀ (ε / (n : ℝ)) (div_pos hε hnpos)
      have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
        ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, Nat.pos_of_ne_zero hn⟩), Finset.mem_univ _⟩
      let δ₁ := Finset.univ.inf' hne (fun p => (hdel p).choose)
      have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun p _ => (hdel p).choose_spec.1
      let δ := min r₀ δ₁
      have hδ : 0 < δ := lt_min hr₀ hδ₁
      refine ⟨δ, hδ, fun y hy => hball₀ (fun k => lt_of_lt_of_le (hy k) (min_le_left _ _)), fun h hh => ?_⟩
      -- Camino poligonal por ejes `v(m)` (`0 ≤ m ≤ n`)
      let v : ℕ → Fin n → ℝ := fun m k => x₀ k + if k.val < m then h k else 0
      have hv_ball : ∀ (m : ℕ) (k : Fin n), |v m k - x₀ k| < δ := fun m k => by
        dsimp only [v]
        split_ifs <;> simp [hh k, hδ]
      have hv0 : v 0 = x₀ := by ext k; simp [v]
      have hvn : v n = fun k => x₀ k + h k := by ext k; simp [v, k.isLt]
      -- Estimación coordenada a coordenada usando el TVM de Lagrange en cada segmento
      refine vecInfNorm_le _ (mul_nonneg (le_of_lt hε) (vecInfNorm_nonneg h)) fun i => ?_
      have hstep : ∀ j : Fin n,
          ∃ ξ : Fin n → ℝ, (∀ k, |ξ k - x₀ k| < δ) ∧
            Φ (v (j.val + 1)) i - Φ (v j.val) i = TINT_DEF_00033_partialDeriv Φ ξ i j * h j := by
        intro j
        have hpath : ∀ t : ℝ, (fun k => v j.val k + t * TINT_DEF_00032_stdBasis j k) =
            fun k => if k = j then x₀ j + t else v j.val k := fun t => by
          ext k
          dsimp only [v, TINT_DEF_00032_stdBasis]
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        have hvsucc : v (j.val + 1) = fun k => v j.val k + h j * TINT_DEF_00032_stdBasis j k := by
          rw [hpath]
          ext k
          dsimp only [v]
          by_cases hkj : k = j
          · subst hkj; simp
          · have hiff : k.val < j.val + 1 ↔ k.val < j.val := by
              constructor
              · intro hk; have : k.val ≠ j.val := fun heq => hkj (Fin.ext heq); omega
              · intro hk; omega
            simp [hkj, hiff]
        let g : ℝ → ℝ := fun t => Φ (fun k => v j.val k + t * TINT_DEF_00032_stdBasis j k) i
        have hg0 : g 0 = Φ (v j.val) i := by simp [g]
        have hgh : g (h j) = Φ (v (j.val + 1)) i := by rw [hvsucc]
        have hg_deriv : ∀ t : ℝ, |t| < δ →
            HasDerivAt g (TINT_DEF_00033_partialDeriv Φ (fun k => v j.val k + t * TINT_DEF_00032_stdBasis j k) i j) t := by
          intro t ht
          let pt : Fin n → ℝ := fun k => v j.val k + t * TINT_DEF_00032_stdBasis j k
          have hptU : pt ∈ U := hball₀ fun k => by
            have heq := congrFun (hpath t) k
            change |v j.val k + t * TINT_DEF_00032_stdBasis j k - x₀ k| < r₀
            rw [heq]
            by_cases hkj : k = j
            · subst hkj; simp only [ite_true, add_sub_cancel_left]; exact lt_of_lt_of_le ht (min_le_left _ _)
            · rw [if_neg hkj]; exact lt_of_lt_of_le (hv_ball j.val k) (min_le_left _ _)
          have hpd := hpart pt hptU i j
          have hshift : (fun s : ℝ => g (t + s)) =
              fun s => Φ (fun k => pt k + s * TINT_DEF_00032_stdBasis j k) i := by
            funext s; simp only [g, pt]; congr 1; funext k; ring
          have h1 : HasDerivAt (fun s => g (t + s)) (TINT_DEF_00033_partialDeriv Φ pt i j) 0 := by
            rw [hshift]; exact hpd
          have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := by
            simpa using (hasDerivAt_id t).sub_const t
          have h2 : HasDerivAt ((fun s => g (t + s)) ∘ (fun s => s - t)) (TINT_DEF_00033_partialDeriv Φ pt i j * 1) t := by
            have h1' : HasDerivAt (fun s => g (t + s)) (TINT_DEF_00033_partialDeriv Φ pt i j) ((fun s => s - t) t) := by
              simpa only [sub_self] using h1
            exact HasDerivAt.comp (h₂ := fun s => g (t + s)) (h := fun s => s - t) t h1' hsub
          simpa [Function.comp_def, add_sub_cancel] using h2
        by_cases hhj : h j = 0
        · refine ⟨x₀, fun k => by simp [hδ], ?_⟩
          rw [hhj, mul_zero, ← hgh, ← hg0, hhj, sub_self]
        · rcases lt_or_gt_of_ne hhj with hneg | hpos
          · have hcont_g : ContinuousOn g (Set.Icc (h j) 0) := fun t ht =>
              (hg_deriv t (by
                rw [abs_lt]
                exact ⟨lt_of_lt_of_le (abs_lt.mp (hh j)).1 ht.1, lt_of_le_of_lt ht.2 hδ⟩)).continuousAt.continuousWithinAt
            have hdiff_g : ∀ t ∈ Set.Ioo (h j) 0,
                HasDerivAt g (TINT_DEF_00033_partialDeriv Φ (fun k => v j.val k + t * TINT_DEF_00032_stdBasis j k) i j) t :=
              fun t ht => hg_deriv t (by
                rw [abs_lt]
                exact ⟨lt_trans (abs_lt.mp (hh j)).1 ht.1, lt_trans ht.2 hδ⟩)
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hneg hcont_g hdiff_g
            refine ⟨fun k => v j.val k + c * TINT_DEF_00032_stdBasis j k, fun k => ?_, ?_⟩
            · dsimp only
              rw [congrFun (hpath c) k]
              by_cases hkj : k = j
              · subst hkj; simp only [ite_true, add_sub_cancel_left]
                rw [abs_lt]
                exact ⟨lt_trans (abs_lt.mp (hh k)).1 hc.1, lt_trans hc.2 hδ⟩
              · rw [if_neg hkj]; exact hv_ball j.val k
            · rw [← hgh, ← hg0]
              have hnz : (0 : ℝ) - h j ≠ 0 := by linarith
              have := (eq_div_iff hnz).mp hslope
              linarith
          · have hcont_g : ContinuousOn g (Set.Icc 0 (h j)) := fun t ht =>
              (hg_deriv t (by
                rw [abs_lt]
                exact ⟨by linarith [ht.1, hδ], lt_of_le_of_lt ht.2 (abs_lt.mp (hh j)).2⟩)).continuousAt.continuousWithinAt
            have hdiff_g : ∀ t ∈ Set.Ioo 0 (h j),
                HasDerivAt g (TINT_DEF_00033_partialDeriv Φ (fun k => v j.val k + t * TINT_DEF_00032_stdBasis j k) i j) t :=
              fun t ht => hg_deriv t (by
                rw [abs_lt]
                exact ⟨by linarith [ht.1, hδ], lt_trans ht.2 (abs_lt.mp (hh j)).2⟩)
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hpos hcont_g hdiff_g
            refine ⟨fun k => v j.val k + c * TINT_DEF_00032_stdBasis j k, fun k => ?_, ?_⟩
            · dsimp only
              rw [congrFun (hpath c) k]
              by_cases hkj : k = j
              · subst hkj; simp only [ite_true, add_sub_cancel_left]
                rw [abs_lt]
                exact ⟨by linarith [hc.1, hδ], lt_trans hc.2 (by linarith [(abs_lt.mp (hh k)).2])⟩
              · rw [if_neg hkj]; exact hv_ball j.val k
            · rw [← hgh, ← hg0]
              have hnz : h j - 0 ≠ 0 := by linarith
              have := (eq_div_iff hnz).mp hslope
              linarith
      have hteles : Φ (fun k => x₀ k + h k) i - Φ x₀ i =
          ∑ j : Fin n, (Φ (v (j.val + 1)) i - Φ (v j.val) i) := by
        rw [← hvn, ← hv0]
        have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Φ (v (k + 1)) i - Φ (v k) i) =
            Φ (v m) i - Φ (v 0) i := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [← hsum n, Fin.sum_univ_eq_sum_range (fun k => Φ (v (k + 1)) i - Φ (v k) i) n]
      let ξ : Fin n → Fin n → ℝ := fun j => (hstep j).choose
      have hξ_ball : ∀ j k, |ξ j k - x₀ k| < δ := fun j => (hstep j).choose_spec.1
      have hξ_eq : ∀ j, Φ (v (j.val + 1)) i - Φ (v j.val) i =
          TINT_DEF_00033_partialDeriv Φ (ξ j) i j * h j := fun j => (hstep j).choose_spec.2
      rw [hteles]
      simp_rw [hξ_eq]
      have hdiff_sum : (∑ j : Fin n, TINT_DEF_00033_partialDeriv Φ (ξ j) i j * h j) -
          TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ x₀) h i =
          ∑ j : Fin n, (TINT_DEF_00033_partialDeriv Φ (ξ j) i j -
            TINT_DEF_00033_partialDeriv Φ x₀ i j) * h j := by
        simp only [TINT_DEF_00032_matApply, TINT_DEF_00033_jacobianMat, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff_sum]
      calc |∑ j : Fin n, (TINT_DEF_00033_partialDeriv Φ (ξ j) i j -
              TINT_DEF_00033_partialDeriv Φ x₀ i j) * h j|
          ≤ ∑ j : Fin n, |(TINT_DEF_00033_partialDeriv Φ (ξ j) i j -
              TINT_DEF_00033_partialDeriv Φ x₀ i j) * h j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |TINT_DEF_00033_partialDeriv Φ (ξ j) i j -
              TINT_DEF_00033_partialDeriv Φ x₀ i j| * |h j| := by simp_rw [abs_mul]
        _ ≤ ∑ _j : Fin n, (ε / (n : ℝ)) * TINT_DEF_00032_vecInfNorm h := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hξU : ξ j ∈ U := hball₀ fun k => lt_of_lt_of_le (hξ_ball j k) (min_le_left _ _)
            have hpd := (hdel (i, j)).choose_spec.2 (ξ j) hξU fun k =>
              lt_of_lt_of_le (hξ_ball j k)
                (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ (i, j))))
            exact mul_le_mul (le_of_lt hpd) (abs_le_vecInfNorm h j) (abs_nonneg _) (by positivity)
        _ = ε * TINT_DEF_00032_vecInfNorm h := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hnpos]
  have hfrechet_cont : ∀ (U : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
      (x₀ : Fin n → ℝ) (A : TINT_DEF_00032_MatrixRn n),
      TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ A →
      ∀ r > 0, ∃ δ > 0, (∀ y, (∀ i, |y i - x₀ i| < δ) → y ∈ U) ∧
        ∀ y, (∀ i, |y i - x₀ i| < δ) → ∀ i, |Φ y i - Φ x₀ i| < r := by
    intro U Φ x₀ A hF r hr
    obtain ⟨δ₁, hδ₁, hball₁, hrem⟩ := hF 1 zero_lt_one
    let M := TINT_DEF_00032_matInfNorm A + 1
    have hM : 0 < M := by dsimp only [M]; linarith [matInfNorm_nonneg A]
    let δ := min δ₁ (r / (M + 1))
    have hδ : 0 < δ := lt_min hδ₁ (div_pos hr (by linarith))
    refine ⟨δ, hδ, fun y hy => hball₁ y fun i => lt_of_lt_of_le (hy i) (min_le_left _ _), fun y hy i => ?_⟩
    let h : Fin n → ℝ := fun k => y k - x₀ k
    have hh : ∀ k, |h k| < δ₁ := fun k => lt_of_lt_of_le (hy k) (min_le_left _ _)
    have hx₀h : (fun k => x₀ k + h k) = y := funext fun k => by dsimp [h]; ring
    have h1 := le_trans (abs_le_vecInfNorm _ i) (hrem h hh)
    rw [hx₀h, one_mul] at h1
    have h2 := le_trans (abs_le_vecInfNorm _ i) (TINT_LEM_00009_norm_and_continuity.1 A h)
    have htri : |Φ y i - Φ x₀ i| ≤
        |Φ y i - Φ x₀ i - TINT_DEF_00032_matApply A h i| + |TINT_DEF_00032_matApply A h i| := by
      simpa [sub_add_cancel] using abs_add_le (Φ y i - Φ x₀ i - TINT_DEF_00032_matApply A h i)
        (TINT_DEF_00032_matApply A h i)
    have hnh : TINT_DEF_00032_vecInfNorm h ≤ δ :=
      vecInfNorm_le _ (le_of_lt hδ) fun k => le_of_lt (hy k)
    have hMδ : M * δ < r := by
      have hle : δ ≤ r / (M + 1) := min_le_right _ _
      have hmul : M * δ ≤ M * (r / (M + 1)) := mul_le_mul_of_nonneg_left hle (le_of_lt hM)
      have hlt : M * (r / (M + 1)) < r := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < M + 1)]
        nlinarith
      exact lt_of_le_of_lt hmul hlt
    have hleM : |Φ y i - Φ x₀ i| ≤ M * TINT_DEF_00032_vecInfNorm h := by
      dsimp only [M]; linarith
    exact lt_of_le_of_lt (le_trans hleM (mul_le_mul_of_nonneg_left hnh (le_of_lt hM))) hMδ
  have hchain : ∀ (U V : Set (Fin n → ℝ)) (Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ))
      (x₀ : Fin n → ℝ) (A B : TINT_DEF_00032_MatrixRn n),
      (∀ x ∈ U, Φ x ∈ V) →
      TINT_DEF_00033_HasFrechetDerivAtN U Φ x₀ A →
      TINT_DEF_00033_HasFrechetDerivAtN V Ψ (Φ x₀) B →
      TINT_DEF_00033_HasFrechetDerivAtN U (fun x => Ψ (Φ x)) x₀ (TINT_DEF_00032_matMul B A) := by
    intro U V Φ Ψ x₀ A B _ hΦ hΨ ε hε
    let η := ε / (2 * (TINT_DEF_00032_matInfNorm A + 1))
    have hA1 : 0 < TINT_DEF_00032_matInfNorm A + 1 := by linarith [matInfNorm_nonneg A]
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨ρ, hρ, _, hΨest⟩ := hΨ η hη
    let η' := min 1 (ε / (2 * (TINT_DEF_00032_matInfNorm B + 1)))
    have hB1 : 0 < TINT_DEF_00032_matInfNorm B + 1 := by linarith [matInfNorm_nonneg B]
    have hη' : 0 < η' := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨δ₁, hδ₁, hball₁, hΦest⟩ := hΦ η' hη'
    obtain ⟨δ₂, hδ₂, _, hΦcont⟩ := hfrechet_cont U Φ x₀ A hΦ ρ hρ
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨δ, hδ, fun y hy => hball₁ y fun i => lt_of_lt_of_le (hy i) (min_le_left _ _), fun h hh => ?_⟩
    let k : Fin n → ℝ := fun i => Φ (fun j => x₀ j + h j) i - Φ x₀ i
    have hk_lt : ∀ i, |k i| < ρ := hΦcont (fun j => x₀ j + h j) fun j => by
      simpa [add_sub_cancel_left] using lt_of_lt_of_le (hh j) (min_le_right _ _)
    have hΦk : (fun j => Φ x₀ j + k j) = Φ (fun j => x₀ j + h j) := funext fun j => by dsimp [k]; ring
    have hΨk := hΨest k hk_lt
    rw [hΦk] at hΨk
    have hΦh := hΦest h fun j => lt_of_lt_of_le (hh j) (min_le_left _ _)
    have hknorm : TINT_DEF_00032_vecInfNorm k ≤
        (TINT_DEF_00032_matInfNorm A + 1) * TINT_DEF_00032_vecInfNorm h := by
      refine vecInfNorm_le _ (mul_nonneg (le_of_lt hA1) (vecInfNorm_nonneg h)) fun i => ?_
      have htri : |k i| ≤ |k i - TINT_DEF_00032_matApply A h i| + |TINT_DEF_00032_matApply A h i| := by
        simpa [sub_add_cancel] using abs_add_le (k i - TINT_DEF_00032_matApply A h i)
          (TINT_DEF_00032_matApply A h i)
      have h1 := le_trans (abs_le_vecInfNorm _ i) hΦh
      have h2 := le_trans (abs_le_vecInfNorm _ i) (TINT_LEM_00009_norm_and_continuity.1 A h)
      have hη'1 : η' ≤ 1 := min_le_left _ _
      nlinarith [vecInfNorm_nonneg h]
    refine vecInfNorm_le _ (mul_nonneg (le_of_lt hε) (vecInfNorm_nonneg h)) fun i => ?_
    have hsplit : Ψ (Φ (fun j => x₀ j + h j)) i - Ψ (Φ x₀) i -
        TINT_DEF_00032_matApply (TINT_DEF_00032_matMul B A) h i =
        (Ψ (Φ (fun j => x₀ j + h j)) i - Ψ (Φ x₀) i - TINT_DEF_00032_matApply B k i) +
        TINT_DEF_00032_matApply B (fun j => k j - TINT_DEF_00032_matApply A h j) i := by
      rw [matApply_matMul]
      have hsub := congrFun (matApply_sub B k (TINT_DEF_00032_matApply A h)) i
      linarith
    rw [hsplit]
    have htri := abs_add_le
      (Ψ (Φ (fun j => x₀ j + h j)) i - Ψ (Φ x₀) i - TINT_DEF_00032_matApply B k i)
      (TINT_DEF_00032_matApply B (fun j => k j - TINT_DEF_00032_matApply A h j) i)
    have hterm1 : |Ψ (Φ (fun j => x₀ j + h j)) i - Ψ (Φ x₀) i - TINT_DEF_00032_matApply B k i| ≤
        (ε / 2) * TINT_DEF_00032_vecInfNorm h := by
      have h1 := le_trans (abs_le_vecInfNorm _ i) hΨk
      have h2 : η * TINT_DEF_00032_vecInfNorm k ≤
          η * ((TINT_DEF_00032_matInfNorm A + 1) * TINT_DEF_00032_vecInfNorm h) :=
        mul_le_mul_of_nonneg_left hknorm (le_of_lt hη)
      have h3 : η * ((TINT_DEF_00032_matInfNorm A + 1) * TINT_DEF_00032_vecInfNorm h) =
          (ε / 2) * TINT_DEF_00032_vecInfNorm h := by
        dsimp only [η]; field_simp [ne_of_gt hA1]
      linarith
    have hterm2 : |TINT_DEF_00032_matApply B (fun j => k j - TINT_DEF_00032_matApply A h j) i| ≤
        (ε / 2) * TINT_DEF_00032_vecInfNorm h := by
      have h1 := le_trans (abs_le_vecInfNorm _ i)
        (TINT_LEM_00009_norm_and_continuity.1 B (fun j => k j - TINT_DEF_00032_matApply A h j))
      have h2 := mul_le_mul_of_nonneg_left hΦh (matInfNorm_nonneg B)
      have hη'2 : η' ≤ ε / (2 * (TINT_DEF_00032_matInfNorm B + 1)) := min_le_right _ _
      have h3 : TINT_DEF_00032_matInfNorm B * η' ≤ ε / 2 := by
        have hle1 : TINT_DEF_00032_matInfNorm B * η' ≤
            TINT_DEF_00032_matInfNorm B * (ε / (2 * (TINT_DEF_00032_matInfNorm B + 1))) :=
          mul_le_mul_of_nonneg_left hη'2 (matInfNorm_nonneg B)
        have hle2 : TINT_DEF_00032_matInfNorm B * (ε / (2 * (TINT_DEF_00032_matInfNorm B + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 2 * (TINT_DEF_00032_matInfNorm B + 1))]
          nlinarith [matInfNorm_nonneg B]
        exact le_trans hle1 hle2
      have h4 : TINT_DEF_00032_matInfNorm B * (η' * TINT_DEF_00032_vecInfNorm h) ≤
          (ε / 2) * TINT_DEF_00032_vecInfNorm h := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 (vecInfNorm_nonneg h)
      exact le_trans h1 (le_trans h2 h4)
    linarith
  refine ⟨?_, hchain, ?_⟩
  · intro U Φ hC1
    refine ⟨hc1_frechet U Φ hC1, fun W hW x₀ ⟨hx₀U, hx₀W⟩ => ?_⟩
    obtain ⟨r, hr, hballW⟩ := hW (Φ x₀) hx₀W
    obtain ⟨δ, hδ, hballU, hΦball⟩ := hfrechet_cont U Φ x₀ _ (hc1_frechet U Φ hC1 x₀ hx₀U) r hr
    exact ⟨δ, hδ, fun y hy => ⟨hballU y hy, hballW (hΦball y hy)⟩⟩
  · intro U V Φ Ψ hD x hxU
    have hFΦ := hc1_frechet U Φ hD.c1_fwd x hxU
    have hFΨ := hc1_frechet V Ψ hD.c1_inv (Φ x) (hD.mapsTo x hxU)
    have hcomp := hchain U V Φ Ψ x _ _ hD.mapsTo hFΦ hFΨ
    have hid : TINT_DEF_00033_HasFrechetDerivAtN U (fun z => Ψ (Φ z)) x (TINT_DEF_00032_matId n) := by
      intro ε hε
      obtain ⟨r, hr, hballU⟩ := hD.openU x hxU
      refine ⟨r, hr, hballU, fun h hh => ?_⟩
      have hxhU : (fun k => x k + h k) ∈ U := hballU fun k => by simpa [add_sub_cancel_left] using hh k
      dsimp only
      rw [hD.left_inv _ hxhU, hD.left_inv _ hxU, matApply_matId]
      have h0 : (fun i => x i + h i - x i - h i) = fun _ => 0 := funext fun _ => by ring
      rw [h0]
      have hnorm0 : TINT_DEF_00032_vecInfNorm (fun _ : Fin n => (0 : ℝ)) = 0 :=
        le_antisymm (vecInfNorm_le _ (le_refl 0) fun _ => by simp) (vecInfNorm_nonneg _)
      rw [hnorm0]; exact mul_nonneg (le_of_lt hε) (vecInfNorm_nonneg h)
    have hmulId : TINT_DEF_00032_matMul (TINT_DEF_00033_jacobianMat Ψ (Φ x))
        (TINT_DEF_00033_jacobianMat Φ x) = TINT_DEF_00032_matId n :=
      frechet_unique hcomp hid
    have hdetmul := congrArg TINT_DEF_00032_leibnizDet hmulId
    rw [TINT_LEM_00009_det_mul_transpose_orth.1, leibnizDet_matId] at hdetmul
    have hdetne : TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hdetmul
    have hdetinv : TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Ψ (Φ x)) =
        (TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x))⁻¹ :=
      eq_inv_of_mul_eq_one_left hdetmul
    exact ⟨hmulId, hdetne, hdetinv⟩

/-- `TINT-LEM-00010` (Parte 2, en ZF sin elección): Cota Lipschitz aguda `L_Q = sup_Q ‖J_Φ‖_∞`
sobre toda caja cerrada acotada `Q ⊂ U` mediante el segmento `γ_i(t) = Φ_i(y + t(x - y))`. -/
theorem TINT_LEM_00010_lipschitz_on_box {n : ℕ} {U : Set (Fin n → ℝ)}
    {Φ : (Fin n → ℝ) → (Fin n → ℝ)} (hC1 : TINT_DEF_00033_IsC1On U Φ)
    (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (hQ : TINT_DEF_00018_closedBox a b ⊆ U) :
    let Q := TINT_DEF_00018_closedBox a b
    let L := sSup ((fun z => TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Φ z)) '' Q)
    BddAbove ((fun z => TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Φ z)) '' Q) ∧
    0 ≤ L ∧
    ∀ x ∈ Q, ∀ y ∈ Q,
      TINT_DEF_00032_vecInfNorm (fun i => Φ x i - Φ y i) ≤
        L * TINT_DEF_00032_vecInfNorm (fun i => x i - y i) := by
  intro Q L
  have hQ_comp : TINT_DEF_00018_IsCompactN Q := TINT_THM_00023_heine_borel_box a b hab
  have hnorm_cont : TINT_DEF_00033_IsContinuousOnN U
      (fun z => TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Φ z)) :=
    continuousOnN_matInfNorm hC1.2.2
  obtain ⟨M, _, hM⟩ := continuousOnN_bddAbove_of_compact hnorm_cont hQ_comp hQ
  have hbdd : BddAbove ((fun z => TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Φ z)) '' Q) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact le_trans (le_abs_self _) (hM z hz)
  have hQne : Q.Nonempty := ⟨a, fun i => ⟨le_refl (a i), hab i⟩⟩
  have hL_nonneg : 0 ≤ L := by
    obtain ⟨z₀, hz₀⟩ := hQne
    exact le_trans (matInfNorm_nonneg _) (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
  refine ⟨hbdd, hL_nonneg, fun x hx y hy => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have h0 : (fun i : Fin n => Φ x i - Φ x i) = fun _ => 0 := funext fun _ => sub_self _
    rw [h0]
    have hn0 : TINT_DEF_00032_vecInfNorm (fun _ : Fin n => (0 : ℝ)) = 0 :=
      le_antisymm (vecInfNorm_le _ (le_refl 0) fun _ => by simp) (vecInfNorm_nonneg _)
    rw [hn0]; exact mul_nonneg hL_nonneg (vecInfNorm_nonneg _)
  · let v : Fin n → ℝ := fun k => x k - y k
    have hv_pos : 0 < TINT_DEF_00032_vecInfNorm v := by
      have hex : ∃ k, v k ≠ 0 := by
        by_contra h; push Not at h
        exact hxy (funext fun k => sub_eq_zero.mp (h k))
      obtain ⟨k, hk⟩ := hex
      exact lt_of_lt_of_le (abs_pos.mpr hk) (abs_le_vecInfNorm v k)
    have hsegQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun k => y k + t * v k) ∈ Q := fun t ht k => by
      have hxk := hx k; have hyk := hy k
      dsimp only [v]
      constructor <;> nlinarith [ht.1, ht.2]
    refine vecInfNorm_le _ (mul_nonneg hL_nonneg (vecInfNorm_nonneg v)) fun i => ?_
    let γ : ℝ → ℝ := fun t => Φ (fun k => y k + t * v k) i
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt γ (TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ (fun k => y k + t * v k)) v i) t := by
      intro t ht
      let z : Fin n → ℝ := fun k => y k + t * v k
      have hzU : z ∈ U := hQ (hsegQ t ht)
      have hFz := (TINT_LEM_00010_frechet_and_chain.1 U Φ hC1).1 z hzU
      rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      obtain ⟨δ, hδ, _, hrem⟩ := hFz (η / (2 * TINT_DEF_00032_vecInfNorm v)) (by positivity)
      refine ⟨δ / TINT_DEF_00032_vecInfNorm v, div_pos hδ hv_pos, fun s hsnz hs => ?_⟩
      simp only [Real.dist_eq, sub_zero] at hs ⊢
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hsnz
      let h : Fin n → ℝ := fun k => s * v k
      have hh : ∀ k, |h k| < δ := fun k => by
        dsimp only [h]
        rw [abs_mul]
        calc |s| * |v k| ≤ |s| * TINT_DEF_00032_vecInfNorm v :=
              mul_le_mul_of_nonneg_left (abs_le_vecInfNorm v k) (abs_nonneg s)
          _ < (δ / TINT_DEF_00032_vecInfNorm v) * TINT_DEF_00032_vecInfNorm v :=
              mul_lt_mul_of_pos_right hs hv_pos
          _ = δ := div_mul_cancel₀ δ (ne_of_gt hv_pos)
      have hnormh : TINT_DEF_00032_vecInfNorm h = |s| * TINT_DEF_00032_vecInfNorm v := by
        refine le_antisymm (vecInfNorm_le _ (mul_nonneg (abs_nonneg s) (vecInfNorm_nonneg v)) fun k => ?_) ?_
        · rw [show |h k| = |s| * |v k| from abs_mul s (v k)]
          exact mul_le_mul_of_nonneg_left (abs_le_vecInfNorm v k) (abs_nonneg s)
        · by_cases hs0 : s = 0
          · exact False.elim (hsnz hs0)
          · have h1 : TINT_DEF_00032_vecInfNorm v ≤ |s|⁻¹ * TINT_DEF_00032_vecInfNorm h := by
              refine vecInfNorm_le _ (mul_nonneg (inv_nonneg.mpr (abs_nonneg s)) (vecInfNorm_nonneg h)) fun k => ?_
              have hk := abs_le_vecInfNorm h k
              rw [show |h k| = |s| * |v k| from abs_mul s (v k)] at hk
              have := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (abs_nonneg s))
              rwa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs0), one_mul] at this
            have := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
            rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hs0), one_mul] at this
      have hest := le_trans (abs_le_vecInfNorm _ i) (hrem h hh)
      rw [hnormh] at hest
      have hA_smul : TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ z) h i =
          s * TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ z) v i := by
        simp only [TINT_DEF_00032_matApply, h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hzh : (fun k => z k + h k) = fun k => y k + (t + s) * v k := funext fun k => by
        dsimp only [z, h]; ring
      rw [hzh, hA_smul] at hest
      have hquot : s⁻¹ * (γ (t + s) - γ t) - TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ z) v i =
          s⁻¹ * (γ (t + s) - γ t - s * TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ z) v i) := by
        field_simp [hsnz]
      change |s⁻¹ * (γ (t + s) - γ t) - TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ z) v i| < η
      rw [hquot, abs_mul, abs_inv]
      have hspos : 0 < |s| := abs_pos.mpr hsnz
      have hbound : |s|⁻¹ * |γ (t + s) - γ t - s * TINT_DEF_00032_matApply (TINT_DEF_00033_jacobianMat Φ z) v i| ≤
          |s|⁻¹ * (η / (2 * TINT_DEF_00032_vecInfNorm v) * (|s| * TINT_DEF_00032_vecInfNorm v)) :=
        mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr (le_of_lt hspos))
      have hsimp : |s|⁻¹ * (η / (2 * TINT_DEF_00032_vecInfNorm v) * (|s| * TINT_DEF_00032_vecInfNorm v)) = η / 2 := by
        field_simp [ne_of_gt hspos, ne_of_gt hv_pos]
      linarith
    have hcont_γ : ContinuousOn γ (Set.Icc 0 1) :=
      fun t ht => (hγ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope γ _ zero_lt_one hcont_γ
      (fun t ht => hγ_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hγ1 : γ 1 = Φ x i := by
      simp only [γ, one_mul, v]
      congr 1; funext k; ring
    have hγ0 : γ 0 = Φ y i := by simp [γ]
    rw [hγ1, hγ0, sub_zero, div_one] at hslope
    rw [← hslope]
    have h1 := le_trans (abs_le_vecInfNorm _ i)
      (TINT_LEM_00009_norm_and_continuity.1 (TINT_DEF_00033_jacobianMat Φ (fun k => y k + θ * v k)) v)
    have h2 : TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Φ (fun k => y k + θ * v k)) ≤ L :=
      le_csSup hbdd ⟨fun k => y k + θ * v k, hsegQ θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩, rfl⟩
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (vecInfNorm_nonneg v))

/-- Versión exacta para `U` abierto arbitrario (incluyendo `U = ∅`):
`U` es unión de una familia `ℕ → Option ((Fin n → ℝ) × (Fin n → ℝ))` de cajas cerradas contenidas en `U`. -/
private lemma open_eq_countable_optClosedBoxes {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : TINT_DEF_00018_IsOpenN U) :
    ∃ (F : ℕ → Set (Fin n → ℝ)),
      (∀ m, F m = ∅ ∨ ∃ a b : Fin n → ℝ, (∀ i, a i ≤ b i) ∧
        F m = TINT_DEF_00018_closedBox a b ∧ F m ⊆ U) ∧
      U = ⋃ m : ℕ, F m := by
  let S : Set ((Fin n → ℚ) × (Fin n → ℚ)) :=
    { pq | (∀ i, pq.1 i ≤ pq.2 i) ∧
      TINT_DEF_00018_closedBox (fun i => (pq.1 i : ℝ)) (fun i => (pq.2 i : ℝ)) ⊆ U }
  have hScount : S.Countable := Set.to_countable S
  by_cases hSne : S.Nonempty
  · obtain ⟨g, hg_surj⟩ := hScount.exists_eq_range hSne
    let F : ℕ → Set (Fin n → ℝ) := fun m =>
      TINT_DEF_00018_closedBox (fun i => ((g m).1 i : ℝ)) (fun i => ((g m).2 i : ℝ))
    refine ⟨F, fun m => ?_, ?_⟩
    · have hgm : g m ∈ S := by rw [hg_surj]; exact ⟨m, rfl⟩
      right
      exact ⟨fun i => ((g m).1 i : ℝ), fun i => ((g m).2 i : ℝ),
        fun i => Rat.cast_le.mpr (hgm.1 i), rfl, hgm.2⟩
    · ext x
      simp only [Set.mem_iUnion, F]
      constructor
      · intro hxU
        obtain ⟨r, hr, hball⟩ := hU x hxU
        have hex : ∀ i : Fin n, ∃ p q : ℚ, x i - r / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x i ∧
            x i ≤ (q : ℝ) ∧ (q : ℝ) < x i + r / 2 := fun i => by
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith : x i - r / 2 < x i)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x i < x i + r / 2)
          exact ⟨p, q, hp1, le_of_lt hp2, le_of_lt hq1, hq2⟩
        let p : Fin n → ℚ := fun i => (hex i).choose
        let q : Fin n → ℚ := fun i => (hex i).choose_spec.choose
        have hpq : ∀ i, x i - r / 2 < (p i : ℝ) ∧ (p i : ℝ) ≤ x i ∧
            x i ≤ (q i : ℝ) ∧ (q i : ℝ) < x i + r / 2 :=
          fun i => (hex i).choose_spec.choose_spec
        have hmemS : (p, q) ∈ S := by
          refine ⟨fun i => ?_, fun y hy => hball fun i => ?_⟩
          · have h1 := (hpq i).2.1; have h2 := (hpq i).2.2.1
            exact_mod_cast le_trans h1 h2
          · rw [abs_lt]
            constructor <;> linarith [(hy i).1, (hy i).2, (hpq i).1, (hpq i).2.2.2]
        rw [hg_surj] at hmemS
        obtain ⟨m, hm⟩ := hmemS
        refine ⟨m, fun i => ?_⟩
        rw [hm]
        exact ⟨(hpq i).2.1, (hpq i).2.2.1⟩
      · rintro ⟨m, hxm⟩
        have hgm : g m ∈ S := by rw [hg_surj]; exact ⟨m, rfl⟩
        exact hgm.2 hxm
  · refine ⟨fun _ => ∅, fun _ => Or.inl rfl, ?_⟩
    ext x
    simp only [Set.iUnion_empty, Set.mem_empty_iff_false, iff_false]
    intro hxU
    obtain ⟨r, hr, hball⟩ := hU x hxU
    have hex : ∀ i : Fin n, ∃ p q : ℚ, x i - r / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x i ∧
        x i ≤ (q : ℝ) ∧ (q : ℝ) < x i + r / 2 := fun i => by
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith : x i - r / 2 < x i)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x i < x i + r / 2)
      exact ⟨p, q, hp1, le_of_lt hp2, le_of_lt hq1, hq2⟩
    let p : Fin n → ℚ := fun i => (hex i).choose
    let q : Fin n → ℚ := fun i => (hex i).choose_spec.choose
    have hpq := fun i => (hex i).choose_spec.choose_spec
    apply hSne
    refine ⟨(p, q), fun i => by exact_mod_cast le_trans (hpq i).2.1 (hpq i).2.2.1, fun y hy => hball fun i => ?_⟩
    rw [abs_lt]; constructor <;> linarith [(hy i).1, (hy i).2, (hpq i).1, (hpq i).2.2.2]

/-- Subaditividad finita de la medida exterior de Lebesgue `λ_n*`. -/
private lemma lebesgueOuter_finset_biUnion_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (E : ι → Set (Fin n → ℝ)) :
    TINT_PRO_00027_lebesgueOuter n (⋃ j ∈ S, E j) ≤
      ∑ j ∈ S, TINT_PRO_00027_lebesgueOuter n (E j) := by
  classical
  have htwo : ∀ A B : Set (Fin n → ℝ),
      TINT_PRO_00027_lebesgueOuter n (A ∪ B) ≤
        TINT_PRO_00027_lebesgueOuter n A + TINT_PRO_00027_lebesgueOuter n B := by
    intro A B
    let seq : ℕ → Set (Fin n → ℝ) := fun k => match k with | 0 => A | 1 => B | _ => ∅
    have hcov : A ∪ B ⊆ ⋃ k, seq k := by
      rintro x (hx | hx)
      · exact Set.mem_iUnion.mpr ⟨0, hx⟩
      · exact Set.mem_iUnion.mpr ⟨1, hx⟩
    have hser : TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n (seq k)) =
        TINT_PRO_00027_lebesgueOuter n A + TINT_PRO_00027_lebesgueOuter n B := by
      rw [TINT_THM_00022_extSeries_eq_sSup_finset]
      refine le_antisymm (nnSup_le ?_) (le_nnSup ⟨{0, 1}, by simp [seq]⟩)
      rintro _ ⟨T, rfl⟩
      have hsub : T.filter (fun k => k < 2) ⊆ {0, 1} := fun k hk => by
        have := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hsum_eq : ∑ k ∈ T, TINT_PRO_00027_lebesgueOuter n (seq k) =
          ∑ k ∈ T.filter (fun k => k < 2), TINT_PRO_00027_lebesgueOuter n (seq k) := by
        rw [← Finset.sum_filter_add_sum_filter_not T (fun k => k < 2)]
        have hz : ∑ k ∈ T.filter (fun k => ¬ k < 2), TINT_PRO_00027_lebesgueOuter n (seq k) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            match k with
            | 0 | 1 => omega
            | m + 2 => exact (TINT_PRO_00027_lebesgueOuter n).empty
        rw [hz, add_zero]
      rw [hsum_eq]
      calc ∑ k ∈ T.filter (fun k => k < 2), TINT_PRO_00027_lebesgueOuter n (seq k)
          ≤ (∑ k ∈ T.filter (fun k => k < 2), TINT_PRO_00027_lebesgueOuter n (seq k)) +
              ∑ k ∈ {0, 1} \ T.filter (fun k => k < 2), TINT_PRO_00027_lebesgueOuter n (seq k) :=
            le_add_right _ _
        _ = ∑ k ∈ ({0, 1} : Finset ℕ), TINT_PRO_00027_lebesgueOuter n (seq k) := by
            rw [add_comm, Finset.sum_sdiff hsub]
        _ = TINT_PRO_00027_lebesgueOuter n A + TINT_PRO_00027_lebesgueOuter n B := by simp [seq]
    exact le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hcov)
      (hser ▸ (TINT_PRO_00027_lebesgueOuter n).iUnion_le seq)
  refine Finset.induction_on S ?_ ?_
  · simp [(TINT_PRO_00027_lebesgueOuter n).empty]
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (htwo _ _) (add_le_add' (le_refl _) ih)

/-- Margen positivo `ρ > 0` alrededor de un compacto `K ⊆ U` tal que toda bola de radio `ρ`
centrada en `K` queda contenida en `U` (número de Lebesgue por Heine–Borel). -/
private lemma exists_margin_of_compact_subset_open {n : ℕ} {K U : Set (Fin n → ℝ)}
    (hK : TINT_DEF_00018_IsCompactN K) (hU : TINT_DEF_00018_IsOpenN U) (hKU : K ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, ∀ w : Fin n → ℝ, (∀ i, |w i - z i| ≤ ρ) → w ∈ U := by
  classical
  have hrad : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ w : Fin n → ℝ, (∀ i, |w i - z i| < 2 * r) → w ∈ U := by
    intro z hz
    obtain ⟨r, hr, hb⟩ := hU z (hKU hz)
    exact ⟨r / 2, by positivity, fun w hw => hb fun i => by linarith [hw i]⟩
  let rOf : (Fin n → ℝ) → ℝ := fun z => if hz : z ∈ K then (hrad z hz).choose else 1
  have hr_pos : ∀ z ∈ K, 0 < rOf z := fun z hz => by
    simp only [rOf, dif_pos hz]; exact (hrad z hz).choose_spec.1
  have hr_mem : ∀ z ∈ K, ∀ w : Fin n → ℝ, (∀ i, |w i - z i| < 2 * rOf z) → w ∈ U := fun z hz => by
    simp only [rOf, dif_pos hz]; exact (hrad z hz).choose_spec.2
  let ballOf : (Fin n → ℝ) → Set (Fin n → ℝ) := fun z => { w | ∀ i, |w i - z i| < rOf z }
  have hball_open : ∀ z ∈ K, TINT_DEF_00018_IsOpenN (ballOf z) := fun z hz w hw => by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let ρ := Finset.univ.inf' hne (fun i : Fin n => rOf z - |w i - z i|)
      have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i _ => by linarith [hw i]
      refine ⟨ρ, hρ, fun u hu i => ?_⟩
      have hi : ρ ≤ rOf z - |w i - z i| := Finset.inf'_le _ (Finset.mem_univ i)
      have htri : |u i - z i| ≤ |u i - w i| + |w i - z i| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u i - w i) (w i - z i)
      linarith [hu i]
  let 𝒰 : Set (Set (Fin n → ℝ)) := ballOf '' K
  obtain ⟨ℱ, hℱsub, hℱcov⟩ := hK 𝒰 (by rintro _ ⟨z, hz, rfl⟩; exact hball_open z hz)
    (fun z hz => ⟨ballOf z, ⟨z, hz, rfl⟩, fun i => by simp [hr_pos z hz]⟩)
  by_cases hℱe : ℱ.Nonempty
  · let cOf : Set (Fin n → ℝ) → Fin n → ℝ := fun W => if h : W ∈ 𝒰 then h.choose else fun _ => 0
    let ρ := ℱ.inf' hℱe (fun W => rOf (cOf W))
    have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun W hW => by
      have hW𝒰 : W ∈ 𝒰 := hℱsub hW
      dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hr_pos _ hW𝒰.choose_spec.1
    refine ⟨ρ, hρ, fun z hz w hw => ?_⟩
    obtain ⟨W, hWℱ, hzW⟩ := Set.mem_iUnion₂.mp (hℱcov hz)
    have hW𝒰 : W ∈ 𝒰 := hℱsub hWℱ
    have hcK : cOf W ∈ K := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.1
    have hWeq : ballOf (cOf W) = W := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.2
    rw [← hWeq] at hzW
    have hρle : ρ ≤ rOf (cOf W) := Finset.inf'_le _ hWℱ
    refine hr_mem (cOf W) hcK w fun i => ?_
    have htri : |w i - cOf W i| ≤ |w i - z i| + |z i - cOf W i| := by
      simpa [sub_add_sub_cancel] using abs_add_le (w i - z i) (z i - cOf W i)
    linarith [hw i, hzW i]
  · refine ⟨1, zero_lt_one, fun z hz _ _ => ?_⟩
    obtain ⟨W, hW, _⟩ := Set.mem_iUnion₂.mp (hℱcov hz)
    exact False.elim (hℱe ⟨W, hW⟩)

/-- `TINT-LEM-00010` (Parte 3, `choice-use: AC_omega`): Propiedad `N` de Lusin —
toda aplicación `Φ ∈ C¹(U; ℝⁿ)` lleva conjuntos de medida cero contenidos en `U` en conjuntos
Lebesgue-medibles de medida cero. -/
theorem TINT_LEM_00010_lusin_N {n : ℕ} {U : Set (Fin n → ℝ)}
    {Φ : (Fin n → ℝ) → (Fin n → ℝ)} (hC1 : TINT_DEF_00033_IsC1On U Φ)
    (N : Set (Fin n → ℝ)) (hNU : N ⊆ U)
    (hN0 : TINT_PRO_00027_lebesgueOuter n N = 0) :
    Φ '' N ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n (Φ '' N) = 0 := by
  suffices houter0 : TINT_PRO_00027_lebesgueOuter n (Φ '' N) = 0 by
    exact ⟨(TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 _ houter0, houter0⟩
  by_cases hn : n = 0
  · subst hn
    have hNemp : N = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hsub : TINT_DEF_00018_closedBox (fun i : Fin 0 => (0 : ℝ)) (fun i : Fin 0 => (0 : ℝ)) ⊆ N :=
        fun y _ => (Subsingleton.elim y x) ▸ hx
      have h1 : TINT_PRO_00027_lebesgueOuter 0 (TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 0)) = 1 := by
        rw [TINT_THM_00025_box_vol.1 _ _ (fun i => Fin.elim0 i)]
        simp; rfl
      have hle := (TINT_PRO_00027_lebesgueOuter 0).mono hsub
      rw [h1, hN0] at hle
      have : (1 : ℝ) ≤ 0 := hle
      linarith
    rw [hNemp, Set.image_empty]; exact (TINT_PRO_00027_lebesgueOuter 0).empty
  · have hneFin : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    -- Expresamos `U = ⋃ m, F m` con cada `F m` vacío o una caja cerrada `⊂ U`
    obtain ⟨F, hF_spec, hU_eq⟩ := open_eq_countable_optClosedBoxes hC1.1
    have hbox_null : ∀ m : ℕ, TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ F m)) = 0 := by
      intro m
      rcases hF_spec m with hEmp | ⟨a, b, hab, hFm_eq, hFm_sub⟩
      · rw [hEmp, Set.inter_empty, Set.image_empty]
        exact (TINT_PRO_00027_lebesgueOuter n).empty
      · rw [hFm_eq] at hFm_sub ⊢
        obtain ⟨ρ, hρ, hmargin⟩ := exists_margin_of_compact_subset_open
          (TINT_THM_00023_heine_borel_box a b hab) hC1.1 hFm_sub
        let a' : Fin n → ℝ := fun i => a i - ρ
        let b' : Fin n → ℝ := fun i => b i + ρ
        have hab' : ∀ i, a' i ≤ b' i := fun i => by dsimp [a', b']; linarith [hab i]
        have hQ'_sub : TINT_DEF_00018_closedBox a' b' ⊆ U := by
          intro w hw
          let z : Fin n → ℝ := fun i => max (a i) (min (b i) (w i))
          have hzQ : z ∈ TINT_DEF_00018_closedBox a b := fun i => by
            dsimp only [z]
            exact ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
          refine hmargin z hzQ w fun i => ?_
          dsimp only [z]
          rw [abs_le]
          have hwi := hw i; dsimp only [a', b'] at hwi
          rcases le_total (w i) (a i) with hwa | haw
          · have hmin : min (b i) (w i) = w i := min_eq_right (le_trans hwa (hab i))
            rw [hmin, max_eq_left hwa]; constructor <;> linarith
          · rcases le_total (w i) (b i) with hwb | hbw
            · rw [min_eq_right hwb, max_eq_right haw]; constructor <;> linarith
            · rw [min_eq_left hbw, max_eq_right (hab i)]; constructor <;> linarith
        obtain ⟨_, hL0, hLip⟩ := TINT_LEM_00010_lipschitz_on_box hC1 a' b' hab' hQ'_sub
        let L := sSup ((fun z => TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Φ z)) ''
          TINT_DEF_00018_closedBox a' b') + 1
        have hLpos : 0 < L := by dsimp only [L]; linarith
        have hLipL : ∀ x ∈ TINT_DEF_00018_closedBox a' b', ∀ y ∈ TINT_DEF_00018_closedBox a' b',
            TINT_DEF_00032_vecInfNorm (fun i => Φ x i - Φ y i) ≤
              L * TINT_DEF_00032_vecInfNorm (fun i => x i - y i) := fun x hx y hy => by
          have h := hLip x hx y hy
          have hnn := vecInfNorm_nonneg (fun i => x i - y i)
          dsimp only [L]; nlinarith
        -- Para cada caja abierta `R`, subdividimos en cubos de lado exacto `h = min(s, ρ/2)`
        have hrect_est : ∀ R : TINT_DEF_00008_Rect n,
            TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ R.toOpenSet)) ≤
              ofReal ((2 * L) ^ n * R.vol) := by
          intro R
          let s := Finset.univ.inf' hneFin (fun i : Fin n => R.upper i - R.lower i)
          have hs : 0 < s := (Finset.lt_inf'_iff _).mpr fun i _ => sub_pos.mpr (R.lt i)
          let h := min s (ρ / 2)
          have hh : 0 < h := lt_min hs (by positivity)
          have hh_le_s : ∀ i, h ≤ R.upper i - R.lower i := fun i =>
            le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ i))
          have hh_lt_ρ : h < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          let Nlen : Fin n → ℕ := fun i => Nat.ceil ((R.upper i - R.lower i) / h)
          have hNpos : ∀ i, 1 ≤ Nlen i := fun i =>
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (sub_pos.mpr (R.lt i)) hh)).ne'
          have hNge : ∀ i, R.upper i - R.lower i ≤ (Nlen i : ℝ) * h := fun i => by
            have := Nat.le_ceil ((R.upper i - R.lower i) / h)
            exact (div_le_iff₀ hh).mp this
          have hNlt : ∀ i, (Nlen i : ℝ) * h < (R.upper i - R.lower i) + h := fun i => by
            have := Nat.ceil_lt_add_one (le_of_lt (div_pos (sub_pos.mpr (R.lt i)) hh))
            have hmul := mul_lt_mul_of_pos_right this hh
            rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hh), one_mul] at hmul
            exact hmul
          let cube : ((i : Fin n) → Fin (Nlen i)) → Set (Fin n → ℝ) := fun idx =>
            TINT_DEF_00018_closedBox
              (fun i => R.lower i + ((idx i).val : ℝ) * h)
              (fun i => R.lower i + (((idx i).val : ℝ) + 1) * h)
          have hR_cov : R.toOpenSet ⊆ ⋃ idx : ((i : Fin n) → Fin (Nlen i)), cube idx := by
            intro x hx
            have hidx : ∀ i : Fin n, ∃ k : Fin (Nlen i),
                R.lower i + (k.val : ℝ) * h ≤ x i ∧ x i ≤ R.lower i + ((k.val : ℝ) + 1) * h := by
              intro i
              let t := (x i - R.lower i) / h
              have ht0 : 0 ≤ t := le_of_lt (div_pos (sub_pos.mpr (hx i).1) hh)
              let k := Nat.floor t
              have hk_lt : k < Nlen i := by
                have hfloor_le : (k : ℝ) ≤ t := Nat.floor_le ht0
                have ht_lt : t < (R.upper i - R.lower i) / h :=
                  div_lt_div_of_pos_right (by linarith [(hx i).2]) hh
                have hlt_real : (k : ℝ) < (Nlen i : ℝ) :=
                  lt_of_le_of_lt hfloor_le (lt_of_lt_of_le ht_lt (Nat.le_ceil _))
                exact_mod_cast hlt_real
              refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
              · have := (le_div_iff₀ hh).mp (Nat.floor_le ht0)
                linarith
              · have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one t)
                linarith
            refine Set.mem_iUnion.mpr ⟨fun i => (hidx i).choose, fun i => (hidx i).choose_spec⟩
          have hcube_est : ∀ idx : ((i : Fin n) → Fin (Nlen i)),
              TINT_PRO_00027_lebesgueOuter n
                (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx)) ≤ ofReal ((L * h) ^ n) := by
            intro idx
            by_cases hne : (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx).Nonempty
            · obtain ⟨x₀, ⟨_, hx₀Q⟩, hx₀C⟩ := hne
              -- Todo punto de `cube idx` dista `≤ h < ρ` de `x₀ ∈ Q`, luego yace en `Q'`
              have hcube_sub : cube idx ⊆ TINT_DEF_00018_closedBox a' b' := by
                intro y hy i
                have hyi := hy i; have hx₀i := hx₀C i; have hqi := hx₀Q i
                dsimp only [a', b']
                constructor <;> linarith
              let ctr : Fin n → ℝ := fun i => R.lower i + (((idx i).val : ℝ) + 1 / 2) * h
              have hctr_mem : ctr ∈ cube idx := fun i => by dsimp only [ctr]; constructor <;> linarith
              have himg_sub : Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx) ⊆
                  TINT_DEF_00018_closedBox
                    (fun i => Φ ctr i - L * h / 2) (fun i => Φ ctr i + L * h / 2) := by
                rintro _ ⟨x, ⟨_, hxC⟩, rfl⟩ i
                have hdiff := le_trans (abs_le_vecInfNorm _ i)
                  (hLipL x (hcube_sub hxC) ctr (hcube_sub hctr_mem))
                have hdist : TINT_DEF_00032_vecInfNorm (fun j => x j - ctr j) ≤ h / 2 :=
                  vecInfNorm_le _ (by positivity) fun j => by
                    rw [abs_le]; dsimp only [ctr]; constructor <;> linarith [(hxC j).1, (hxC j).2]
                have hbound : |Φ x i - Φ ctr i| ≤ L * (h / 2) :=
                  le_trans hdiff (mul_le_mul_of_nonneg_left hdist (le_of_lt hLpos))
                rw [abs_le] at hbound
                constructor <;> linarith
              calc TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx))
                  ≤ TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox
                      (fun i => Φ ctr i - L * h / 2) (fun i => Φ ctr i + L * h / 2)) :=
                    (TINT_PRO_00027_lebesgueOuter n).mono himg_sub
                _ = ofReal (∏ _i : Fin n, ((Φ ctr _i + L * h / 2) - (Φ ctr _i - L * h / 2))) :=
                    TINT_THM_00025_box_vol.1 _ _ (fun _ => by linarith [mul_pos hLpos hh])
                _ = ofReal ((L * h) ^ n) := by
                    congr 1
                    have hside : ∀ i : Fin n, (Φ ctr i + L * h / 2) - (Φ ctr i - L * h / 2) = L * h :=
                      fun _ => by ring
                    simp_rw [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
                (TINT_PRO_00027_lebesgueOuter n).empty]
              exact zero_le _
          have hsub_union : Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ R.toOpenSet) ⊆
              ⋃ idx ∈ (Finset.univ : Finset ((i : Fin n) → Fin (Nlen i))),
                Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx) := by
            rintro _ ⟨x, ⟨hxNQ, hxR⟩, rfl⟩
            obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hR_cov hxR)
            exact Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ idx, ⟨x, ⟨hxNQ, hidx⟩, rfl⟩⟩
          have hsum_le : ∀ (S : Finset ((i : Fin n) → Fin (Nlen i)))
              (f g : ((i : Fin n) → Fin (Nlen i)) → TINT_DEF_00015_NNExtReal),
              (∀ j ∈ S, f j ≤ g j) → ∑ j ∈ S, f j ≤ ∑ j ∈ S, g j := by
            classical
            intro S f g
            refine Finset.induction_on S (fun _ => le_refl 0) fun a t ha ih hfg => ?_
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact add_le_add' (hfg a (Finset.mem_insert_self a t))
              (ih fun j hj => hfg j (Finset.mem_insert_of_mem hj))
          have hfin_sum_ofReal : ∀ (S : Finset ((i : Fin n) → Fin (Nlen i))) (v : ℝ),
              0 ≤ v → (∑ _j ∈ S, ofReal v) = ofReal ((S.card : ℝ) * v) := by
            classical
            intro S v hv
            refine Finset.induction_on S (by simp; rfl) fun a t ha ih => ?_
            rw [Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha]
            rw [ofReal_of_nonneg hv, ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (by positivity), finite_add_finite]
            exact ext_finite (by push_cast; ring)
          have hcard : ((Finset.univ : Finset ((i : Fin n) → Fin (Nlen i))).card : ℝ) =
              ∏ i : Fin n, (Nlen i : ℝ) := by
            rw [Finset.card_univ, Fintype.card_pi]
            simp [Fintype.card_fin]
          have hvol_le : (∏ i : Fin n, (Nlen i : ℝ)) * (L * h) ^ n ≤ (2 * L) ^ n * R.vol := by
            have h1 : (∏ i : Fin n, (Nlen i : ℝ)) * (L * h) ^ n =
                L ^ n * ∏ i : Fin n, ((Nlen i : ℝ) * h) := by
              rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              ring
            have h2 : ∏ i : Fin n, ((Nlen i : ℝ) * h) ≤ ∏ i : Fin n, (2 * (R.upper i - R.lower i)) :=
              Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by
                have := hNlt i; have := hh_le_s i; linarith
            have h3 : ∏ i : Fin n, (2 * (R.upper i - R.lower i)) = 2 ^ n * R.vol := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rfl
            rw [h1, mul_pow]
            calc L ^ n * ∏ i : Fin n, ((Nlen i : ℝ) * h)
                ≤ L ^ n * (2 ^ n * R.vol) := mul_le_mul_of_nonneg_left (h3 ▸ h2) (by positivity)
              _ = 2 ^ n * L ^ n * R.vol := by ring
          calc TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ R.toOpenSet))
              ≤ TINT_PRO_00027_lebesgueOuter n
                  (⋃ idx ∈ (Finset.univ : Finset ((i : Fin n) → Fin (Nlen i))),
                    Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx)) :=
                (TINT_PRO_00027_lebesgueOuter n).mono hsub_union
            _ ≤ ∑ idx : ((i : Fin n) → Fin (Nlen i)),
                  TINT_PRO_00027_lebesgueOuter n
                    (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ cube idx)) :=
                lebesgueOuter_finset_biUnion_le _ _
            _ ≤ ∑ _idx : ((i : Fin n) → Fin (Nlen i)), ofReal ((L * h) ^ n) :=
                hsum_le _ _ _ (fun idx _ => hcube_est idx)
            _ = ofReal (((Finset.univ : Finset ((i : Fin n) → Fin (Nlen i))).card : ℝ) * (L * h) ^ n) :=
                hfin_sum_ofReal _ _ (by positivity)
            _ ≤ ofReal ((2 * L) ^ n * R.vol) := by
                rw [hcard, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by
                  have hrv : 0 ≤ R.vol := Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (R.lt i))
                  positivity)]
                exact hvol_le
        -- Para todo `ε > 0`, un cubrimiento de `N ∩ Q` de volumen `< ε` da `λ_n*(Φ(N ∩ Q)) ≤ (2L)^n ε`
        have hlt_eps : ∀ ε : ℝ, 0 < ε →
            TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ TINT_DEF_00018_closedBox a b)) ≤
              ofReal ((2 * L) ^ n) * ofReal ε := by
          intro ε hε
          have hNQ0 : TINT_PRO_00027_lebesgueOuter n (N ∩ TINT_DEF_00018_closedBox a b) = 0 :=
            le_antisymm (hN0 ▸ (TINT_PRO_00027_lebesgueOuter n).mono Set.inter_subset_left) (zero_le _)
          have hlt_inf : TINT_PRO_00027_lebesgueOuter n (N ∩ TINT_DEF_00018_closedBox a b) < ofReal ε := by
            rw [hNQ0, ofReal_of_nonneg (le_of_lt hε)]
            exact hε
          have hex_cov : ∃ Ucov : ℕ → Option (TINT_DEF_00008_Rect n),
              N ∩ TINT_DEF_00018_closedBox a b ⊆ ⋃ k, TINT_DEF_00022_boxSet (Ucov k) ∧
              TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (Ucov k)) < ofReal ε := by
            by_contra hno
            push Not at hno
            have hge : ofReal ε ≤ TINT_PRO_00027_lebesgueOuter n (N ∩ TINT_DEF_00018_closedBox a b) :=
              le_nnInf (by rintro _ ⟨Ucov, hcov, rfl⟩; exact hno Ucov hcov)
            exact not_lt.mpr hge hlt_inf
          obtain ⟨Ucov, hcov, hser_lt⟩ := hex_cov
          have himg_cov : Φ '' (N ∩ TINT_DEF_00018_closedBox a b) ⊆
              ⋃ k, Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ TINT_DEF_00022_boxSet (Ucov k)) := by
            rintro _ ⟨x, hx, rfl⟩
            obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hx)
            exact Set.mem_iUnion.mpr ⟨k, ⟨x, ⟨hx, hxk⟩, rfl⟩⟩
          have hk_le : ∀ k : ℕ,
              TINT_PRO_00027_lebesgueOuter n
                  (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ TINT_DEF_00022_boxSet (Ucov k))) ≤
                ofReal ((2 * L) ^ n) * TINT_DEF_00022_boxVol (Ucov k) := fun k => by
            cases hUk : Ucov k with
            | none =>
              simp only [TINT_DEF_00022_boxSet, Set.inter_empty, Set.image_empty,
                (TINT_PRO_00027_lebesgueOuter n).empty, TINT_DEF_00022_boxVol, mul_zero, le_refl]
            | some R =>
              simp only [TINT_DEF_00022_boxSet, TINT_DEF_00022_boxVol]
              have hrv : 0 ≤ R.vol := Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (R.lt i))
              have hmul : ofReal ((2 * L) ^ n * R.vol) = ofReal ((2 * L) ^ n) * finite R.vol hrv := by
                rw [ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity), finite_mul_finite]
              rw [← hmul]
              exact hrect_est R
          calc TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ TINT_DEF_00018_closedBox a b))
              ≤ TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n
                  (Φ '' (N ∩ TINT_DEF_00018_closedBox a b ∩ TINT_DEF_00022_boxSet (Ucov k)))) :=
                le_trans ((TINT_PRO_00027_lebesgueOuter n).mono himg_cov)
                  ((TINT_PRO_00027_lebesgueOuter n).iUnion_le _)
            _ ≤ TINT_DEF_00016_extSeries (fun k => ofReal ((2 * L) ^ n) * TINT_DEF_00022_boxVol (Ucov k)) :=
                TINT_THM_00022_mono hk_le
            _ = ofReal ((2 * L) ^ n) * TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (Ucov k)) :=
                TINT_THM_00022_mul_const _ _
            _ ≤ ofReal ((2 * L) ^ n) * ofReal ε := mul_le_mul' (le_refl _) (le_of_lt hser_lt)
        cases hval : TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ TINT_DEF_00018_closedBox a b)) with
        | posInf =>
          have h1 := hlt_eps 1 zero_lt_one
          rw [hval, ofReal_of_nonneg (by positivity), ofReal_of_nonneg zero_le_one,
            finite_mul_finite] at h1
          exact False.elim h1
        | finite r hr =>
          have hr0 : r = 0 := by
            by_contra hrne
            have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hrne)
            have hCpos : 0 < (2 * L) ^ n := by positivity
            have h1 := hlt_eps (r / (2 * (2 * L) ^ n)) (by positivity)
            rw [hval, ofReal_of_nonneg (le_of_lt hCpos), ofReal_of_nonneg (by positivity),
              finite_mul_finite] at h1
            have hle : r ≤ (2 * L) ^ n * (r / (2 * (2 * L) ^ n)) := h1
            have hrhs : (2 * L) ^ n * (r / (2 * (2 * L) ^ n)) = r / 2 := by
              field_simp [ne_of_gt hCpos]
            linarith
          exact ext_finite hr0
    have hcovN : Φ '' N ⊆ ⋃ m, Φ '' (N ∩ F m) := by
      rintro _ ⟨x, hxN, rfl⟩
      have hxU : x ∈ ⋃ m, F m := hU_eq ▸ hNU hxN
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨m, ⟨x, ⟨hxN, hxm⟩, rfl⟩⟩
    refine le_antisymm ?_ (zero_le _)
    calc TINT_PRO_00027_lebesgueOuter n (Φ '' N)
        ≤ TINT_DEF_00016_extSeries (fun m => TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ F m))) :=
          le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hcovN)
            ((TINT_PRO_00027_lebesgueOuter n).iUnion_le _)
      _ = 0 := by
          have hz : (fun m => TINT_PRO_00027_lebesgueOuter n (Φ '' (N ∩ F m))) = fun _ => 0 :=
            funext hbox_null
          rw [hz]; exact TINT_DEF_00016_extSeries_zero

/-- `TINT-LEM-00010` (Parte 4, `choice-use: AC_omega`): Distorsión cúbica local —
si `det DΦ(x₀) ≠ 0`, entonces para todo `ε > 0` existe `δ > 0` tal que todo cubo cerrado
`Q ⊂ B_δ^∞(x₀)` satisface `λ_n*(Φ(Q)) ≤ (1 + ε)^n |det DΦ(x₀)| λ_n(Q)`. -/
theorem TINT_LEM_00010_cubic_distortion {n : ℕ} {U : Set (Fin n → ℝ)}
    {Φ : (Fin n → ℝ) → (Fin n → ℝ)} (hC1 : TINT_DEF_00033_IsC1On U Φ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ U)
    (hdet : TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x₀) ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y : Fin n → ℝ, (∀ i, |y i - x₀ i| < δ) → y ∈ U) ∧
      ∀ (c : Fin n → ℝ) (ℓ : ℝ), 0 < ℓ →
        let Q := TINT_DEF_00018_closedBox (fun i => c i - ℓ / 2) (fun i => c i + ℓ / 2)
        (∀ y ∈ Q, ∀ i, |y i - x₀ i| < δ) →
        TINT_PRO_00027_lebesgueOuter n (Φ '' Q) ≤
          ofReal ((1 + ε) ^ n * |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x₀)|) *
            TINT_DEF_00022_lebesgueMeasure n Q := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨r, hr, hball⟩ := hC1.1 x₀ hx₀
    refine ⟨r, hr, hball, fun c ℓ _ _ => ?_⟩
    have hdet1 : TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x₀) = 1 := by
      have : TINT_DEF_00033_jacobianMat Φ x₀ = TINT_DEF_00032_matId 0 := by ext i; exact Fin.elim0 i
      rw [this, leibnizDet_matId]
    have hQeq : TINT_DEF_00018_closedBox (fun i : Fin 0 => c i - ℓ / 2) (fun i : Fin 0 => c i + ℓ / 2) = Set.univ := by
      ext y; simp [TINT_DEF_00018_closedBox]
    have hImg : Φ '' Set.univ = Set.univ := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨x₀, Subsingleton.elim _ _⟩
    rw [hQeq, hImg, hdet1, pow_zero, abs_one, mul_one, ofReal_of_nonneg zero_le_one,
      show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul]
    exact le_refl _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    let A := TINT_DEF_00033_jacobianMat Φ x₀
    obtain ⟨B, hAB, hBA⟩ := (TINT_LEM_00009_det_mul_transpose_orth.2.2.1 A).mpr hdet
    let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => TINT_DEF_00032_matApply B (Φ x)
    have hΨ_part : ∀ x ∈ U, ∀ i j : Fin n,
        TINT_DEF_00033_HasPartialDerivAt Ψ x i j
          (TINT_DEF_00032_matMul B (TINT_DEF_00033_jacobianMat Φ x) i j) := by
      intro x hx i j
      unfold TINT_DEF_00033_HasPartialDerivAt
      have hsum : (fun t : ℝ => Ψ (fun k => x k + t * TINT_DEF_00032_stdBasis j k) i) =
          fun t => ∑ r : Fin n, B i r * Φ (fun k => x k + t * TINT_DEF_00032_stdBasis j k) r :=
        funext fun _ => rfl
      rw [hsum]
      exact HasDerivAt.fun_sum fun r _ => (hC1.2.1 x hx r j).const_mul (B i r)
    have hΨ_J : ∀ x ∈ U, TINT_DEF_00033_jacobianMat Ψ x =
        TINT_DEF_00032_matMul B (TINT_DEF_00033_jacobianMat Φ x) := by
      intro x hx; ext i j
      exact partialDeriv_eq_of_hasPartialDerivAt (hΨ_part x hx i j)
    have hΨ_C1 : TINT_DEF_00033_IsC1On U Ψ := by
      refine ⟨hC1.1, fun x hx i j => ?_, fun i j => ?_⟩
      · have heq := partialDeriv_eq_of_hasPartialDerivAt (hΨ_part x hx i j)
        rw [heq]; exact hΨ_part x hx i j
      · have hcont_mul : TINT_DEF_00033_IsContinuousOnN U
            (fun x => TINT_DEF_00032_matMul B (TINT_DEF_00033_jacobianMat Φ x) i j) :=
          continuousOnN_sum Finset.univ _ fun r _ =>
            continuousOnN_mul (fun _ _ _ hε' => ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε'⟩)
              (hC1.2.2 r j)
        intro z hz η hη
        obtain ⟨d, hd, hb⟩ := hcont_mul z hz η hη
        refine ⟨d, hd, fun y hy hdist => ?_⟩
        have hyJ : TINT_DEF_00033_partialDeriv Ψ y i j =
            TINT_DEF_00032_matMul B (TINT_DEF_00033_jacobianMat Φ y) i j :=
          congrFun (congrFun (hΨ_J y hy) i) j
        have hzJ : TINT_DEF_00033_partialDeriv Ψ z i j =
            TINT_DEF_00032_matMul B (TINT_DEF_00033_jacobianMat Φ z) i j :=
          congrFun (congrFun (hΨ_J z hz) i) j
        dsimp only
        rw [hyJ, hzJ]; exact hb y hy hdist
    have hdiff_cont : TINT_DEF_00033_IsContinuousOnN U
        (fun x => TINT_DEF_00032_matInfNorm (fun i j =>
          TINT_DEF_00033_jacobianMat Ψ x i j - TINT_DEF_00032_matId n i j)) := by
      refine continuousOnN_matInfNorm fun i j => ?_
      intro z hz η hη
      obtain ⟨d, hd, hb⟩ := hΨ_C1.2.2 i j z hz η hη
      refine ⟨d, hd, fun y hy hdist => ?_⟩
      simpa [TINT_DEF_00033_jacobianMat, sub_sub_sub_cancel_right] using hb y hy hdist
    have hdiff0 : TINT_DEF_00032_matInfNorm
        (fun i j => TINT_DEF_00033_jacobianMat Ψ x₀ i j - TINT_DEF_00032_matId n i j) = 0 := by
      rw [hΨ_J x₀ hx₀, hBA]
      have h0 : (fun i j : Fin n => TINT_DEF_00032_matId n i j - TINT_DEF_00032_matId n i j) =
          fun _ _ => 0 := by ext i j; exact sub_self _
      rw [h0]
      exact le_antisymm (matInfNorm_le _ (le_refl 0) fun _ => by simp) (matInfNorm_nonneg _)
    obtain ⟨r₁, hr₁, hball₁⟩ := hC1.1 x₀ hx₀
    obtain ⟨r₂, hr₂, hball₂⟩ := hdiff_cont x₀ hx₀ ε hε
    let δ := min r₁ r₂
    have hδ : 0 < δ := lt_min hr₁ hr₂
    refine ⟨δ, hδ, fun y hy => hball₁ fun i => lt_of_lt_of_le (hy i) (min_le_left _ _),
      fun c ℓ hℓ hQball => ?_⟩
    let Q := TINT_DEF_00018_closedBox (fun i => c i - ℓ / 2) (fun i => c i + ℓ / 2)
    have hQU : Q ⊆ U := fun y hy => hball₁ fun i => lt_of_lt_of_le (hQball y hy i) (min_le_left _ _)
    have hJΨ_le : ∀ z ∈ Q, TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Ψ z) ≤ 1 + ε := by
      intro z hz
      have hdiff_lt := hball₂ z (hQU hz) fun i => lt_of_lt_of_le (hQball z hz i) (min_le_right _ _)
      dsimp only at hdiff_lt
      rw [hdiff0, sub_zero, abs_of_nonneg (matInfNorm_nonneg _)] at hdiff_lt
      refine matInfNorm_le _ (by linarith) fun i => ?_
      have htri : ∑ j : Fin n, |TINT_DEF_00033_jacobianMat Ψ z i j| ≤
          (∑ j : Fin n, |TINT_DEF_00033_jacobianMat Ψ z i j - TINT_DEF_00032_matId n i j|) +
          (∑ j : Fin n, |TINT_DEF_00032_matId n i j|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by
          simpa [sub_add_cancel] using abs_add_le
            (TINT_DEF_00033_jacobianMat Ψ z i j - TINT_DEF_00032_matId n i j)
            (TINT_DEF_00032_matId n i j)
      have h1 := row_sum_abs_le_matInfNorm
        (fun i j => TINT_DEF_00033_jacobianMat Ψ z i j - TINT_DEF_00032_matId n i j) i
      have h2 : ∑ j : Fin n, |TINT_DEF_00032_matId n i j| ≤ 1 := by
        rw [← matInfNorm_matId hn1]; exact row_sum_abs_le_matInfNorm _ i
      linarith
    obtain ⟨hbdd, _, hLip⟩ := TINT_LEM_00010_lipschitz_on_box hΨ_C1
      (fun i => c i - ℓ / 2) (fun i => c i + ℓ / 2) (fun _ => by linarith) hQU
    have hL_le : sSup ((fun z => TINT_DEF_00032_matInfNorm (TINT_DEF_00033_jacobianMat Ψ z)) '' Q) ≤
        1 + ε := by
      refine csSup_le ⟨_, ⟨c, fun i => by constructor <;> linarith, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hJΨ_le z hz
    let Qtilde := TINT_DEF_00018_closedBox
      (fun i => Ψ c i - (1 + ε) * ℓ / 2) (fun i => Ψ c i + (1 + ε) * ℓ / 2)
    have hΨ_sub : Ψ '' Q ⊆ Qtilde := by
      rintro _ ⟨x, hxQ, rfl⟩ i
      have hcQ : c ∈ Q := fun j => by constructor <;> linarith
      have h1 := le_trans (abs_le_vecInfNorm _ i) (hLip x hxQ c hcQ)
      have h2 : TINT_DEF_00032_vecInfNorm (fun j => x j - c j) ≤ ℓ / 2 :=
        vecInfNorm_le _ (by positivity) fun j => by
          rw [abs_le]; constructor <;> linarith [(hxQ j).1, (hxQ j).2]
      have h3 : |Ψ x i - Ψ c i| ≤ (1 + ε) * (ℓ / 2) :=
        le_trans h1 (mul_le_mul hL_le h2 (vecInfNorm_nonneg _) (by linarith))
      rw [abs_le] at h3
      constructor <;> linarith
    have hΦ_sub : Φ '' Q ⊆ TINT_DEF_00032_matApply A '' Qtilde := by
      rintro _ ⟨x, hxQ, rfl⟩
      refine ⟨Ψ x, hΨ_sub ⟨x, hxQ, rfl⟩, ?_⟩
      dsimp only [Ψ]
      rw [← matApply_matMul, hAB, matApply_matId]
    have hQt_meas : Qtilde ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
    have hlin := (TINT_THM_00039_linear_measure A Qtilde hQt_meas).2
    have hvolQt : TINT_DEF_00022_lebesgueMeasure n Qtilde = ofReal ((1 + ε) ^ n * ℓ ^ n) := by
      change TINT_PRO_00027_lebesgueOuter n Qtilde = _
      rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => by nlinarith)]
      congr 1
      have hside : ∀ i : Fin n, (Ψ c i + (1 + ε) * ℓ / 2) - (Ψ c i - (1 + ε) * ℓ / 2) = (1 + ε) * ℓ :=
        fun _ => by ring
      simp_rw [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have hvolQ : TINT_DEF_00022_lebesgueMeasure n Q = ofReal (ℓ ^ n) := by
      change TINT_PRO_00027_lebesgueOuter n Q = _
      rw [TINT_THM_00025_box_vol.1 _ _ (fun _ => by linarith)]
      congr 1
      have hside : ∀ i : Fin n, (c i + ℓ / 2) - (c i - ℓ / 2) = ℓ := fun _ => by ring
      simp_rw [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc TINT_PRO_00027_lebesgueOuter n (Φ '' Q)
        ≤ TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00032_matApply A '' Qtilde) :=
          (TINT_PRO_00027_lebesgueOuter n).mono hΦ_sub
      _ = ofReal |TINT_DEF_00032_leibnizDet A| * TINT_DEF_00022_lebesgueMeasure n Qtilde := hlin
      _ = ofReal ((1 + ε) ^ n * |TINT_DEF_00032_leibnizDet A|) * TINT_DEF_00022_lebesgueMeasure n Q := by
          rw [hvolQt, hvolQ, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by positivity),
            ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by positivity),
            finite_mul_finite, finite_mul_finite]
          exact ext_finite (by ring)

/-! ### `TINT-THM-00040` (§7.6.3, `choice-use: AC_omega`): Teorema de cambio de variables para `C¹`-difeomorfismos en `ℝⁿ` -/

/-- Lema abstracto para extender una desigualdad de medidas `ν(Φ(E)) ≤ ∫_E w dμ` a toda función
medible no negativa `f`: `∫_V f dν ≤ ∫_U (f ∘ Φ) · w dμ`. -/
private lemma nnIntegral_le_weighted_pullback {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (U : Set X) (V : Set Y) (_hU : U ∈ M.sets) (hV : V ∈ N.sets)
    (Φ : X → Y) (Ψ : Y → X)
    (hmaps : ∀ x ∈ U, Φ x ∈ V) (hinv : ∀ y ∈ V, Ψ y ∈ U)
    (_hl : ∀ x ∈ U, Ψ (Φ x) = x) (hr : ∀ y ∈ V, Φ (Ψ y) = y)
    (hpre_m : ∀ B ∈ N.sets, B ⊆ V → U ∩ Φ ⁻¹' B ∈ M.sets)
    (w : X → TINT_DEF_00015_NNExtReal) (hw : TINT_DEF_00023_NNMeasurable M w)
    (hset_le : ∀ E ∈ M.sets, E ⊆ U → ν (Φ '' E) ≤ TINT_DEF_00026_nnIntegralOn μ E w)
    (f : Y → TINT_DEF_00015_NNExtReal) (hf : TINT_DEF_00023_NNMeasurable N f) :
    TINT_DEF_00023_NNMeasurable M (fun x => f (Φ x) * w x * TINT_DEF_00024_nnIndicator U x) ∧
    TINT_DEF_00026_nnIntegralOn ν V f ≤
      TINT_DEF_00026_nnIntegralOn μ U (fun x => f (Φ x) * w x) := by
  have hcomp_meas : ∀ g : Y → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable N g →
      TINT_DEF_00023_NNMeasurable M (fun x => g (Φ x) * TINT_DEF_00024_nnIndicator U x) := by
    intro g hg a
    by_cases ha : a < 0
    · have heq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          (g (Φ x) * TINT_DEF_00024_nnIndicator U x).toExtReal } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        cases g (Φ x) * TINT_DEF_00024_nnIndicator U x with
        | posInf => trivial
        | finite r hr => change a < r; exact lt_of_lt_of_le ha hr
      rw [heq]; exact M.univ_mem
    · have ha0 : 0 ≤ a := le_of_not_gt ha
      have heq : { x : X | TINT_DEF_00015_ExtReal.finite a <
          (g (Φ x) * TINT_DEF_00024_nnIndicator U x).toExtReal } =
          U ∩ Φ ⁻¹' (V ∩ { y : Y | TINT_DEF_00015_ExtReal.finite a < (g y).toExtReal }) := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
        by_cases hx : x ∈ U
        · rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
          exact ⟨fun h => ⟨hx, hmaps x hx, h⟩, fun h => h.2.2⟩
        · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
          simp only [hx, false_and, iff_false]
          exact not_lt.mpr ha0
      rw [heq]
      exact hpre_m _ (N.inter_mem hV (hg a)) Set.inter_subset_left
  have hfw_meas : TINT_DEF_00023_NNMeasurable M
      (fun x => f (Φ x) * w x * TINT_DEF_00024_nnIndicator U x) := by
    have heq : (fun x => f (Φ x) * w x * TINT_DEF_00024_nnIndicator U x) =
        fun x => (f (Φ x) * TINT_DEF_00024_nnIndicator U x) * w x := by
      funext x; ring
    rw [heq]
    exact nnMeasurable_mul (hcomp_meas f hf) hw
  have hB_le : ∀ B ∈ N.sets, B ⊆ V →
      ν B ≤ TINT_DEF_00026_nnIntegralOn μ (U ∩ Φ ⁻¹' B) w := by
    intro B hB hBV
    have himg : Φ '' (U ∩ Φ ⁻¹' B) = B := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨x, ⟨_, hxB⟩, rfl⟩; exact hxB
      · intro hyB; exact ⟨Ψ y, ⟨hinv y (hBV hyB), by rwa [hr y (hBV hyB)]⟩, hr y (hBV hyB)⟩
    have h := hset_le (U ∩ Φ ⁻¹' B) (hpre_m B hB hBV) Set.inter_subset_left
    rwa [himg] at h
  -- Desigualdad para funciones simples `s`
  have hsimple : ∀ s : TINT_DEF_00024_SimpleNNFun N,
      TINT_DEF_00026_nnIntegralOn ν V s.toNNFun ≤
        TINT_DEF_00026_nnIntegralOn μ U (fun x => s.toNNFun (Φ x) * w x) := by
    intro s
    -- `s · 1_V` como función simple
    let sV : TINT_DEF_00024_SimpleNNFun N := {
      toFun := fun y => s.toFun y * TINT_DEF_00024_indicator V y
      nonneg := fun y => mul_nonneg (s.nonneg y) (by
        unfold TINT_DEF_00024_indicator; split_ifs <;> norm_num)
      measurable := by
        have h1 := s.toNNFun_measurable
        have h2 := nnMeasurable_mul h1 (nnMeasurable_nnIndicator hV)
        have heq : (fun y => TINT_DEF_00015_ExtReal.finite (s.toFun y * TINT_DEF_00024_indicator V y)) =
            fun y => (s.toNNFun y * TINT_DEF_00024_nnIndicator V y).toExtReal := by
          funext y
          by_cases hy : y ∈ V
          · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hy,
              TINT_DEF_00024_SimpleNNFun.toNNFun, TINT_DEF_00015_NNExtReal.toExtReal]
          · simp [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hy,
              TINT_DEF_00024_SimpleNNFun.toNNFun, TINT_DEF_00015_NNExtReal.toExtReal]
        intro a
        have hset : { y : Y | TINT_DEF_00015_ExtReal.finite a <
            TINT_DEF_00015_ExtReal.finite (s.toFun y * TINT_DEF_00024_indicator V y) } =
            { y : Y | TINT_DEF_00015_ExtReal.finite a <
            (s.toNNFun y * TINT_DEF_00024_nnIndicator V y).toExtReal } := by
          ext y; simp only [Set.mem_setOf_eq]; rw [congrFun heq y]
        change { y : Y | TINT_DEF_00015_ExtReal.finite a <
          TINT_DEF_00015_ExtReal.finite (s.toFun y * TINT_DEF_00024_indicator V y) } ∈ N.sets
        rw [hset]; exact h2 a
      finite_range := by
        refine (s.finite_range.union (Set.finite_singleton 0)).subset ?_
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ V
        · left; exact ⟨y, by simp [TINT_DEF_00024_indicator, hy]⟩
        · right; simp [TINT_DEF_00024_indicator, hy]
    }
    have hsV_fn : (fun y => s.toNNFun y * TINT_DEF_00024_nnIndicator V y) = sV.toNNFun := by
      funext y
      by_cases hy : y ∈ V
      · simp [sV, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hy,
          TINT_DEF_00024_SimpleNNFun.toNNFun]
      · simp [sV, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hy,
          TINT_DEF_00024_SimpleNNFun.toNNFun]
        exact ext_finite rfl
    have hval_nn : ∀ c ∈ s.canonicalValues, 0 ≤ c := fun c hc => by
      obtain ⟨y, rfl⟩ := s.finite_range.mem_toFinset.mp hc
      exact s.nonneg y
    have hreprV : ∀ y : Y, sV y =
        ∑ c ∈ s.canonicalValues, c * TINT_DEF_00024_indicator (V ∩ s.fiber c) y := fun y => by
      change s y * TINT_DEF_00024_indicator V y = _
      rw [TINT_DEF_00024_SimpleNNFun.canonical_repr s y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hyV : y ∈ V <;> by_cases hyF : y ∈ s.fiber c <;>
        simp [TINT_DEF_00024_indicator, hyV, hyF]
    have hlhs : TINT_DEF_00026_nnIntegralOn ν V s.toNNFun =
        ∑ c ∈ s.canonicalValues, ofReal c * ν (V ∩ s.fiber c) := by
      unfold TINT_DEF_00026_nnIntegralOn
      rw [hsV_fn, TINT_PRO_00032_consistent_simple ν sV]
      exact TINT_PRO_00031_repr_independent ν sV s.canonicalValues id (fun c => V ∩ s.fiber c)
        hval_nn (fun c _ => N.inter_mem hV (s.fiber_measurable c)) hreprV
    -- Lado derecho: suma finita de `ofReal c * ∫_{U ∩ Φ⁻¹'(V ∩ s.fiber c)} w dμ`
    have hrhs_fn : (fun x => s.toNNFun (Φ x) * w x * TINT_DEF_00024_nnIndicator U x) =
        fun x => ∑ c ∈ s.canonicalValues,
          ofReal c * (w x * TINT_DEF_00024_nnIndicator (U ∩ Φ ⁻¹' (V ∩ s.fiber c)) x) := by
      funext x
      by_cases hxU : x ∈ U
      · have hΦV : Φ x ∈ V := hmaps x hxU
        have hmem : s (Φ x) ∈ s.canonicalValues := s.finite_range.mem_toFinset.mpr ⟨Φ x, rfl⟩
        rw [TINT_DEF_00024_nnIndicator, if_pos hxU, mul_one, Finset.sum_eq_single (s (Φ x))]
        · have hin : x ∈ U ∩ Φ ⁻¹' (V ∩ s.fiber (s (Φ x))) := ⟨hxU, hΦV, rfl⟩
          rw [TINT_DEF_00024_nnIndicator, if_pos hin, mul_one,
            ofReal_of_nonneg (s.nonneg (Φ x))]
          rfl
        · intro c _ hne
          have hnot : x ∉ U ∩ Φ ⁻¹' (V ∩ s.fiber c) := fun h => hne h.2.2.symm
          rw [TINT_DEF_00024_nnIndicator, if_neg hnot, mul_zero, mul_zero]
        · intro h; exact False.elim (h hmem)
      · rw [TINT_DEF_00024_nnIndicator, if_neg hxU, mul_zero]
        symm
        exact Finset.sum_eq_zero fun c _ => by
          have hnot : x ∉ U ∩ Φ ⁻¹' (V ∩ s.fiber c) := fun h => hxU h.1
          rw [TINT_DEF_00024_nnIndicator, if_neg hnot, mul_zero, mul_zero]
    have hsum_int : ∀ (S : Finset ℝ) (g : ℝ → X → TINT_DEF_00015_NNExtReal),
        (∀ c ∈ S, TINT_DEF_00023_NNMeasurable M (g c)) →
        TINT_DEF_00026_nnIntegral μ (fun x => ∑ c ∈ S, g c x) =
          ∑ c ∈ S, TINT_DEF_00026_nnIntegral μ (g c) := by
      classical
      intro S g
      refine Finset.induction_on S (fun _ => by
        simp only [Finset.sum_empty]
        exact (TINT_PRO_00032_zero_and_finite_ae μ
          (nnMeasurable_const M 0)).1.mpr (⟨∅, M.empty_mem, μ.empty, fun _ _ => rfl⟩))
        fun a t ha ih hgm => ?_
      have h1 : (fun x => ∑ c ∈ insert a t, g c x) = fun x => g a x + ∑ c ∈ t, g c x :=
        funext fun x => Finset.sum_insert ha
      have ht_m : TINT_DEF_00023_NNMeasurable M (fun x => ∑ c ∈ t, g c x) := by
        have hsub_m : ∀ u : Finset ℝ, (∀ c ∈ u, TINT_DEF_00023_NNMeasurable M (g c)) →
            TINT_DEF_00023_NNMeasurable M (fun x => ∑ c ∈ u, g c x) := fun u => by
          refine Finset.induction_on u (fun _ => by simp only [Finset.sum_empty]; exact nnMeasurable_const M 0)
            fun b v hbv ihv hvm => ?_
          have heq : (fun x => ∑ c ∈ insert b v, g c x) = fun x => g b x + ∑ c ∈ v, g c x :=
            funext fun x => Finset.sum_insert hbv
          rw [heq]
          exact nnMeasurable_add (hvm b (Finset.mem_insert_self b v))
            (ihv fun c hc => hvm c (Finset.mem_insert_of_mem hc))
        exact hsub_m t fun c hc => hgm c (Finset.mem_insert_of_mem hc)
      rw [h1, Finset.sum_insert ha,
        (TINT_COR_00007_add_and_linear μ (hgm a (Finset.mem_insert_self a t)) ht_m).1,
        ih (fun c hc => hgm c (Finset.mem_insert_of_mem hc))]
    have hrhs : TINT_DEF_00026_nnIntegralOn μ U (fun x => s.toNNFun (Φ x) * w x) =
        ∑ c ∈ s.canonicalValues, ofReal c *
          TINT_DEF_00026_nnIntegralOn μ (U ∩ Φ ⁻¹' (V ∩ s.fiber c)) w := by
      unfold TINT_DEF_00026_nnIntegralOn
      rw [hrhs_fn, hsum_int]
      · refine Finset.sum_congr rfl fun c hc => ?_
        exact (TINT_PRO_00032_mono_homog_null μ
          (fun x => w x * TINT_DEF_00024_nnIndicator (U ∩ Φ ⁻¹' (V ∩ s.fiber c)) x)
          (fun _ => 0)).2.2.1 c (hval_nn c hc)
      · intro c _
        have hEm := hpre_m _ (N.inter_mem hV (s.fiber_measurable c)) Set.inter_subset_left
        exact nnMeasurable_mul (nnMeasurable_const M (ofReal c))
          (nnMeasurable_mul hw (nnMeasurable_nnIndicator hEm))
    rw [hlhs, hrhs]
    have hsum_le : ∀ (S : Finset ℝ) (f₁ f₂ : ℝ → TINT_DEF_00015_NNExtReal),
        (∀ c ∈ S, f₁ c ≤ f₂ c) → ∑ c ∈ S, f₁ c ≤ ∑ c ∈ S, f₂ c := by
      classical
      intro S f₁ f₂
      refine Finset.induction_on S (fun _ => le_refl 0) fun a t ha ih hle => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_le_add' (hle a (Finset.mem_insert_self a t))
        (ih fun c hc => hle c (Finset.mem_insert_of_mem hc))
    exact hsum_le _ _ _ fun c _ =>
      mul_le_mul' (le_refl _) (hB_le (V ∩ s.fiber c) (N.inter_mem hV (s.fiber_measurable c))
        Set.inter_subset_left)
  -- Paso al límite por aproximación simple diádica + Beppo Levi (`TINT-THM-00028`, `TINT-THM-00029`)
  let sn := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hbl1 := (TINT_THM_00029_monotone_convergence ν
    (fun k y => (sn k).toNNFun y * TINT_DEF_00024_nnIndicator V y)
    (fun k => nnMeasurable_mul (sn k).toNNFun_measurable (nnMeasurable_nnIndicator hV))
    (fun k y => mul_le_mul' (finite_le_finite.mpr (hs.2.1 k y)) (le_refl _))).2
  have hbl2 := (TINT_THM_00029_monotone_convergence μ
    (fun k x => (sn k).toNNFun (Φ x) * w x * TINT_DEF_00024_nnIndicator U x)
    (fun k => by
      have heq : (fun x => (sn k).toNNFun (Φ x) * w x * TINT_DEF_00024_nnIndicator U x) =
          fun x => ((sn k).toNNFun (Φ x) * TINT_DEF_00024_nnIndicator U x) * w x := by
        funext x; ring
      rw [heq]; exact nnMeasurable_mul (hcomp_meas _ (sn k).toNNFun_measurable) hw)
    (fun k x => mul_le_mul' (mul_le_mul' (finite_le_finite.mpr (hs.2.1 k (Φ x))) (le_refl _))
      (le_refl _))).2
  have hseq1 : nnSeqSup (fun k y => (sn k).toNNFun y * TINT_DEF_00024_nnIndicator V y) =
      fun y => f y * TINT_DEF_00024_nnIndicator V y := by
    funext y
    by_cases hy : y ∈ V
    · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
      exact hs.2.2.2.1 y
    · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_neg hy, mul_zero]
      exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl 0)) (zero_le _)
  have hseq2 : nnSeqSup (fun k x => (sn k).toNNFun (Φ x) * w x * TINT_DEF_00024_nnIndicator U x) =
      fun x => f (Φ x) * w x * TINT_DEF_00024_nnIndicator U x := by
    funext x
    by_cases hx : x ∈ U
    · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
      -- `nnSup_k (s_k(Φ x) * w x) = f(Φ x) * w x`
      refine le_antisymm (nnSup_le ?_) ?_
      · rintro _ ⟨k, rfl⟩
        exact mul_le_mul' (hs.2.2.1 k (Φ x)) (le_refl _)
      · cases hw_val : w x with
        | posInf =>
          by_cases hf0 : f (Φ x) = 0
          · rw [hf0, zero_mul]; exact zero_le _
          · have hexk : ∃ k, (sn k).toNNFun (Φ x) ≠ 0 := by
              by_contra h0; push Not at h0
              have : f (Φ x) = 0 := by
                rw [← hs.2.2.2.1 (Φ x)]
                exact le_antisymm (nnSup_le (by rintro _ ⟨k, rfl⟩; exact le_of_eq (h0 k))) (zero_le _)
              exact hf0 this
            obtain ⟨k, hk⟩ := hexk
            have hinf : (sn k).toNNFun (Φ x) * posInf = posInf := by
              cases hsk : (sn k).toNNFun (Φ x) with
              | posInf => exact posInf_mul_posInf
              | finite r hr =>
                rw [finite_mul_posInf, if_neg]
                intro hr0; subst hr0; exact hk (hsk.trans rfl)
            exact le_trans (le_posInf _)
              (le_trans (le_of_eq hinf.symm)
                (le_nnSup (⟨k, rfl⟩ : (sn k).toNNFun (Φ x) * posInf ∈
                  Set.range (fun j => (sn j).toNNFun (Φ x) * posInf))))
        | finite r hr =>
          by_cases hr0 : r = 0
          · subst hr0; rw [← zero_def, mul_zero]; exact zero_le _
          · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            have hle1 : f (Φ x) ≤
                TINT_PRO_00023_nnSup (Set.range fun k => (sn k).toNNFun (Φ x) * finite r hr) *
                  finite r⁻¹ (inv_nonneg.mpr hr) := by
              rw [← hs.2.2.2.1 (Φ x)]
              refine nnSup_le ?_
              rintro _ ⟨k, rfl⟩
              have hprod1 : finite r hr * finite r⁻¹ (inv_nonneg.mpr hr) = 1 := by
                rw [finite_mul_finite]; exact ext_finite (mul_inv_cancel₀ hr0)
              calc (sn k).toNNFun (Φ x)
                  = (sn k).toNNFun (Φ x) * (finite r hr * finite r⁻¹ (inv_nonneg.mpr hr)) := by
                    rw [hprod1, mul_one]
                _ = ((sn k).toNNFun (Φ x) * finite r hr) * finite r⁻¹ (inv_nonneg.mpr hr) :=
                    (mul_assoc _ _ _).symm
                _ ≤ TINT_PRO_00023_nnSup (Set.range fun j => (sn j).toNNFun (Φ x) * finite r hr) *
                      finite r⁻¹ (inv_nonneg.mpr hr) :=
                    mul_le_mul' (le_nnSup ⟨k, rfl⟩) (le_refl _)
            have hmul := mul_le_mul' hle1 (le_refl (finite r hr))
            have hprod2 : finite r⁻¹ (inv_nonneg.mpr hr) * finite r hr = 1 := by
              rw [finite_mul_finite]; exact ext_finite (inv_mul_cancel₀ hr0)
            rw [mul_assoc, hprod2, mul_one] at hmul
            exact hmul
    · simp only [nnSeqSup, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
      exact le_antisymm (nnSup_le (by rintro _ ⟨_, rfl⟩; exact le_refl 0)) (zero_le _)
  rw [hseq1] at hbl1
  rw [hseq2] at hbl2
  refine ⟨hfw_meas, ?_⟩
  unfold TINT_DEF_00026_nnIntegralOn
  rw [hbl1, hbl2]
  refine nnSup_le ?_
  rintro _ ⟨k, rfl⟩
  exact le_trans (hsimple (sn k)) (le_nnSup ⟨k, rfl⟩)

/-- Paso 1 de `TINT-THM-00040`: todo `C¹`-difeomorfismo preserva `ℒ(ℝⁿ)`. -/
private lemma diffeo_preserves_lebesgue {n : ℕ} {U V : Set (Fin n → ℝ)}
    {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hD : TINT_DEF_00033_IsC1Diffeo U V Φ Ψ)
    {E : Set (Fin n → ℝ)} (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) (hEU : E ⊆ U) :
    Φ '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
  obtain ⟨F, ⟨Fseq, hFclosed, hFeq⟩, hFE, hEF0⟩ :=
    (TINT_THM_00026_regularity_characterization E).2.2.2.mp hE
  let K : ℕ × ℕ → Set (Fin n → ℝ) := fun mr =>
    Fseq mr.1 ∩ TINT_DEF_00018_closedBox (fun _ => -((mr.2 : ℝ) + 1)) (fun _ => (mr.2 : ℝ) + 1)
  have hK_sub : ∀ mr, K mr ⊆ E := fun mr x hx => hFE (hFeq ▸ Set.mem_iUnion.mpr ⟨mr.1, hx.1⟩)
  have hK_comp : ∀ mr, TINT_DEF_00018_IsCompactN (K mr) := fun mr => by
    rw [TINT_THM_00023_heine_borel]
    refine ⟨?_, (mr.2 : ℝ) + 1, by positivity, fun x hx i => abs_le.mpr (hx.2 i)⟩
    have hcl1 := hFclosed mr.1
    have hcl2 := isClosedN_closedBox (fun _ : Fin n => -((mr.2 : ℝ) + 1)) (fun _ => (mr.2 : ℝ) + 1)
    change TINT_DEF_00018_IsOpenN (Fseq mr.1 ∩ _ )ᶜ
    rw [Set.compl_inter]
    exact isOpenN_union hcl1 hcl2
  -- Imagen de compacto bajo `Φ` continua es compacta, luego cerrada, luego Borel
  have hΦK_comp : ∀ mr, TINT_DEF_00018_IsCompactN (Φ '' K mr) := by
    intro mr 𝒰 h𝒰 hcov
    let 𝒱 : Set (Set (Fin n → ℝ)) := (fun W => U ∩ Φ ⁻¹' W) '' 𝒰
    have h𝒱_open : ∀ W' ∈ 𝒱, TINT_DEF_00018_IsOpenN W' := by
      rintro _ ⟨W, hW, rfl⟩
      exact (TINT_LEM_00010_frechet_and_chain.1 U Φ hD.c1_fwd).2 W (h𝒰 W hW)
    have h𝒱_cov : K mr ⊆ ⋃₀ 𝒱 := fun x hx => by
      obtain ⟨W, hW, hΦxW⟩ := Set.mem_sUnion.mp (hcov ⟨x, hx, rfl⟩)
      exact ⟨U ∩ Φ ⁻¹' W, ⟨W, hW, rfl⟩, ⟨hEU (hK_sub mr hx), hΦxW⟩⟩
    obtain ⟨ℱ', hℱ'sub, hℱ'cov⟩ := hK_comp mr 𝒱 h𝒱_open h𝒱_cov
    classical
    let pick : Set (Fin n → ℝ) → Set (Fin n → ℝ) := fun W' =>
      if h : W' ∈ 𝒱 then h.choose else ∅
    refine ⟨ℱ'.image pick, ?_, ?_⟩
    · intro W hW
      obtain ⟨W', hW'ℱ', rfl⟩ := Finset.mem_image.mp hW
      have hW'𝒱 : W' ∈ 𝒱 := hℱ'sub hW'ℱ'
      dsimp only [pick]; rw [dif_pos hW'𝒱]; exact hW'𝒱.choose_spec.1
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨W', hW'ℱ', hxW'⟩ := Set.mem_iUnion₂.mp (hℱ'cov hx)
      have hW'𝒱 : W' ∈ 𝒱 := hℱ'sub hW'ℱ'
      refine Set.mem_iUnion₂.mpr ⟨pick W', Finset.mem_image_of_mem pick hW'ℱ', ?_⟩
      dsimp only [pick]; rw [dif_pos hW'𝒱]
      have hEq := hW'𝒱.choose_spec.2
      rw [← hEq] at hxW'
      exact hxW'.2
  have hΦK_meas : ∀ mr, Φ '' K mr ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun mr =>
    TINT_THM_00025_borel_subset_lebesgue n
      (TINT_DEF_00019_closed_mem_borel ((TINT_THM_00023_heine_borel _).mp (hΦK_comp mr)).1)
  have hΦN_meas : Φ '' (E \ F) ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    (TINT_LEM_00010_lusin_N hD.c1_fwd (E \ F) (Set.Subset.trans Set.sdiff_subset hEU) hEF0).1
  have hE_decomp : E = (⋃ mr : ℕ × ℕ, K mr) ∪ (E \ F) := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, K]
    constructor
    · intro hxE
      by_cases hxF : x ∈ F
      · left
        rw [hFeq] at hxF
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxF
        by_cases hn : n = 0
        · subst hn; exact ⟨(m, 0), hxm, fun i => Fin.elim0 i⟩
        · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
          let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
          obtain ⟨r, hr⟩ := exists_nat_gt M
          refine ⟨(m, r), hxm, fun i => ?_⟩
          have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)
          exact abs_le.mp (by linarith)
      · exact Or.inr ⟨hxE, hxF⟩
    · rintro (⟨mr, hmr⟩ | ⟨hxE, _⟩)
      · exact hK_sub mr hmr
      · exact hxE
  have hΦE_eq : Φ '' E = (⋃ k : ℕ, Φ '' K (TINT_THM_00022_cantorEquiv.symm k)) ∪ Φ '' (E \ F) := by
    conv_lhs => rw [hE_decomp, Set.image_union, Set.image_iUnion]
    refine congrArg (· ∪ Φ '' (E \ F)) ?_
    ext y; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨mr, hmr⟩; exact ⟨TINT_THM_00022_cantorEquiv mr, by simpa [Equiv.symm_apply_apply] using hmr⟩
    · rintro ⟨k, hk⟩; exact ⟨TINT_THM_00022_cantorEquiv.symm k, hk⟩
  rw [hΦE_eq]
  exact (TINT_DEF_00022_lebesgueSigma n).union_mem
    ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem _ fun k => hΦK_meas _) hΦN_meas

/-- Paso 2 de `TINT-THM-00040`: desigualdad superior `λ_n(Φ(W)) ≤ ∫_W |det J_Φ| dλ_n` sobre todo
abierto `W ⊆ U` mediante la malla determinista de cubos diádicos `𝒞 = ⋃_m 𝒞_m`. -/
private lemma diffeo_open_upper_bound {n : ℕ} {U V : Set (Fin n → ℝ)}
    {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hD : TINT_DEF_00033_IsC1Diffeo U V Φ Ψ)
    (W : Set (Fin n → ℝ)) (hW : TINT_DEF_00018_IsOpenN W) (hWU : W ⊆ U) :
    TINT_DEF_00022_lebesgueMeasure n (Φ '' W) ≤
      TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W
        (fun x => ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|) := by
  let J : (Fin n → ℝ) → ℝ := fun x => |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|
  have hJ_cont : TINT_DEF_00033_IsContinuousOnN U J :=
    continuousOnN_abs_leibnizDet hD.c1_fwd.2.2
  have hJ_meas : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun x => ofReal (J x) * TINT_DEF_00024_nnIndicator U x) := fun a =>
    TINT_THM_00025_borel_subset_lebesgue n
      (borelMeasurable_of_continuousOnN hD.openU hJ_cont (fun _ _ => abs_nonneg _) a)
  let w : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal :=
    fun x => ofReal (J x) * TINT_DEF_00024_nnIndicator U x
  have hW_int_eq : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W (fun x => ofReal (J x)) =
      TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W w := by
    unfold TINT_DEF_00026_nnIntegralOn
    congr 1; funext x
    by_cases hxW : x ∈ W
    · simp [w, TINT_DEF_00024_nnIndicator, hxW, hWU hxW]
    · simp [w, TINT_DEF_00024_nnIndicator, hxW]
  rw [hW_int_eq]
  -- Para todo `ε > 0`, probamos `λ_n(Φ(W)) ≤ (1 + ε)^(n + 1) * ∫_W w dλ_n`
  have heps : ∀ ε : ℝ, 0 < ε →
      TINT_DEF_00022_lebesgueMeasure n (Φ '' W) ≤
        ofReal ((1 + ε) ^ (n + 1)) *
          TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W w := by
    intro ε hε
    let dClosed : ℕ → (Fin n → ℤ) → Set (Fin n → ℝ) := fun m a =>
      TINT_DEF_00018_closedBox (fun i => (a i : ℝ) / (2 : ℝ) ^ m)
        (fun i => ((a i : ℝ) + 1) / (2 : ℝ) ^ m)
    let dOpen : ℕ → (Fin n → ℤ) → Set (Fin n → ℝ) := fun m a =>
      TINT_DEF_00018_openBox (fun i => (a i : ℝ) / (2 : ℝ) ^ m)
        (fun i => ((a i : ℝ) + 1) / (2 : ℝ) ^ m)
    let Admissible : ℕ → (Fin n → ℤ) → Prop := fun m a =>
      dClosed m a ⊆ W ∧
      ∃ xQ ∈ dClosed m a,
        TINT_DEF_00022_lebesgueMeasure n (Φ '' dClosed m a) ≤
          ofReal ((1 + ε) ^ n * J xQ) * TINT_DEF_00022_lebesgueMeasure n (dClosed m a) ∧
        ∀ x ∈ dClosed m a, J xQ ≤ (1 + ε) * J x
    -- Ancestro diádico de `(m, a)` en nivel `j ≤ m`
    let anc : (j m : ℕ) → (Fin n → ℤ) → (Fin n → ℤ) :=
      fun j m a i => a i / (2 : ℤ) ^ (m - j)
    have hanc_sub : ∀ {j m : ℕ} (hjm : j ≤ m) (a : Fin n → ℤ),
        dClosed m a ⊆ dClosed j (anc j m a) := by
      intro j m hjm a x hx i
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m - j) := by positivity
      have hmod1 : (anc j m a i) * (2 : ℤ) ^ (m - j) ≤ a i :=
        Int.ediv_mul_le (a i) (ne_of_gt h2pos)
      have hmod2 : a i + 1 ≤ (anc j m a i + 1) * (2 : ℤ) ^ (m - j) := by
        have hlt : a i < (anc j m a i + 1) * (2 : ℤ) ^ (m - j) := by
          have hrem := Int.emod_lt_of_pos (a i) h2pos
          have hdiv := Int.mul_ediv_add_emod (a i) ((2 : ℤ) ^ (m - j))
          dsimp only [anc]; nlinarith
        omega
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ j * (2 : ℝ) ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      have hxi := hx i
      have hm1 : ((anc j m a i : ℝ) * (2 : ℝ) ^ (m - j)) ≤ (a i : ℝ) := by exact_mod_cast hmod1
      have hm2 : (a i : ℝ) + 1 ≤ ((anc j m a i : ℝ) + 1) * (2 : ℝ) ^ (m - j) := by exact_mod_cast hmod2
      constructor
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hxi.1
        rw [hpow] at h1
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (m - j) := by positivity
        nlinarith
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hxi.2
        rw [hpow] at h1
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (m - j) := by positivity
        nlinarith
    -- Si dos cubos diádicos tienen interiores no disjuntos y `m₁ ≤ m₂`, entonces `a₁ = anc m₁ m₂ a₂`
    have hdisj_or_anc : ∀ {m₁ m₂ : ℕ} {a₁ a₂ : Fin n → ℤ}, m₁ ≤ m₂ →
        (dOpen m₁ a₁ ∩ dOpen m₂ a₂).Nonempty → a₁ = anc m₁ m₂ a₂ := by
      intro m₁ m₂ a₁ a₂ hle ⟨x, hx1, hx2⟩
      ext i
      have h1 := hx1 i; have h2 := hx2 i
      have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ (m₂ - m₁) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have h1a : (a₁ i : ℝ) * (2 : ℝ) ^ (m₂ - m₁) < x i * (2 : ℝ) ^ m₂ := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₁)).mp h1.1
        rw [hpow]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m₂ - m₁) by positivity]
      have h1b : x i * (2 : ℝ) ^ m₂ < ((a₁ i : ℝ) + 1) * (2 : ℝ) ^ (m₂ - m₁) := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₁)).mp h1.2
        rw [hpow]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m₂ - m₁) by positivity]
      have h2a : (a₂ i : ℝ) < x i * (2 : ℝ) ^ m₂ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₂)).mp h2.1
      have h2b : x i * (2 : ℝ) ^ m₂ < (a₂ i : ℝ) + 1 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₂)).mp h2.2
      have hz1 : a₁ i * (2 : ℤ) ^ (m₂ - m₁) ≤ a₂ i := by
        have : (a₁ i : ℝ) * (2 : ℝ) ^ (m₂ - m₁) < (a₂ i : ℝ) + 1 := lt_trans h1a h2b
        have hltz : a₁ i * (2 : ℤ) ^ (m₂ - m₁) < a₂ i + 1 := by exact_mod_cast this
        omega
      have hz2 : a₂ i < (a₁ i + 1) * (2 : ℤ) ^ (m₂ - m₁) := by
        have : (a₂ i : ℝ) < ((a₁ i : ℝ) + 1) * (2 : ℝ) ^ (m₂ - m₁) := lt_trans h2a h1b
        exact_mod_cast this
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m₂ - m₁) := by positivity
      have hlo : a₁ i ≤ a₂ i / (2 : ℤ) ^ (m₂ - m₁) :=
        (Int.le_ediv_iff_mul_le h2pos).mpr hz1
      have hhi : a₂ i / (2 : ℤ) ^ (m₂ - m₁) < a₁ i + 1 :=
        (Int.ediv_lt_iff_lt_mul h2pos).mpr hz2
      dsimp only [anc]; omega
    -- Subcolección minimal determinista `𝒞 = {(m, a) | Admissible m a ∧ ∀ j < m, ¬ Admissible j (anc j m a)}`
    let C : Set (ℕ × (Fin n → ℤ)) :=
      { ma | Admissible ma.1 ma.2 ∧ ∀ j < ma.1, ¬ Admissible j (anc j ma.1 ma.2) }
    -- Propiedad 1: `𝒞` cubre `W`
    have hC_cov : W ⊆ ⋃ ma ∈ C, dClosed ma.1 ma.2 := by
      intro x₀ hx₀W
      have hx₀U : x₀ ∈ U := hWU hx₀W
      have hJpos : 0 < J x₀ := abs_pos.mpr (TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD x₀ hx₀U).2.1
      obtain ⟨r₀, hr₀, hballW⟩ := hW x₀ hx₀W
      obtain ⟨r₁, hr₁, hballJ⟩ := hJ_cont x₀ hx₀U (ε / (1 + ε) * J x₀) (by positivity)
      obtain ⟨r₂, hr₂, _, hdist⟩ := TINT_LEM_00010_cubic_distortion hD.c1_fwd hx₀U
        (TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD x₀ hx₀U).2.1 ε hε
      let δ := min r₀ (min r₁ r₂)
      have hδ : 0 < δ := lt_min hr₀ (lt_min hr₁ hr₂)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
      have h2m_lt : (1 : ℝ) / (2 : ℝ) ^ m < δ := by
        have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
        have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos zero_lt_one hδ) hm
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        have h1 := (div_lt_iff₀ hδ).mp hm
        nlinarith
      let a : Fin n → ℤ := fun i => ⌊x₀ i * (2 : ℝ) ^ m⌋
      have hx₀_in : x₀ ∈ dClosed m a := fun i => by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        constructor
        · rw [div_le_iff₀ h2pos]; exact Int.floor_le _
        · rw [le_div_iff₀ h2pos]; exact le_of_lt (Int.lt_floor_add_one _)
      have hball_ma : ∀ y ∈ dClosed m a, ∀ i, |y i - x₀ i| < δ := fun y hy i => by
        have hyi := hy i; have hxi := hx₀_in i
        have hsub : ((a i : ℝ) + 1) / (2 : ℝ) ^ m - (a i : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by ring
        rw [abs_lt]; constructor <;> linarith
      have hadm_m : Admissible m a := by
        refine ⟨fun y hy => hballW fun i => lt_of_lt_of_le (hball_ma y hy i) (min_le_left _ _),
          x₀, hx₀_in, ?_, ?_⟩
        · let ctr : Fin n → ℝ := fun i => ((a i : ℝ) + 1 / 2) / (2 : ℝ) ^ m
          let ℓ : ℝ := 1 / (2 : ℝ) ^ m
          have hQeq : dClosed m a = TINT_DEF_00018_closedBox (fun i => ctr i - ℓ / 2)
              (fun i => ctr i + ℓ / 2) := by
            ext y; simp only [dClosed, TINT_DEF_00018_closedBox, Set.mem_setOf_eq, ctr, ℓ]
            refine forall_congr' fun i => ?_
            have h1 : ((a i : ℝ) + 1 / 2) / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ m / 2 =
                (a i : ℝ) / (2 : ℝ) ^ m := by ring
            have h2 : ((a i : ℝ) + 1 / 2) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m / 2 =
                ((a i : ℝ) + 1) / (2 : ℝ) ^ m := by ring
            rw [h1, h2]
          rw [hQeq]
          exact hdist ctr ℓ (by positivity) fun y hy i =>
            lt_of_lt_of_le (hball_ma y (hQeq ▸ hy) i) (le_trans (min_le_right _ _) (min_le_right _ _))
        · intro x hx
          have hJlt := hballJ x (hWU (hballW fun i => lt_of_lt_of_le (hball_ma x hx i) (min_le_left _ _)))
            fun i => lt_of_lt_of_le (hball_ma x hx i) (le_trans (min_le_right _ _) (min_le_left _ _))
          have h1 := (abs_lt.mp hJlt).1
          have h1e : 0 < 1 + ε := by linarith
          have hmul : (1 + ε) * (J x - J x₀) > -(ε * J x₀) := by
            have := mul_lt_mul_of_pos_left h1 h1e
            have hrhs : (1 + ε) * -(ε / (1 + ε) * J x₀) = -(ε * J x₀) := by
              field_simp [ne_of_gt h1e]
            linarith
          linarith
      -- Elegimos el menor nivel `j ≤ m` cuyo ancestro es admisible
      classical
      have hex_j : ∃ j : ℕ, j ≤ m ∧ Admissible j (anc j m a) :=
        ⟨m, le_refl m, by
          have : anc m m a = a := funext fun i => by simp [anc]
          rwa [this]⟩
      let j₀ := Nat.find hex_j
      have hj₀_spec := Nat.find_spec hex_j
      have hmemC : (j₀, anc j₀ m a) ∈ C := by
        refine ⟨hj₀_spec.2, fun j hj hbad => ?_⟩
        have hj_le : j ≤ m := le_of_lt (lt_of_lt_of_le hj hj₀_spec.1)
        have hanc_eq : anc j j₀ (anc j₀ m a) = anc j m a := by
          funext i
          dsimp only [anc]
          rw [Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (m - j₀)), ← pow_add,
            show m - j₀ + (j₀ - j) = m - j by omega]
        rw [hanc_eq] at hbad
        exact Nat.find_min hex_j hj ⟨hj_le, hbad⟩
      exact Set.mem_iUnion₂.mpr ⟨(j₀, anc j₀ m a), hmemC, hanc_sub hj₀_spec.1 a hx₀_in⟩
    -- Propiedad 2: interiores `dOpen` disjuntos dos a dos en `𝒞`
    have hC_disj : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Disjoint (dOpen p.1 p.2) (dOpen q.1 q.2) := by
      intro p hp q hq hne
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hnon : (dOpen p.1 p.2 ∩ dOpen q.1 q.2).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_int
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · have hanc := hdisj_or_anc (le_of_lt hlt) hnon
        exact hq.2 p.1 hlt (hanc ▸ hp.1)
      · have hanc := hdisj_or_anc (le_of_eq heq) hnon
        have haeq : p.2 = q.2 := by
          rw [hanc]; ext i; simp [anc, heq]
        exact hne (Prod.ext heq haeq)
      · have hnon' : (dOpen q.1 q.2 ∩ dOpen p.1 p.2).Nonempty := by rwa [Set.inter_comm]
        have hanc := hdisj_or_anc (le_of_lt hgt) hnon'
        exact hp.2 q.1 hgt (hanc ▸ hq.1)
    -- Propiedad 3: estimación por cubo `Q ∈ 𝒞`
    have hC_est : ∀ p ∈ C,
        TINT_DEF_00022_lebesgueMeasure n (Φ '' dClosed p.1 p.2) ≤
          ofReal ((1 + ε) ^ (n + 1)) *
            TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2) w := by
      intro p hp
      obtain ⟨hsubW, xQ, _, hvol_est, hJ_est⟩ := hp.1
      have hopen_eq_closed : TINT_DEF_00022_lebesgueMeasure n (dClosed p.1 p.2) =
          TINT_DEF_00022_lebesgueMeasure n (dOpen p.1 p.2) := by
        change TINT_PRO_00027_lebesgueOuter n _ = TINT_PRO_00027_lebesgueOuter n _
        have hlt : ∀ i : Fin n, (p.2 i : ℝ) / (2 : ℝ) ^ p.1 < ((p.2 i : ℝ) + 1) / (2 : ℝ) ^ p.1 :=
          fun i => div_lt_div_of_pos_right (by linarith) (by positivity)
        rw [TINT_THM_00025_box_vol.1 _ _ (fun i => le_of_lt (hlt i)),
          TINT_THM_00025_box_vol.2.1 _ _ hlt]
      have hopen_meas : dOpen p.1 p.2 ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
        TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))
      have hopen_sub_closed : dOpen p.1 p.2 ⊆ dClosed p.1 p.2 := fun x hx i =>
        ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
      have hconst_int : ofReal (J xQ) * TINT_DEF_00022_lebesgueMeasure n (dOpen p.1 p.2) =
          TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2)
            (fun _ => ofReal (J xQ)) := by
        unfold TINT_DEF_00026_nnIntegralOn
        exact (nnIntegral_const_mul_nnIndicator (TINT_DEF_00022_lebesgueMeasure n)
          (ofReal (J xQ)) hopen_meas).symm
      have hpt_le : ∀ x : Fin n → ℝ,
          ofReal (J xQ) * TINT_DEF_00024_nnIndicator (dOpen p.1 p.2) x ≤
            ofReal (1 + ε) * (w x * TINT_DEF_00024_nnIndicator (dOpen p.1 p.2) x) := by
        intro x
        by_cases hx : x ∈ dOpen p.1 p.2
        · have hxU : x ∈ U := hWU (hsubW (hopen_sub_closed hx))
          rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, mul_one]
          dsimp only [w]
          rw [TINT_DEF_00024_nnIndicator, if_pos hxU, mul_one,
            ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (by linarith),
            ofReal_of_nonneg (abs_nonneg _), finite_mul_finite]
          exact hJ_est x (hopen_sub_closed hx)
        · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, mul_zero, mul_zero]
      have hint_le : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2)
            (fun _ => ofReal (J xQ)) ≤
          ofReal (1 + ε) *
            TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2) w := by
        unfold TINT_DEF_00026_nnIntegralOn
        have h1 := (TINT_PRO_00032_mono_homog_null (TINT_DEF_00022_lebesgueMeasure n) _ _).1 hpt_le
        have hhom := (TINT_PRO_00032_mono_homog_null (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => w x * TINT_DEF_00024_nnIndicator (dOpen p.1 p.2) x)
          (fun x => w x * TINT_DEF_00024_nnIndicator (dOpen p.1 p.2) x)).2.2.1
          (1 + ε) (by linarith)
        exact le_trans h1 (le_of_eq hhom)
      calc TINT_DEF_00022_lebesgueMeasure n (Φ '' dClosed p.1 p.2)
          ≤ ofReal ((1 + ε) ^ n * J xQ) * TINT_DEF_00022_lebesgueMeasure n (dClosed p.1 p.2) := hvol_est
        _ = ofReal ((1 + ε) ^ n) * (ofReal (J xQ) * TINT_DEF_00022_lebesgueMeasure n (dOpen p.1 p.2)) := by
            rw [hopen_eq_closed, ← mul_assoc, ofReal_of_nonneg (by positivity),
              ofReal_of_nonneg (by positivity), ofReal_of_nonneg (abs_nonneg _), finite_mul_finite]
        _ = ofReal ((1 + ε) ^ n) *
              TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2)
                (fun _ => ofReal (J xQ)) := by rw [hconst_int]
        _ ≤ ofReal ((1 + ε) ^ n) * (ofReal (1 + ε) *
              TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2) w) :=
            mul_le_mul' (le_refl _) hint_le
        _ = ofReal ((1 + ε) ^ (n + 1)) *
              TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (dOpen p.1 p.2) w := by
            rw [← mul_assoc, ofReal_of_nonneg (by positivity), ofReal_of_nonneg (by linarith),
              ofReal_of_nonneg (by positivity), finite_mul_finite, ext_finite (pow_succ (1 + ε) n).symm]
    -- Enumeración inyectiva de `C` (subconjunto de `ℕ × (Fin n → ℤ)`, que es numerable)
    have hC_count : C.Countable := Set.to_countable C
    let νw := TINT_COR_00007_inducedMeasure (TINT_DEF_00022_lebesgueMeasure n) hJ_meas
    by_cases hCne : C.Nonempty
    · obtain ⟨seq, hseq_surj⟩ := hC_count.exists_eq_range hCne
      -- Hacemos `seq` sin repeticiones sustituyendo duplicados por `∅`
      let Qs : ℕ → Set (Fin n → ℝ) := fun k =>
        if ∀ j < k, seq j ≠ seq k then dClosed (seq k).1 (seq k).2 else ∅
      let Os : ℕ → Set (Fin n → ℝ) := fun k =>
        if ∀ j < k, seq j ≠ seq k then dOpen (seq k).1 (seq k).2 else ∅
      have hseq_mem : ∀ k, seq k ∈ C := fun k => by rw [hseq_surj]; exact ⟨k, rfl⟩
      have hΦW_cov : Φ '' W ⊆ ⋃ k, Φ '' Qs k := by
        rintro _ ⟨x, hxW, rfl⟩
        obtain ⟨p, hpC, hxp⟩ := Set.mem_iUnion₂.mp (hC_cov hxW)
        rw [hseq_surj] at hpC
        classical
        let k₀ := Nat.find hpC
        have hk₀ : seq k₀ = p := Nat.find_spec hpC
        refine Set.mem_iUnion.mpr ⟨k₀, ⟨x, ?_, rfl⟩⟩
        dsimp only [Qs]
        rw [if_pos (fun j hj hjeq => Nat.find_min hpC hj (hjeq.trans hk₀)), hk₀]
        exact hxp
      have hOs_meas : ∀ k, Os k ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun k => by
        dsimp only [Os]
        split_ifs
        · exact TINT_THM_00025_borel_subset_lebesgue n
            (TINT_DEF_00019_open_mem_borel (isOpenN_openBox _ _))
        · exact (TINT_DEF_00022_lebesgueSigma n).empty_mem
      have hOs_disj : Pairwise (fun i j => Disjoint (Os i) (Os j)) := by
        intro i j hij
        dsimp only [Os]
        split_ifs with hi hj
        · have hne_seq : seq i ≠ seq j := by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact hj i hlt
            · exact (hi j hgt).symm
          exact hC_disj _ (hseq_mem i) _ (hseq_mem j) hne_seq
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.empty_disjoint _
      have hOs_subW : (⋃ k, Os k) ⊆ W := by
        rintro x hx
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        dsimp only [Os] at hxk
        split_ifs at hxk with hk
        · exact (hseq_mem k).1.1 (fun i => ⟨le_of_lt (hxk i).1, le_of_lt (hxk i).2⟩)
        · exact False.elim hxk
      have hk_est : ∀ k, TINT_PRO_00027_lebesgueOuter n (Φ '' Qs k) ≤
          ofReal ((1 + ε) ^ (n + 1)) * νw (Os k) := fun k => by
        dsimp only [Qs, Os]
        split_ifs
        · exact hC_est (seq k) (hseq_mem k)
        · simp [(TINT_PRO_00027_lebesgueOuter n).empty, νw.empty]
      have hW_meas : W ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
        TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hW)
      calc TINT_DEF_00022_lebesgueMeasure n (Φ '' W)
          ≤ TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n (Φ '' Qs k)) :=
            le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hΦW_cov)
              ((TINT_PRO_00027_lebesgueOuter n).iUnion_le _)
        _ ≤ TINT_DEF_00016_extSeries (fun k => ofReal ((1 + ε) ^ (n + 1)) * νw (Os k)) :=
            TINT_THM_00022_mono hk_est
        _ = ofReal ((1 + ε) ^ (n + 1)) * TINT_DEF_00016_extSeries (fun k => νw (Os k)) :=
            TINT_THM_00022_mul_const _ _
        _ = ofReal ((1 + ε) ^ (n + 1)) * νw (⋃ k, Os k) := by
            rw [← νw.iUnion_disjoint Os hOs_meas hOs_disj]
        _ ≤ ofReal ((1 + ε) ^ (n + 1)) * νw W :=
            mul_le_mul' (le_refl _) (TINT_PRO_00026_mono_and_sdiff νw
              ((TINT_DEF_00022_lebesgueSigma n).iUnion_mem Os hOs_meas) hW_meas hOs_subW).2.1
    · have hWemp : W = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hxW
        obtain ⟨p, hpC, _⟩ := Set.mem_iUnion₂.mp (hC_cov hxW)
        exact hCne ⟨p, hpC⟩
      rw [hWemp, Set.image_empty, (TINT_DEF_00022_lebesgueMeasure n).empty]; exact zero_le _
  -- Hacemos `ε → 0`
  cases hval : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W w with
  | posInf => exact le_posInf _
  | finite I hI =>
    cases hL : TINT_DEF_00022_lebesgueMeasure n (Φ '' W) with
    | posInf =>
      have h1 := heps 1 zero_lt_one
      rw [hL, hval, ofReal_of_nonneg (by positivity), finite_mul_finite] at h1
      exact False.elim h1
    | finite L hL0 =>
      -- `L ≤ (1 + ε)^(n+1) * I` para todo `ε > 0` implica `L ≤ I`
      have hle_all : ∀ ε : ℝ, 0 < ε → L ≤ (1 + ε) ^ (n + 1) * I := fun ε hε => by
        have h1 := heps ε hε
        rw [hL, hval, ofReal_of_nonneg (by positivity), finite_mul_finite] at h1
        exact h1
      have hLleI : L ≤ I := by
        by_contra hgt
        push Not at hgt
        have hI0 : 0 < L - I := by linarith
        have htend : Filter.Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (n + 1) * I)
            Filter.atTop (nhds ((1 + 0) ^ (n + 1) * I)) := by
          refine ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow (n + 1)).mul_const I
        rw [add_zero, one_pow, one_mul] at htend
        have hlt_ev := (Metric.tendsto_atTop.mp htend) ((L - I) / 2) (by positivity)
        obtain ⟨k, hk⟩ := hlt_ev
        have hk0 := hk k (le_refl k)
        rw [Real.dist_eq] at hk0
        have hle := hle_all (1 / ((k : ℝ) + 1)) (by positivity)
        linarith [(abs_lt.mp hk0).2]
      exact hLleI

/-- `TINT-THM-00040` (§7.6.3, `choice-use: AC_omega`): Teorema de cambio de variables para
`C¹`-difeomorfismos en `ℝⁿ` — transformación de conjuntos medibles (Parte 1), integral no negativa
(Parte 2) e integral `ℒ¹` (Parte 3). -/
theorem TINT_THM_00040_change_of_variables {n : ℕ} {U V : Set (Fin n → ℝ)}
    {Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hD : TINT_DEF_00033_IsC1Diffeo U V Φ Ψ) :
    (∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets, E ⊆ U →
      Φ '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
      TINT_DEF_00022_lebesgueMeasure n (Φ '' E) =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) E
          (fun x => ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|)) ∧
    (∀ f : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) f →
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun x => f (Φ x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| *
          TINT_DEF_00024_nnIndicator U x) ∧
      TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) V f =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U
          (fun x => f (Φ x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|)) ∧
    (∀ f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
      TINT_DEF_00023_LebesgueMeasurable f →
      let g : (Fin n → ℝ) → TINT_DEF_00015_ExtReal := fun x =>
        TINT_CNV_00002_mulMeasure (f (Φ x))
          (.finite |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|)
      (TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n)
          (fun y => TINT_CNV_00002_mulMeasure (f y) (extIndicator V y)) ↔
        TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) ∧
      (TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n)
          (fun y => TINT_CNV_00002_mulMeasure (f y) (extIndicator V y)) →
        TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure n) V f =
          TINT_DEF_00028_l1IntegralOn (TINT_DEF_00022_lebesgueMeasure n) U g)) := by
  -- Paso 3 para un `C¹`-difeomorfismo genérico: desigualdad superior sobre todo `f ≥ 0` medible
  have hstep3 : ∀ (U' V' : Set (Fin n → ℝ)) (Φ' Ψ' : (Fin n → ℝ) → (Fin n → ℝ)),
      TINT_DEF_00033_IsC1Diffeo U' V' Φ' Ψ' →
      ∀ f : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal,
        TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) f →
        TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
          (fun x => f (Φ' x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ' x)| *
            TINT_DEF_00024_nnIndicator U' x) ∧
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) V' f ≤
          TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U'
            (fun x => f (Φ' x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ' x)|) := by
    intro U' V' Φ' Ψ' hD' f hf
    let J' : (Fin n → ℝ) → ℝ := fun x => |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ' x)|
    let w' : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal :=
      fun x => ofReal (J' x) * TINT_DEF_00024_nnIndicator U' x
    have hw'_meas : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) w' := fun a =>
      TINT_THM_00025_borel_subset_lebesgue n
        (borelMeasurable_of_continuousOnN hD'.openU (continuousOnN_abs_leibnizDet hD'.c1_fwd.2.2)
          (fun _ _ => abs_nonneg _) a)
    -- Paso 3a: extensión de la desigualdad superior a todo medible `E ⊆ U'`
    have hset_le : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets, E ⊆ U' →
        TINT_DEF_00022_lebesgueMeasure n (Φ' '' E) ≤
          TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) E w' := by
      intro E hE hEU'
      obtain ⟨F, hF_spec, hU'_eq⟩ := open_eq_countable_optClosedBoxes hD'.openU
      let K : ℕ → Set (Fin n → ℝ) := fun m => ⋃ j ∈ Finset.range (m + 1), F j
      have hK_comp : ∀ m, TINT_DEF_00018_IsCompactN (K m) := fun m => by
        rw [TINT_THM_00023_heine_borel]
        have hF_comp : ∀ j, TINT_DEF_00018_IsCompactN (F j) := fun j => by
          rcases hF_spec j with hEmp | ⟨a, b, hab, hFeq, _⟩
          · rw [hEmp]; exact isCompactN_empty
          · rw [hFeq]; exact TINT_THM_00023_heine_borel_box a b hab
        have hfin : ∀ S : Finset ℕ, TINT_DEF_00018_IsCompactN (⋃ j ∈ S, F j) := fun S => by
          classical
          refine Finset.induction_on S (by simpa using isCompactN_empty) fun a t ha ih => ?_
          rw [Finset.set_biUnion_insert]
          intro 𝒰 h𝒰 hcov
          obtain ⟨ℱ₁, h1s, h1c⟩ := hF_comp a 𝒰 h𝒰 (Set.Subset.trans Set.subset_union_left hcov)
          obtain ⟨ℱ₂, h2s, h2c⟩ := ih 𝒰 h𝒰 (Set.Subset.trans Set.subset_union_right hcov)
          refine ⟨ℱ₁ ∪ ℱ₂, by rw [Finset.coe_union]; exact Set.union_subset h1s h2s, ?_⟩
          rintro x (hx | hx)
          · obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (h1c hx)
            exact Set.mem_iUnion₂.mpr ⟨W, Finset.mem_union_left _ hW, hxW⟩
          · obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (h2c hx)
            exact Set.mem_iUnion₂.mpr ⟨W, Finset.mem_union_right _ hW, hxW⟩
        exact (TINT_THM_00023_heine_borel _).mp (hfin (Finset.range (m + 1)))
      have hK_subU' : ∀ m, K m ⊆ U' := fun m x hx => by
        obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hx
        rcases hF_spec j with hEmp | ⟨_, _, _, _, hsub⟩
        · rw [hEmp] at hxj; exact False.elim hxj
        · exact hsub hxj
      have hK_meas : ∀ m, K m ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun m =>
        TINT_THM_00025_borel_subset_lebesgue n
          (TINT_DEF_00019_closed_mem_borel ((TINT_THM_00023_heine_borel _).mp (hK_comp m)).1)
      -- Para cada `m`, acotamos `Φ'(E ∩ K m)` mediante un abierto `Vm ⊇ K m` con `J'` acotada en `Vm`
      have hEm_le : ∀ m, TINT_DEF_00022_lebesgueMeasure n (Φ' '' (E ∩ K m)) ≤
          TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (E ∩ K m) w' := by
        intro m
        -- Construimos un abierto `Vm ⊆ U'` tal que `K m ⊆ Vm` y `J' ≤ Mm` en `Vm`
        have hVm : ∃ (Vm : Set (Fin n → ℝ)) (Mm : ℝ),
            TINT_DEF_00018_IsOpenN Vm ∧ K m ⊆ Vm ∧ Vm ⊆ U' ∧ 0 ≤ Mm ∧ ∀ w ∈ Vm, J' w ≤ Mm := by
          classical
          have hball : ∀ z ∈ K m, ∃ r : ℝ, 0 < r ∧
              (∀ w, (∀ i, |w i - z i| < r) → w ∈ U') ∧
              (∀ w, (∀ i, |w i - z i| < r) → |J' w - J' z| < 1) := by
            intro z hz
            obtain ⟨r1, hr1, hb1⟩ := hD'.openU z (hK_subU' m hz)
            obtain ⟨r2, hr2, hb2⟩ := continuousOnN_abs_leibnizDet hD'.c1_fwd.2.2 z (hK_subU' m hz) 1 zero_lt_one
            refine ⟨min r1 r2, lt_min hr1 hr2,
              fun w hw => hb1 fun i => lt_of_lt_of_le (hw i) (min_le_left _ _),
              fun w hw => hb2 w (hb1 fun i => lt_of_lt_of_le (hw i) (min_le_left _ _))
                fun i => lt_of_lt_of_le (hw i) (min_le_right _ _)⟩
          let rOf : (Fin n → ℝ) → ℝ := fun z => if hz : z ∈ K m then (hball z hz).choose else 1
          let ballOf : (Fin n → ℝ) → Set (Fin n → ℝ) := fun z => { w | ∀ i, |w i - z i| < rOf z }
          have hball_open : ∀ z ∈ K m, TINT_DEF_00018_IsOpenN (ballOf z) := fun z hz w hw => by
            by_cases hn : n = 0
            · subst hn; exact ⟨1, zero_lt_one, fun _ _ i => Fin.elim0 i⟩
            · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
                ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
              let ρ := Finset.univ.inf' hne (fun i : Fin n => rOf z - |w i - z i|)
              have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i _ => by linarith [hw i]
              refine ⟨ρ, hρ, fun u hu i => ?_⟩
              have hi : ρ ≤ rOf z - |w i - z i| := Finset.inf'_le _ (Finset.mem_univ i)
              have htri : |u i - z i| ≤ |u i - w i| + |w i - z i| := by
                simpa [sub_add_sub_cancel] using abs_add_le (u i - w i) (w i - z i)
              linarith [hu i]
          let 𝒰 : Set (Set (Fin n → ℝ)) := ballOf '' K m
          obtain ⟨ℱ, hℱsub, hℱcov⟩ := hK_comp m 𝒰
            (by rintro _ ⟨z, hz, rfl⟩; exact hball_open z hz)
            (fun z hz => ⟨ballOf z, ⟨z, hz, rfl⟩, fun i => by
              simp only [rOf, dif_pos hz, sub_self, abs_zero]
              exact (hball z hz).choose_spec.1⟩)
          let cOf : Set (Fin n → ℝ) → Fin n → ℝ := fun W => if h : W ∈ 𝒰 then h.choose else fun _ => 0
          let Vm : Set (Fin n → ℝ) := ⋃ W ∈ ℱ, W
          let Mm : ℝ := ∑ W ∈ ℱ, (J' (cOf W) + 1)
          refine ⟨Vm, Mm, ?_, hℱcov, ?_,
            Finset.sum_nonneg fun W _ => by linarith [abs_nonneg (TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ' (cOf W)))],
            ?_⟩
          · intro w hw
            obtain ⟨W, hWℱ, hwW⟩ := Set.mem_iUnion₂.mp hw
            have hW𝒰 : W ∈ 𝒰 := hℱsub hWℱ
            have hcK : cOf W ∈ K m := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.1
            have hWeq : ballOf (cOf W) = W := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.2
            obtain ⟨r, hr, hb⟩ := hball_open (cOf W) hcK w (hWeq.symm ▸ hwW)
            exact ⟨r, hr, fun u hu => Set.mem_iUnion₂.mpr ⟨W, hWℱ, hWeq ▸ hb hu⟩⟩
          · intro w hw
            obtain ⟨W, hWℱ, hwW⟩ := Set.mem_iUnion₂.mp hw
            have hW𝒰 : W ∈ 𝒰 := hℱsub hWℱ
            have hcK : cOf W ∈ K m := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.1
            have hWeq : ballOf (cOf W) = W := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.2
            rw [← hWeq] at hwW
            have hball_spec := (hball (cOf W) hcK).choose_spec.2.1 w
            simp only [ballOf, rOf, dif_pos hcK, Set.mem_setOf_eq] at hwW
            exact hball_spec hwW
          · intro w hw
            obtain ⟨W, hWℱ, hwW⟩ := Set.mem_iUnion₂.mp hw
            have hW𝒰 : W ∈ 𝒰 := hℱsub hWℱ
            have hcK : cOf W ∈ K m := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.1
            have hWeq : ballOf (cOf W) = W := by dsimp only [cOf]; rw [dif_pos hW𝒰]; exact hW𝒰.choose_spec.2
            rw [← hWeq] at hwW
            simp only [ballOf, rOf, dif_pos hcK, Set.mem_setOf_eq] at hwW
            have hdiff := (hball (cOf W) hcK).choose_spec.2.2 w hwW
            have hJw : J' w ≤ J' (cOf W) + 1 := by linarith [(abs_lt.mp hdiff).2]
            have hleM : J' (cOf W) + 1 ≤ Mm :=
              Finset.single_le_sum (f := fun X => J' (cOf X) + 1)
                (fun X _ => by linarith [abs_nonneg (TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ' (cOf X)))]) hWℱ
            exact le_trans hJw hleM
        obtain ⟨Vm, Mm, hVm_open, hKm_sub_Vm, hVm_sub_U', hMm0, hJ_le_Mm⟩ := hVm
        have hEm_meas : E ∩ K m ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
          (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hK_meas m)
        -- Para cada `ε > 0`, regularidad exterior da un abierto `W ⊆ Vm` con `E ∩ K m ⊆ W` y `λ_n(W \ (E ∩ K m)) < ε`
        have heps_m : ∀ ε : ℝ, 0 < ε →
            TINT_DEF_00022_lebesgueMeasure n (Φ' '' (E ∩ K m)) ≤
              TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (E ∩ K m) w' +
                ofReal (Mm * ε) := by
          intro ε hε
          obtain ⟨W₀, hW₀_open, hEm_sub_W₀, hW₀_diff⟩ :=
            (TINT_THM_00026_regularity_characterization (E ∩ K m)).1.mp hEm_meas ε hε
          let W := W₀ ∩ Vm
          have hW_open : TINT_DEF_00018_IsOpenN W := isOpenN_inter hW₀_open hVm_open
          have hEm_sub_W : E ∩ K m ⊆ W := fun x hx => ⟨hEm_sub_W₀ hx, hKm_sub_Vm hx.2⟩
          have hW_sub_U' : W ⊆ U' := Set.Subset.trans Set.inter_subset_right hVm_sub_U'
          have hW_meas : W ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
            TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hW_open)
          have hdiff_meas : W \ (E ∩ K m) ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
            (TINT_DEF_00022_lebesgueSigma n).sdiff_mem hW_meas hEm_meas
          have hdiff_lt : TINT_DEF_00022_lebesgueMeasure n (W \ (E ∩ K m)) < ofReal ε :=
            lt_of_le_of_lt ((TINT_PRO_00027_lebesgueOuter n).mono
              (Set.sdiff_subset_sdiff_left Set.inter_subset_left)) hW₀_diff
          have hopen_ub := diffeo_open_upper_bound hD' W hW_open hW_sub_U'
          have hW_int_eq : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W
              (fun x => ofReal (J' x)) =
              TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) W w' := by
            unfold TINT_DEF_00026_nnIntegralOn
            congr 1; funext x
            by_cases hx : x ∈ W
            · simp [w', TINT_DEF_00024_nnIndicator, hx, hW_sub_U' hx]
            · simp [w', TINT_DEF_00024_nnIndicator, hx]
          rw [hW_int_eq] at hopen_ub
          let νw := TINT_COR_00007_inducedMeasure (TINT_DEF_00022_lebesgueMeasure n) hw'_meas
          have hW_split : νw W = νw (E ∩ K m) + νw (W \ (E ∩ K m)) := by
            have hWeq : W = (E ∩ K m) ∪ (W \ (E ∩ K m)) := (Set.union_sdiff_cancel hEm_sub_W).symm
            conv_lhs => rw [hWeq]
            exact TINT_PRO_00026_union_disjoint νw hEm_meas hdiff_meas
              (Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1)
          have hdiff_int_le : νw (W \ (E ∩ K m)) ≤ ofReal (Mm * ε) := by
            have hpt : ∀ x, w' x * TINT_DEF_00024_nnIndicator (W \ (E ∩ K m)) x ≤
                ofReal Mm * TINT_DEF_00024_nnIndicator (W \ (E ∩ K m)) x := fun x => by
              by_cases hx : x ∈ W \ (E ∩ K m)
              · rw [TINT_DEF_00024_nnIndicator, if_pos hx, mul_one, mul_one]
                dsimp only [w']
                rw [TINT_DEF_00024_nnIndicator, if_pos (hW_sub_U' hx.1), mul_one,
                  ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hMm0]
                exact hJ_le_Mm x hx.1.2
              · rw [TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero, mul_zero]
            calc νw (W \ (E ∩ K m))
                ≤ TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
                    (fun x => ofReal Mm * TINT_DEF_00024_nnIndicator (W \ (E ∩ K m)) x) :=
                  (TINT_PRO_00032_mono_homog_null (TINT_DEF_00022_lebesgueMeasure n) _ _).1 hpt
              _ = ofReal Mm * TINT_DEF_00022_lebesgueMeasure n (W \ (E ∩ K m)) :=
                  nnIntegral_const_mul_nnIndicator (TINT_DEF_00022_lebesgueMeasure n) (ofReal Mm) hdiff_meas
              _ ≤ ofReal Mm * ofReal ε := mul_le_mul' (le_refl _) (le_of_lt hdiff_lt)
              _ = ofReal (Mm * ε) := by
                  rw [ofReal_of_nonneg hMm0, ofReal_of_nonneg (le_of_lt hε),
                    ofReal_of_nonneg (mul_nonneg hMm0 (le_of_lt hε)), finite_mul_finite]
          calc TINT_DEF_00022_lebesgueMeasure n (Φ' '' (E ∩ K m))
              ≤ TINT_DEF_00022_lebesgueMeasure n (Φ' '' W) :=
                (TINT_PRO_00027_lebesgueOuter n).mono (Set.image_mono hEm_sub_W)
            _ ≤ νw W := hopen_ub
            _ = νw (E ∩ K m) + νw (W \ (E ∩ K m)) := hW_split
            _ ≤ νw (E ∩ K m) + ofReal (Mm * ε) := add_le_add' (le_refl _) hdiff_int_le
        cases hI : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) (E ∩ K m) w' with
        | posInf => exact le_posInf _
        | finite I hI0 =>
          cases hL : TINT_DEF_00022_lebesgueMeasure n (Φ' '' (E ∩ K m)) with
          | posInf =>
            have h1 := heps_m 1 zero_lt_one
            rw [hL, hI, ofReal_of_nonneg (by positivity), finite_add_finite] at h1
            exact False.elim h1
          | finite L hL0 =>
            have hle_all : ∀ ε > 0, L ≤ I + Mm * ε := fun ε hε => by
              have h1 := heps_m ε hε
              rw [hL, hI, ofReal_of_nonneg (mul_nonneg hMm0 (le_of_lt hε)), finite_add_finite] at h1
              exact h1
            by_contra hgt
            push Not at hgt
            have hLI : 0 < L - I := sub_pos.mpr hgt
            have h1 := hle_all ((L - I) / (2 * (Mm + 1))) (by positivity)
            have h2 : Mm * ((L - I) / (2 * (Mm + 1))) < (L - I) / 2 := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (Mm + 1))]
              nlinarith
            linarith
      -- Paso al límite `m → ∞` por continuidad desde abajo (`TINT-PRO-00026`)
      let νw := TINT_COR_00007_inducedMeasure (TINT_DEF_00022_lebesgueMeasure n) hw'_meas
      have hK_mono : Monotone K := monotone_nat_of_le_succ fun m x hx => by
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hxj⟩
      have hK_union : (⋃ m, K m) = U' := by
        rw [hU'_eq]
        ext x; simp only [Set.mem_iUnion, K, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨m, j, _, hxj⟩; exact ⟨j, hxj⟩
        · rintro ⟨j, hxj⟩; exact ⟨j, j, Nat.lt_succ_self j, hxj⟩
      have hEm_union : (⋃ m, E ∩ K m) = E := by
        rw [← Set.inter_iUnion, hK_union, Set.inter_eq_left.mpr hEU']
      have hΦ_union : (⋃ m, Φ' '' (E ∩ K m)) = Φ' '' E := by
        rw [← Set.image_iUnion, hEm_union]
      have hcont1 := TINT_PRO_00026_continuity_from_below (TINT_DEF_00022_lebesgueMeasure n)
        (fun m => Φ' '' (E ∩ K m))
        (fun m => diffeo_preserves_lebesgue hD' ((TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hK_meas m))
          (Set.Subset.trans Set.inter_subset_left hEU'))
        (fun _ _ hle => Set.image_mono (Set.inter_subset_inter_right E (hK_mono hle)))
      have hcont2 := TINT_PRO_00026_continuity_from_below νw
        (fun m => E ∩ K m)
        (fun m => (TINT_DEF_00022_lebesgueSigma n).inter_mem hE (hK_meas m))
        (fun _ _ hle => Set.inter_subset_inter_right E (hK_mono hle))
      rw [hΦ_union] at hcont1
      rw [hEm_union] at hcont2
      change TINT_DEF_00022_lebesgueMeasure n (Φ' '' E) ≤ νw E
      rw [hcont1, hcont2]
      refine nnSup_le ?_
      rintro _ ⟨m, rfl⟩
      exact le_trans (hEm_le m) (le_nnSup ⟨m, rfl⟩)
    -- Paso 3b: extensión de `hset_le` a toda `f ≥ 0` medible mediante `nnIntegral_le_weighted_pullback`
    have hpre_m : ∀ B ∈ (TINT_DEF_00022_lebesgueSigma n).sets, B ⊆ V' →
        U' ∩ Φ' ⁻¹' B ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
      intro B hB hBV
      have hD'_inv : TINT_DEF_00033_IsC1Diffeo V' U' Ψ' Φ' :=
        ⟨hD'.openV, hD'.openU, hD'.invMapsTo, hD'.mapsTo, hD'.right_inv, hD'.left_inv,
          hD'.c1_inv, hD'.c1_fwd⟩
      have hEq : U' ∩ Φ' ⁻¹' B = Ψ' '' B := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨hxU, hxB⟩; exact ⟨Φ' x, hxB, hD'.left_inv x hxU⟩
        · rintro ⟨y, hyB, rfl⟩; exact ⟨hD'.invMapsTo y (hBV hyB), by rwa [hD'.right_inv y (hBV hyB)]⟩
      rw [hEq]
      exact diffeo_preserves_lebesgue hD'_inv hB hBV
    have hU'_m : U' ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hD'.openU)
    have hV'_m : V' ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hD'.openV)
    have hres := nnIntegral_le_weighted_pullback
      (TINT_DEF_00022_lebesgueMeasure n) (TINT_DEF_00022_lebesgueMeasure n)
      U' V' hU'_m hV'_m Φ' Ψ' hD'.mapsTo hD'.invMapsTo hD'.left_inv hD'.right_inv
      hpre_m w' hw'_meas hset_le f hf
    have hfn_eq : (fun x => f (Φ' x) * w' x * TINT_DEF_00024_nnIndicator U' x) =
        fun x => f (Φ' x) * ofReal (J' x) * TINT_DEF_00024_nnIndicator U' x := by
      funext x
      by_cases hx : x ∈ U'
      · simp [w', TINT_DEF_00024_nnIndicator, hx]
      · simp [w', TINT_DEF_00024_nnIndicator, hx]
    have hint_eq : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U'
        (fun x => f (Φ' x) * w' x) =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U'
          (fun x => f (Φ' x) * ofReal (J' x)) := by
      unfold TINT_DEF_00026_nnIntegralOn; rw [hfn_eq]
    rw [hfn_eq] at hres
    rw [hint_eq] at hres
    exact hres
  -- Paso 4: cerramos la igualdad exacta aplicando `hstep3` a `Φ⁻¹ = Ψ : V → U`
  have hD_inv : TINT_DEF_00033_IsC1Diffeo V U Ψ Φ :=
    ⟨hD.openV, hD.openU, hD.invMapsTo, hD.mapsTo, hD.right_inv, hD.left_inv, hD.c1_inv, hD.c1_fwd⟩
  have hpart2 : ∀ f : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) f →
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun x => f (Φ x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| *
          TINT_DEF_00024_nnIndicator U x) ∧
      TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) V f =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U
          (fun x => f (Φ x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|) := by
    intro f hf
    obtain ⟨hgm, hle1⟩ := hstep3 U V Φ Ψ hD f hf
    let g : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal :=
      fun x => f (Φ x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| *
        TINT_DEF_00024_nnIndicator U x
    have hle2 := (hstep3 V U Ψ Φ hD_inv g hgm).2
    have hlhs_eq : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U g =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U
          (fun x => f (Φ x) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|) := by
      unfold TINT_DEF_00026_nnIntegralOn
      congr 1; funext x
      by_cases hx : x ∈ U
      · simp [g, TINT_DEF_00024_nnIndicator, hx]
      · simp [g, TINT_DEF_00024_nnIndicator, hx]
    have hrhs_eq : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) V
        (fun y => g (Ψ y) * ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Ψ y)|) =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) V f := by
      unfold TINT_DEF_00026_nnIntegralOn
      congr 1; funext y
      by_cases hy : y ∈ V
      · have hΨyU : Ψ y ∈ U := hD.invMapsTo y hy
        have hΦΨ : Φ (Ψ y) = y := hD.right_inv y hy
        have hdet := TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD (Ψ y) hΨyU
        rw [hΦΨ] at hdet
        rw [TINT_DEF_00024_nnIndicator, if_pos hy, mul_one]
        dsimp only [g]
        rw [TINT_DEF_00024_nnIndicator, if_pos hΨyU, mul_one, hΦΨ, mul_assoc, hdet.2.2, abs_inv]
        have hprod1 : ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ (Ψ y))| *
            ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ (Ψ y))|⁻¹ = 1 := by
          rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
            finite_mul_finite]
          exact ext_finite (mul_inv_cancel₀ (abs_ne_zero.mpr hdet.2.1))
        rw [hprod1, mul_one]
      · simp [TINT_DEF_00024_nnIndicator, hy]
    rw [hlhs_eq, hrhs_eq] at hle2
    exact ⟨hgm, le_antisymm hle1 hle2⟩
  refine ⟨?_, hpart2, ?_⟩
  · -- Parte 1: conjuntos medibles `E ⊆ U`
    intro E hE hEU
    have hΦE_m := diffeo_preserves_lebesgue hD hE hEU
    have hΦE_sub : Φ '' E ⊆ V := by rintro _ ⟨x, hxE, rfl⟩; exact hD.mapsTo x (hEU hxE)
    have h2 := (hpart2 (TINT_DEF_00024_nnIndicator (Φ '' E)) (nnMeasurable_nnIndicator hΦE_m)).2
    have hlhs : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) V
        (TINT_DEF_00024_nnIndicator (Φ '' E)) =
        TINT_DEF_00022_lebesgueMeasure n (Φ '' E) := by
      unfold TINT_DEF_00026_nnIntegralOn
      have hfn : (fun y => TINT_DEF_00024_nnIndicator (Φ '' E) y * TINT_DEF_00024_nnIndicator V y) =
          fun y => 1 * TINT_DEF_00024_nnIndicator (Φ '' E) y := by
        funext y
        by_cases hy : y ∈ Φ '' E
        · simp [TINT_DEF_00024_nnIndicator, hy, hΦE_sub hy]
        · simp [TINT_DEF_00024_nnIndicator, hy]
      rw [hfn, nnIntegral_const_mul_nnIndicator (TINT_DEF_00022_lebesgueMeasure n) 1 hΦE_m, one_mul]
    have hrhs : TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) U
        (fun x => TINT_DEF_00024_nnIndicator (Φ '' E) (Φ x) *
          ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|) =
        TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure n) E
          (fun x => ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|) := by
      unfold TINT_DEF_00026_nnIntegralOn
      congr 1; funext x
      by_cases hxE : x ∈ E
      · have hxU : x ∈ U := hEU hxE
        have hΦx : Φ x ∈ Φ '' E := ⟨x, hxE, rfl⟩
        simp [TINT_DEF_00024_nnIndicator, hxE, hxU, hΦx]
      · by_cases hxU : x ∈ U
        · have hnot : Φ x ∉ Φ '' E := by
            rintro ⟨z, hzE, hEq⟩
            have hzx : z = x := by
              have h1 := congrArg Ψ hEq
              rw [hD.left_inv z (hEU hzE), hD.left_inv x hxU] at h1
              exact h1
            exact hxE (hzx ▸ hzE)
          simp [TINT_DEF_00024_nnIndicator, hxE, hxU, hnot]
        · simp [TINT_DEF_00024_nnIndicator, hxE, hxU]
    rw [hlhs, hrhs] at h2
    exact ⟨hΦE_m, h2⟩
  · -- Parte 3: versión en `ℒ¹`
    intro f hf g
    have hV_m : V ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hD.openV)
    have hU_m : U ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel hD.openU)
    have hfV_m : TINT_DEF_00023_LebesgueMeasurable
        (fun y => TINT_CNV_00002_mulMeasure (f y) (extIndicator V y)) := by
      have hind_m : TINT_DEF_00023_LebesgueMeasurable (extIndicator V) := by
        have h1 : (fun y => (TINT_DEF_00024_nnIndicator V y).toExtReal) = extIndicator V := by
          funext y; by_cases hy : y ∈ V <;>
            simp [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, hy,
              TINT_DEF_00015_NNExtReal.toExtReal]
        rw [← h1]
        exact nnMeasurable_nnIndicator hV_m
      exact (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf hind_m).2.2.1
    have hfpos_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun y => extPosPart (f y)) :=
      (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf hf).2.2.2.2.1
    have hfneg_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun y => extNegPart (f y)) :=
      (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf hf).2.2.2.2.2.1
    obtain ⟨hgpos_m, hpos_eq⟩ := hpart2 (fun y => extPosPart (f y)) hfpos_m
    obtain ⟨hgneg_m, hneg_eq⟩ := hpart2 (fun y => extNegPart (f y)) hfneg_m
    have hpos_id : (fun x => extPosPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) =
        fun x => extPosPart (f (Φ x)) *
          ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| *
          TINT_DEF_00024_nnIndicator U x := by
      funext x
      by_cases hx : x ∈ U
      · simp only [g, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_pos hx, mul_one]
        cases hfx : f (Φ x) with
        | posInf =>
          have hdet_pos : 0 < |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| :=
            abs_pos.mpr (TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD x hx).2.1
          simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart,
            ne_of_gt hdet_pos, hdet_pos, posInf_mul_finite]
        | negInf =>
          have hdet_pos : 0 < |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| :=
            abs_pos.mpr (TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD x hx).2.1
          simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart,
            hdet_pos]
        | finite r =>
          have hc0 : 0 ≤ |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| := abs_nonneg _
          simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart, mul_one,
            ofReal_of_nonneg hc0]
          exact ext_finite (by
            by_cases hr : 0 ≤ r
            · rw [max_eq_left hr, max_eq_left (mul_nonneg hr hc0)]
            · have hrn : r ≤ 0 := le_of_not_ge hr
              rw [max_eq_right hrn, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hrn hc0), zero_mul])
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
          mul_zero]
        cases g x with
        | posInf => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart]; rfl
        | negInf => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extPosPart]; rfl
        | finite r =>
          simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extPosPart]
          exact ext_finite (max_eq_right (le_refl 0))
    have hneg_id : (fun x => extNegPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) =
        fun x => extNegPart (f (Φ x)) *
          ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| *
          TINT_DEF_00024_nnIndicator U x := by
      funext x
      by_cases hx : x ∈ U
      · simp only [g, extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator,
          if_pos hx, mul_one]
        cases hfx : f (Φ x) with
        | posInf =>
          have hdet_pos : 0 < |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| :=
            abs_pos.mpr (TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD x hx).2.1
          simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart,
            hdet_pos]
        | negInf =>
          have hdet_pos : 0 < |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| :=
            abs_pos.mpr (TINT_LEM_00010_frechet_and_chain.2.2 U V Φ Ψ hD x hx).2.1
          simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart,
            ne_of_gt hdet_pos, hdet_pos, posInf_mul_finite]
        | finite r =>
          have hc0 : 0 ≤ |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)| := abs_nonneg _
          simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart, mul_one,
            ofReal_of_nonneg hc0]
          exact ext_finite (by
            by_cases hr : 0 ≤ r
            · rw [max_eq_right (by linarith : -r ≤ 0),
                max_eq_right (by nlinarith : -(r * |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|) ≤ 0),
                zero_mul]
            · have hrn : r ≤ 0 := le_of_not_ge hr
              rw [max_eq_left (by linarith : 0 ≤ -r),
                max_eq_left (by nlinarith : 0 ≤ -(r * |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat Φ x)|))]
              ring)
      · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
          mul_zero]
        cases g x with
        | posInf => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart]; rfl
        | negInf => simp [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, extNegPart]; rfl
        | finite r =>
          simp only [TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_zero, extNegPart]
          exact ext_finite (max_eq_right (by norm_num))
    have hgU_m : TINT_DEF_00023_LebesgueMeasurable
        (fun x => TINT_CNV_00002_mulMeasure (g x) (extIndicator U x)) := by
      intro a
      by_cases ha : 0 ≤ a
      · have hset : { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a <
            TINT_CNV_00002_mulMeasure (g x) (extIndicator U x) } =
            { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a <
              (extPosPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))).toExtReal } := by
          ext x; simp only [Set.mem_setOf_eq]
          cases TINT_CNV_00002_mulMeasure (g x) (extIndicator U x) with
          | posInf => simp [extPosPart, TINT_DEF_00015_NNExtReal.toExtReal]
          | negInf =>
            simp only [extPosPart, TINT_DEF_00015_NNExtReal.toExtReal]
            constructor
            · intro h; exact False.elim h
            · intro h; exact False.elim (not_lt.mpr ha h)
          | finite r =>
            simp only [extPosPart, TINT_DEF_00015_NNExtReal.toExtReal]
            change a < r ↔ a < max r 0
            constructor
            · intro h; exact lt_of_lt_of_le h (le_max_left r 0)
            · intro h; rcases lt_max_iff.mp h with h1 | h2; exact h1; linarith
        rw [hset]
        have hpos_m' : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
            (fun x => extPosPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) := by
          rw [hpos_id]; exact hgpos_m
        exact hpos_m' a
      · have han : a < 0 := lt_of_not_ge ha
        have hset : { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a <
            TINT_CNV_00002_mulMeasure (g x) (extIndicator U x) } =
            ({ x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite (-a) ≤
              (extNegPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))).toExtReal })ᶜ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
          cases TINT_CNV_00002_mulMeasure (g x) (extIndicator U x) with
          | posInf =>
            simp only [extNegPart, TINT_DEF_00015_NNExtReal.toExtReal]
            constructor
            · intro _ hle; exact not_le.mpr (by linarith : (0 : ℝ) < -a) hle
            · intro _; trivial
          | negInf =>
            simp only [extNegPart, TINT_DEF_00015_NNExtReal.toExtReal]
            constructor
            · intro h; exact False.elim h
            · intro h; exact False.elim (h trivial)
          | finite r =>
            simp only [extNegPart, TINT_DEF_00015_NNExtReal.toExtReal]
            change a < r ↔ ¬ (-a ≤ max (-r) 0)
            constructor
            · intro h hle
              rcases le_max_iff.mp hle with h1 | h2 <;> linarith
            · intro hnot
              by_contra hle; push Not at hle
              exact hnot (le_trans (by linarith : -a ≤ -r) (le_max_left (-r) 0))
        rw [hset]
        have hneg_m' : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
            (fun x => extNegPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) := by
          rw [hneg_id]; exact hgneg_m
        have hge_m : { x : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite (-a) ≤
            (extNegPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))).toExtReal } ∈
            (TINT_DEF_00022_lebesgueSigma n).sets :=
          ((TINT_PRO_00029_ray_equivalences (TINT_DEF_00022_lebesgueSigma n) _).1.mp hneg_m') (-a)
        exact (TINT_DEF_00022_lebesgueSigma n).compl_mem hge_m
    have hpos_V : (fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator V y))) =
        fun y => extPosPart (f y) * TINT_DEF_00024_nnIndicator V y :=
      funext fun y => extPosPart_mulIndicator V (f y) y
    have hneg_V : (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator V y))) =
        fun y => extNegPart (f y) * TINT_DEF_00024_nnIndicator V y :=
      funext fun y => extNegPart_mulIndicator V (f y) y
    have hpe : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
        (fun y => extPosPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator V y))) =
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => extPosPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) := by
      rw [hpos_V, hpos_id]; exact hpos_eq
    have hne : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
        (fun y => extNegPart (TINT_CNV_00002_mulMeasure (f y) (extIndicator V y))) =
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => extNegPart (TINT_CNV_00002_mulMeasure (g x) (extIndicator U x))) := by
      rw [hneg_V, hneg_id]; exact hneg_eq
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨_, hp, hn⟩; exact ⟨hgU_m, hpe ▸ hp, hne ▸ hn⟩
      · rintro ⟨_, hp, hn⟩; exact ⟨hfV_m, hpe.symm ▸ hp, hne.symm ▸ hn⟩
    · intro _
      unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      rw [hpe, hne]

/-! ### `TINT-COR-00013` (§7.6.4, `choice-use: AC_omega`): Coordenadas polares en `ℝ²`, exponencial propia e integral gaussiana -/

/-- Dominio polar `U = (0, +∞) × (-π, π) ⊆ ℝ²`. -/
def TINT_COR_00013_polarU : Set (Fin 2 → ℝ) :=
  { p | 0 < p 0 ∧ -TINT_PRO_00021_pi < p 1 ∧ p 1 < TINT_PRO_00021_pi }

/-- Semieje horizontal no positivo `S = (-∞, 0] × {0} ⊆ ℝ²`. -/
def TINT_COR_00013_polarSlit : Set (Fin 2 → ℝ) :=
  { q | q 0 ≤ 0 ∧ q 1 = 0 }

/-- Codominio polar `V = ℝ² \ S`. -/
def TINT_COR_00013_polarV : Set (Fin 2 → ℝ) :=
  (TINT_COR_00013_polarSlit)ᶜ

/-- Aplicación de coordenadas polares `Φ(r, θ) = (r cos θ, r sin θ)` sobre `TINT_DEF_00013_cos`,
`TINT_DEF_00013_sin` (Capítulo 4). -/
noncomputable def TINT_COR_00013_polarPhi (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 * TINT_DEF_00013_cos (p 1), p 0 * TINT_DEF_00013_sin (p 1)]

/-- Exponencial real propia definida por su serie de potencias `∑' m, t^m / m!`. -/
noncomputable def TINT_COR_00013_exp (t : ℝ) : ℝ :=
  ∑' m : ℕ, t ^ m / (m.factorial : ℝ)

/-! #### Propiedades trigonométricas sobre `(-π, π)` derivadas de `Chapter4/Volterra.lean` -/

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma hasDerivAt_of_local_right_inv {f g : ℝ → ℝ} {d u : ℝ}
    (hcont : ContinuousAt g u) (hf : HasDerivAt f d (g u)) (hd : d ≠ 0)
    (hinv : ∀ᶠ v in nhds u, f (g v) = v) : HasDerivAt g d⁻¹ u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_f := (hasDerivAt_iff_tendsto_slope.mp hf).inv₀ hd
  have hgu_eq : f (g u) = u := hinv.self_of_nhds
  have hne_ev : ∀ᶠ v in nhdsWithin u {u}ᶜ, g v ≠ g u ∧ f (g v) = v := by
    have h1 : ∀ᶠ v in nhdsWithin u {u}ᶜ, f (g v) = v := nhdsWithin_le_nhds hinv
    have h2 : ∀ᶠ v in nhdsWithin u {u}ᶜ, v ≠ u := self_mem_nhdsWithin
    filter_upwards [h1, h2] with v hv hvu
    exact ⟨fun h => hvu (by rw [← hv, h, hgu_eq]), hv⟩
  have hmap : Filter.Tendsto g (nhdsWithin u {u}ᶜ) (nhdsWithin (g u) {g u}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, hne_ev.mono fun _ hv => hv.1⟩
  have hcomp := hslope_f.comp hmap
  refine hcomp.congr' ?_
  filter_upwards [hne_ev] with v ⟨hgne, hfgv⟩
  simp only [Function.comp_def, slope_def_field, hfgv, hgu_eq, inv_div]

private lemma hasDerivAt_sqrt_own {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
  have hcont : ContinuousAt Real.sqrt x := Real.continuous_sqrt.continuousAt
  have hsq : HasDerivAt (fun y : ℝ => y * y) (2 * Real.sqrt x) (Real.sqrt x) := by
    have h1 : HasDerivAt (fun y : ℝ => y * y) (1 * Real.sqrt x + Real.sqrt x * 1) (Real.sqrt x) :=
      (hasDerivAt_id (Real.sqrt x)).mul (hasDerivAt_id (Real.sqrt x))
    have hval : 1 * Real.sqrt x + Real.sqrt x * 1 = 2 * Real.sqrt x := by ring
    rwa [hval] at h1
  have hne : 2 * Real.sqrt x ≠ 0 := ne_of_gt (mul_pos zero_lt_two (Real.sqrt_pos.mpr hx))
  have hinv : ∀ᶠ v in nhds x, Real.sqrt v * Real.sqrt v = v := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact Real.mul_self_sqrt (le_of_lt hv)
  exact hasDerivAt_of_local_right_inv hcont hsq hne hinv

private lemma nnIndicator_of_mem {X : Type*} {A : Set X} {x : X} (hx : x ∈ A) :
    TINT_DEF_00024_nnIndicator A x = 1 := if_pos hx

private lemma nnIndicator_of_not_mem {X : Type*} {A : Set X} {x : X} (hx : x ∉ A) :
    TINT_DEF_00024_nnIndicator A x = 0 := if_neg hx

private lemma sin_neg_own (x : ℝ) : TINT_DEF_00013_sin (-x) = -TINT_DEF_00013_sin x := by
  unfold TINT_DEF_00013_sin
  rw [← tsum_neg]
  congr 1; funext k
  rw [neg_pow x (2 * k + 1), Odd.neg_one_pow ⟨k, rfl⟩]; ring

private lemma cos_neg_own (x : ℝ) : TINT_DEF_00013_cos (-x) = TINT_DEF_00013_cos x := by
  unfold TINT_DEF_00013_cos
  congr 1; funext k
  rw [neg_pow x (2 * k), Even.neg_one_pow ⟨k, two_mul k⟩]; ring

private lemma cos_pos_on_Ioo_neg_half_pi :
    ∀ θ ∈ Set.Ioo (-(TINT_PRO_00021_pi / 2)) (TINT_PRO_00021_pi / 2), 0 < TINT_DEF_00013_cos θ := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  have hpos_nonneg : ∀ θ ∈ Set.Ico 0 (TINT_PRO_00021_pi / 2), 0 < TINT_DEF_00013_cos θ := by
    intro θ hθ
    by_contra hle
    push Not at hle
    have hcos0 : TINT_DEF_00013_cos 0 = 1 := TINT_PRO_00021_deriv.2.2.1
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (by rintro rfl; linarith)
    have hcont : ContinuousOn TINT_DEF_00013_cos (Set.Icc 0 θ) :=
      fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt.continuousWithinAt
    have h0mem : (0 : ℝ) ∈ Set.Icc (TINT_DEF_00013_cos θ) (TINT_DEF_00013_cos 0) := ⟨hle, by linarith⟩
    obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' (le_of_lt hθ_pos) hcont h0mem
    have hc_pos : 0 < c := lt_of_le_of_ne hcIcc.1 (by rintro rfl; linarith)
    have hinf_le : sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } ≤ c :=
      csInf_le ⟨0, fun x hx => le_of_lt hx.1⟩ ⟨hc_pos, hc0⟩
    have hhalf : TINT_PRO_00021_pi / 2 = sInf { x : ℝ | 0 < x ∧ TINT_DEF_00013_cos x = 0 } := by
      unfold TINT_PRO_00021_pi; ring
    linarith [hcIcc.2, hθ.2]
  intro θ hθ
  rcases le_or_gt 0 θ with h0 | hneg
  · exact hpos_nonneg θ ⟨h0, hθ.2⟩
  · rw [← cos_neg_own θ]
    exact hpos_nonneg (-θ) ⟨by linarith, by linarith [hθ.1]⟩

private lemma sin_pos_on_Ioo_zero_pi :
    ∀ θ ∈ Set.Ioo 0 TINT_PRO_00021_pi, 0 < TINT_DEF_00013_sin θ := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  intro θ hθ
  have hshift := (hpi.2.2.2.2.1 (θ - TINT_PRO_00021_pi / 2)).1
  have heq : θ - TINT_PRO_00021_pi / 2 + TINT_PRO_00021_pi / 2 = θ := by ring
  rw [heq] at hshift
  rw [hshift]
  exact cos_pos_on_Ioo_neg_half_pi _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private lemma sin_neg_on_Ioo_neg_pi_zero :
    ∀ θ ∈ Set.Ioo (-TINT_PRO_00021_pi) 0, TINT_DEF_00013_sin θ < 0 := by
  intro θ hθ
  have h := sin_pos_on_Ioo_zero_pi (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [sin_neg_own] at h
  linarith

private lemma cos_strictAntiOn_Icc_zero_pi :
    StrictAntiOn TINT_DEF_00013_cos (Set.Icc 0 TINT_PRO_00021_pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 TINT_PRO_00021_pi)
    (fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(TINT_PRO_00021_deriv.2.2.2.2 t).deriv]
  linarith [sin_pos_on_Ioo_zero_pi t ht]

private lemma sin_strictMonoOn_Icc_half_pi :
    StrictMonoOn TINT_DEF_00013_sin (Set.Icc (-(TINT_PRO_00021_pi / 2)) (TINT_PRO_00021_pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (TINT_PRO_00021_deriv.2.2.2.1 t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(TINT_PRO_00021_deriv.2.2.2.1 t).deriv]
  exact cos_pos_on_Ioo_neg_half_pi t ht

private lemma cos_pi_own : TINT_DEF_00013_cos TINT_PRO_00021_pi = -1 := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  have h := (hpi.2.2.2.2.1 (TINT_PRO_00021_pi / 2)).2
  have heq : TINT_PRO_00021_pi / 2 + TINT_PRO_00021_pi / 2 = TINT_PRO_00021_pi := by ring
  rw [heq, hpi.2.2.2.1] at h
  exact h

private lemma sin_neg_half_pi_own : TINT_DEF_00013_sin (-(TINT_PRO_00021_pi / 2)) = -1 := by
  rw [sin_neg_own, TINT_PRO_00021_pi_and_zeros.2.2.2.1]

/-- Inversa propia de `cos|_{[0, π]}` en `(-1, 1)` con valores en `(0, π)`. -/
private lemma exists_unique_arccos (u : ℝ) (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃! θ : ℝ, θ ∈ Set.Ioo 0 TINT_PRO_00021_pi ∧ TINT_DEF_00013_cos θ = u := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  have hcont : ContinuousOn TINT_DEF_00013_cos (Set.Icc 0 TINT_PRO_00021_pi) :=
    fun t _ => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt.continuousWithinAt
  have hmem : u ∈ Set.Icc (TINT_DEF_00013_cos TINT_PRO_00021_pi) (TINT_DEF_00013_cos 0) := by
    rw [cos_pi_own, TINT_PRO_00021_deriv.2.2.1]
    exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  obtain ⟨θ, hθIcc, hθeq⟩ := intermediate_value_Icc' (le_of_lt hpi.1) hcont hmem
  have hθ0 : 0 < θ := lt_of_le_of_ne hθIcc.1 (by
    rintro rfl; rw [TINT_PRO_00021_deriv.2.2.1] at hθeq; linarith [hu.2])
  have hθpi : θ < TINT_PRO_00021_pi := lt_of_le_of_ne hθIcc.2 (by
    rintro rfl; rw [cos_pi_own] at hθeq; linarith [hu.1])
  refine ⟨θ, ⟨⟨hθ0, hθpi⟩, hθeq⟩, fun θ' ⟨hθ'Ioo, hθ'eq⟩ => ?_⟩
  exact cos_strictAntiOn_Icc_zero_pi.injOn
    ⟨le_of_lt hθ'Ioo.1, le_of_lt hθ'Ioo.2⟩ hθIcc (hθ'eq.trans hθeq.symm)

private noncomputable def arccosOwn (u : ℝ) : ℝ :=
  if hu : u ∈ Set.Ioo (-1 : ℝ) 1 then (exists_unique_arccos u hu).choose else 0

private lemma arccosOwn_spec {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    arccosOwn u ∈ Set.Ioo 0 TINT_PRO_00021_pi ∧ TINT_DEF_00013_cos (arccosOwn u) = u := by
  simp only [arccosOwn, dif_pos hu]
  exact (exists_unique_arccos u hu).choose_spec.1

private lemma arccosOwn_cos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 TINT_PRO_00021_pi) :
    arccosOwn (TINT_DEF_00013_cos θ) = θ := by
  have hu : TINT_DEF_00013_cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1 := cos_strictAntiOn_Icc_zero_pi ⟨le_refl 0, le_of_lt TINT_PRO_00021_pi_and_zeros.1⟩
      ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hθ.1
    have h2 := cos_strictAntiOn_Icc_zero_pi ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
      ⟨le_of_lt TINT_PRO_00021_pi_and_zeros.1, le_refl _⟩ hθ.2
    rw [TINT_PRO_00021_deriv.2.2.1] at h1
    rw [cos_pi_own] at h2
    exact ⟨h2, h1⟩
  have hspec := arccosOwn_spec hu
  exact cos_strictAntiOn_Icc_zero_pi.injOn
    ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hspec.2

private lemma hasDerivAt_arccosOwn {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt arccosOwn (-(1 / Real.sqrt (1 - u ^ 2))) u := by
  have hspec := arccosOwn_spec hu
  have hsin_pos : 0 < TINT_DEF_00013_sin (arccosOwn u) := sin_pos_on_Ioo_zero_pi _ hspec.1
  have hsin_eq : TINT_DEF_00013_sin (arccosOwn u) = Real.sqrt (1 - u ^ 2) := by
    have hpyth := (TINT_PRO_00021_pythagorean (arccosOwn u)).1
    rw [hspec.2] at hpyth
    have hsq : (TINT_DEF_00013_sin (arccosOwn u)) ^ 2 = 1 - u ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (le_of_lt hsin_pos)]
  have hcont_at : ContinuousAt arccosOwn u := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let θ := arccosOwn u
    let θ₁ := max (θ / 2) (θ - ε / 2)
    let θ₂ := min ((θ + TINT_PRO_00021_pi) / 2) (θ + ε / 2)
    have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le (by linarith [hspec.1.1]) (le_max_left _ _)
    have hθ₁_lt : θ₁ < θ := max_lt (by linarith [hspec.1.1]) (by linarith)
    have hθ₂_gt : θ < θ₂ := lt_min (by linarith [hspec.1.2]) (by linarith)
    have hθ₂_lt : θ₂ < TINT_PRO_00021_pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [hspec.1.2])
    have hu₁ : u < TINT_DEF_00013_cos θ₁ := by
      rw [← hspec.2]
      exact cos_strictAntiOn_Icc_zero_pi ⟨le_of_lt hθ₁_pos, le_of_lt (lt_trans hθ₁_lt hspec.1.2)⟩
        ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩ hθ₁_lt
    have hu₂ : TINT_DEF_00013_cos θ₂ < u := by
      rw [← hspec.2]
      exact cos_strictAntiOn_Icc_zero_pi ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩
        ⟨le_of_lt (lt_trans hspec.1.1 hθ₂_gt), le_of_lt hθ₂_lt⟩ hθ₂_gt
    let δ := min (min (TINT_DEF_00013_cos θ₁ - u) (u - TINT_DEF_00013_cos θ₂)) (min (1 - u) (u + 1))
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hu.2]) (by linarith [hu.1]))
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hvIoo : v ∈ Set.Ioo (-1 : ℝ) 1 := by
      have h1 : |v - u| < 1 - u := lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : |v - u| < u + 1 := lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h1).2]⟩
    have hv1 : v < TINT_DEF_00013_cos θ₁ := by
      have := lt_of_lt_of_le hv (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [(abs_lt.mp this).2]
    have hv2 : TINT_DEF_00013_cos θ₂ < v := by
      have := lt_of_lt_of_le hv (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith [(abs_lt.mp this).1]
    have hvs := arccosOwn_spec hvIoo
    have hlt1 : θ₁ < arccosOwn v := by
      by_contra hle; push Not at hle
      have hc := cos_strictAntiOn_Icc_zero_pi.antitoneOn
        ⟨le_of_lt hvs.1.1, le_of_lt hvs.1.2⟩ ⟨le_of_lt hθ₁_pos, le_of_lt (lt_trans hθ₁_lt hspec.1.2)⟩ hle
      linarith [hvs.2]
    have hlt2 : arccosOwn v < θ₂ := by
      by_contra hle; push Not at hle
      have hc := cos_strictAntiOn_Icc_zero_pi.antitoneOn
        ⟨le_of_lt (lt_trans hspec.1.1 hθ₂_gt), le_of_lt hθ₂_lt⟩ ⟨le_of_lt hvs.1.1, le_of_lt hvs.1.2⟩ hle
      linarith [hvs.2]
    have hθ₁_ge : θ - ε / 2 ≤ θ₁ := le_max_right _ _
    have hθ₂_le : θ₂ ≤ θ + ε / 2 := min_le_right _ _
    rw [abs_lt]; constructor <;> linarith
  have hright_inv : ∀ᶠ v in nhds u, TINT_DEF_00013_cos (arccosOwn v) = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (arccosOwn_spec hv).2
  have hd_cos : HasDerivAt TINT_DEF_00013_cos (-TINT_DEF_00013_sin (arccosOwn u)) (arccosOwn u) :=
    TINT_PRO_00021_deriv.2.2.2.2 (arccosOwn u)
  have hne : -TINT_DEF_00013_sin (arccosOwn u) ≠ 0 := by linarith
  have hinv := hasDerivAt_of_local_right_inv hcont_at hd_cos hne hright_inv
  have hval : (-TINT_DEF_00013_sin (arccosOwn u))⁻¹ = -(1 / Real.sqrt (1 - u ^ 2)) := by
    rw [hsin_eq]; ring
  rwa [hval] at hinv

/-- Inversa propia de `sin|_{[-π/2, π/2]}` en `(-1, 1)` con valores en `(-π/2, π/2)`. -/
private lemma exists_unique_arcsin (u : ℝ) (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃! θ : ℝ, θ ∈ Set.Ioo (-(TINT_PRO_00021_pi / 2)) (TINT_PRO_00021_pi / 2) ∧ TINT_DEF_00013_sin θ = u := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  have hcont : ContinuousOn TINT_DEF_00013_sin (Set.Icc (-(TINT_PRO_00021_pi / 2)) (TINT_PRO_00021_pi / 2)) :=
    fun t _ => (TINT_PRO_00021_deriv.2.2.2.1 t).continuousAt.continuousWithinAt
  have hmem : u ∈ Set.Icc (TINT_DEF_00013_sin (-(TINT_PRO_00021_pi / 2)))
      (TINT_DEF_00013_sin (TINT_PRO_00021_pi / 2)) := by
    rw [sin_neg_half_pi_own, hpi.2.2.2.1]
    exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  obtain ⟨θ, hθIcc, hθeq⟩ := intermediate_value_Icc (by linarith [hpi.1]) hcont hmem
  have hθ1 : -(TINT_PRO_00021_pi / 2) < θ := lt_of_le_of_ne hθIcc.1 (by
    rintro rfl; rw [sin_neg_half_pi_own] at hθeq; linarith [hu.1])
  have hθ2 : θ < TINT_PRO_00021_pi / 2 := lt_of_le_of_ne hθIcc.2 (by
    rintro rfl; rw [hpi.2.2.2.1] at hθeq; linarith [hu.2])
  refine ⟨θ, ⟨⟨hθ1, hθ2⟩, hθeq⟩, fun θ' ⟨hθ'Ioo, hθ'eq⟩ => ?_⟩
  exact sin_strictMonoOn_Icc_half_pi.injOn
    ⟨le_of_lt hθ'Ioo.1, le_of_lt hθ'Ioo.2⟩ hθIcc (hθ'eq.trans hθeq.symm)

private noncomputable def arcsinOwn (u : ℝ) : ℝ :=
  if hu : u ∈ Set.Ioo (-1 : ℝ) 1 then (exists_unique_arcsin u hu).choose else 0

private lemma arcsinOwn_spec {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    arcsinOwn u ∈ Set.Ioo (-(TINT_PRO_00021_pi / 2)) (TINT_PRO_00021_pi / 2) ∧
    TINT_DEF_00013_sin (arcsinOwn u) = u := by
  simp only [arcsinOwn, dif_pos hu]
  exact (exists_unique_arcsin u hu).choose_spec.1

private lemma hasDerivAt_arcsinOwn {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt arcsinOwn (1 / Real.sqrt (1 - u ^ 2)) u := by
  have hspec := arcsinOwn_spec hu
  have hcos_pos : 0 < TINT_DEF_00013_cos (arcsinOwn u) := cos_pos_on_Ioo_neg_half_pi _ hspec.1
  have hcos_eq : TINT_DEF_00013_cos (arcsinOwn u) = Real.sqrt (1 - u ^ 2) := by
    have hpyth := (TINT_PRO_00021_pythagorean (arcsinOwn u)).1
    rw [hspec.2] at hpyth
    have hsq : (TINT_DEF_00013_cos (arcsinOwn u)) ^ 2 = 1 - u ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (le_of_lt hcos_pos)]
  have hcont_at : ContinuousAt arcsinOwn u := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let θ := arcsinOwn u
    let θ₁ := max ((θ - TINT_PRO_00021_pi / 2) / 2) (θ - ε / 2)
    let θ₂ := min ((θ + TINT_PRO_00021_pi / 2) / 2) (θ + ε / 2)
    have hθ₁_gt : -(TINT_PRO_00021_pi / 2) < θ₁ :=
      lt_of_lt_of_le (by linarith [hspec.1.1]) (le_max_left _ _)
    have hθ₁_lt : θ₁ < θ := max_lt (by linarith [hspec.1.1]) (by linarith)
    have hθ₂_gt : θ < θ₂ := lt_min (by linarith [hspec.1.2]) (by linarith)
    have hθ₂_lt : θ₂ < TINT_PRO_00021_pi / 2 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hspec.1.2])
    have hu₁ : TINT_DEF_00013_sin θ₁ < u := by
      rw [← hspec.2]
      exact sin_strictMonoOn_Icc_half_pi ⟨le_of_lt hθ₁_gt, le_of_lt (lt_trans hθ₁_lt hspec.1.2)⟩
        ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩ hθ₁_lt
    have hu₂ : u < TINT_DEF_00013_sin θ₂ := by
      rw [← hspec.2]
      exact sin_strictMonoOn_Icc_half_pi ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩
        ⟨le_of_lt (lt_trans hspec.1.1 hθ₂_gt), le_of_lt hθ₂_lt⟩ hθ₂_gt
    let δ := min (min (u - TINT_DEF_00013_sin θ₁) (TINT_DEF_00013_sin θ₂ - u)) (min (1 - u) (u + 1))
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hu.2]) (by linarith [hu.1]))
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hvIoo : v ∈ Set.Ioo (-1 : ℝ) 1 := by
      have h1 : |v - u| < 1 - u := lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : |v - u| < u + 1 := lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h1).2]⟩
    have hv1 : TINT_DEF_00013_sin θ₁ < v := by
      have := lt_of_lt_of_le hv (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [(abs_lt.mp this).1]
    have hv2 : v < TINT_DEF_00013_sin θ₂ := by
      have := lt_of_lt_of_le hv (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith [(abs_lt.mp this).2]
    have hvs := arcsinOwn_spec hvIoo
    have hlt1 : θ₁ < arcsinOwn v := by
      by_contra hle; push Not at hle
      have hc := sin_strictMonoOn_Icc_half_pi.monotoneOn
        ⟨le_of_lt hvs.1.1, le_of_lt hvs.1.2⟩ ⟨le_of_lt hθ₁_gt, le_of_lt (lt_trans hθ₁_lt hspec.1.2)⟩ hle
      linarith [hvs.2]
    have hlt2 : arcsinOwn v < θ₂ := by
      by_contra hle; push Not at hle
      have hc := sin_strictMonoOn_Icc_half_pi.monotoneOn
        ⟨le_of_lt (lt_trans hspec.1.1 hθ₂_gt), le_of_lt hθ₂_lt⟩ ⟨le_of_lt hvs.1.1, le_of_lt hvs.1.2⟩ hle
      linarith [hvs.2]
    have hθ₁_ge : θ - ε / 2 ≤ θ₁ := le_max_right _ _
    have hθ₂_le : θ₂ ≤ θ + ε / 2 := min_le_right _ _
    rw [abs_lt]; constructor <;> linarith
  have hright_inv : ∀ᶠ v in nhds u, TINT_DEF_00013_sin (arcsinOwn v) = v := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (arcsinOwn_spec hv).2
  have hd_sin : HasDerivAt TINT_DEF_00013_sin (TINT_DEF_00013_cos (arcsinOwn u)) (arcsinOwn u) :=
    TINT_PRO_00021_deriv.2.2.2.1 (arcsinOwn u)
  have hinv := hasDerivAt_of_local_right_inv hcont_at hd_sin (ne_of_gt hcos_pos) hright_inv
  have hval : (TINT_DEF_00013_cos (arcsinOwn u))⁻¹ = 1 / Real.sqrt (1 - u ^ 2) := by
    rw [hcos_eq, one_div]
  rwa [hval] at hinv

/-- Inversa explícita de coordenadas polares `Ψ : V → U`. -/
noncomputable def TINT_COR_00013_polarPsi (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let r := Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)
  ![r, if 0 < q 1 then arccosOwn (q 0 / r)
       else if q 1 < 0 then -arccosOwn (q 0 / r)
       else arcsinOwn (q 1 / r)]

/-- Derivadas parciales exactas de la inversa polar `Ψ` en `V = ℝ² \ (-∞, 0] × {0}`. -/
private lemma polar_psi_part
    (hleft_inv : ∀ p ∈ TINT_COR_00013_polarU,
      TINT_COR_00013_polarPsi (TINT_COR_00013_polarPhi p) = p) :
    ∀ q ∈ TINT_COR_00013_polarV,
      let r := Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)
      let r2 := (q 0) ^ 2 + (q 1) ^ 2
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPsi q 0 0 (q 0 / r) ∧
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPsi q 0 1 (q 1 / r) ∧
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPsi q 1 0 (-(q 1) / r2) ∧
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPsi q 1 1 (q 0 / r2) := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  intro q hq
  simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
    Set.mem_setOf_eq, not_and_or, not_le] at hq
  let r2 := (q 0) ^ 2 + (q 1) ^ 2
  let r := Real.sqrt r2
  have hr2_pos : 0 < r2 := by
    rcases hq with h0 | h1
    · positivity
    · have : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero h1; positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt (le_of_lt hr2_pos)
  have hr_dx : HasDerivAt (fun t : ℝ => Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2)) (q 0 / r) 0 := by
    have hinner : HasDerivAt (fun t : ℝ => (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have h1sq : HasDerivAt (fun t : ℝ => (q 0 + t) ^ 2) (2 * q 0) 0 := by
        have hm : HasDerivAt (fun t : ℝ => (q 0 + t) * (q 0 + t)) (1 * (q 0 + 0) + (q 0 + 0) * 1) 0 := h1.mul h1
        have hfn : (fun t : ℝ => (q 0 + t) * (q 0 + t)) = fun t => (q 0 + t) ^ 2 := funext fun t => (sq _).symm
        have hv : 1 * (q 0 + 0) + (q 0 + 0) * 1 = 2 * q 0 := by ring
        rwa [hfn, hv] at hm
      exact h1sq.add_const ((q 1) ^ 2)
    have hsq0 : HasDerivAt Real.sqrt (2 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2))⁻¹ ((q 0 + 0) ^ 2 + (q 1) ^ 2) :=
      hasDerivAt_sqrt_own (by simpa [r2] using hr2_pos)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2))
        ((2 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2))⁻¹ * (2 * q 0)) 0 := hsq0.comp (0 : ℝ) hinner
    have hval : (2 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2))⁻¹ * (2 * q 0) = q 0 / r := by
      simp only [add_zero]; change (2 * r)⁻¹ * (2 * q 0) = q 0 / r
      field_simp [ne_of_gt hr_pos]
    rwa [hval] at hsq
  have hr_dy : HasDerivAt (fun t : ℝ => Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2)) (q 1 / r) 0 := by
    have hinner : HasDerivAt (fun t : ℝ => (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have h1sq : HasDerivAt (fun t : ℝ => (q 1 + t) ^ 2) (2 * q 1) 0 := by
        have hm : HasDerivAt (fun t : ℝ => (q 1 + t) * (q 1 + t)) (1 * (q 1 + 0) + (q 1 + 0) * 1) 0 := h1.mul h1
        have hfn : (fun t : ℝ => (q 1 + t) * (q 1 + t)) = fun t => (q 1 + t) ^ 2 := funext fun t => (sq _).symm
        have hv : 1 * (q 1 + 0) + (q 1 + 0) * 1 = 2 * q 1 := by ring
        rwa [hfn, hv] at hm
      exact h1sq.const_add ((q 0) ^ 2)
    have hsq0 : HasDerivAt Real.sqrt (2 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2))⁻¹ ((q 0) ^ 2 + (q 1 + 0) ^ 2) :=
      hasDerivAt_sqrt_own (by simpa [r2] using hr2_pos)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
        ((2 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2))⁻¹ * (2 * q 1)) 0 := hsq0.comp (0 : ℝ) hinner
    have hval : (2 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2))⁻¹ * (2 * q 1) = q 1 / r := by
      simp only [add_zero]; change (2 * r)⁻¹ * (2 * q 1) = q 1 / r
      field_simp [ne_of_gt hr_pos]
    rwa [hval] at hsq
  have hθ_xpos : ∀ w : Fin 2 → ℝ, 0 < w 0 →
      TINT_COR_00013_polarPsi w 1 = arcsinOwn (w 1 / Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2)) := by
    intro w hw0
    let rw_ := Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2)
    have hrw_pos : 0 < rw_ := Real.sqrt_pos.mpr (by positivity)
    have hu : w 1 / rw_ ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hlt : |w 1| < rw_ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      rw [Set.mem_Ioo, div_lt_one hrw_pos, lt_div_iff₀ hrw_pos, neg_one_mul]
      exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    have hspec := arcsinOwn_spec hu
    have hcos_eq : TINT_DEF_00013_cos (arcsinOwn (w 1 / rw_)) = w 0 / rw_ := by
      have hpos := cos_pos_on_Ioo_neg_half_pi _ hspec.1
      have hpyth := (TINT_PRO_00021_pythagorean (arcsinOwn (w 1 / rw_))).1
      rw [hspec.2] at hpyth
      have hrw_sq : rw_ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := Real.sq_sqrt (by positivity)
      have hsq : (TINT_DEF_00013_cos (arcsinOwn (w 1 / rw_))) ^ 2 = (w 0 / rw_) ^ 2 := by
        have : 1 - (w 1 / rw_) ^ 2 = (w 0 / rw_) ^ 2 := by field_simp [ne_of_gt hrw_pos]; linarith
        linarith
      nlinarith [div_pos hw0 hrw_pos]
    have hΦ_eq : TINT_COR_00013_polarPhi ![rw_, arcsinOwn (w 1 / rw_)] = w := by
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [TINT_COR_00013_polarPhi, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hcos_eq]; field_simp [ne_of_gt hrw_pos]
      · simp only [TINT_COR_00013_polarPhi, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hspec.2]; field_simp [ne_of_gt hrw_pos]
    have hmemU : ![rw_, arcsinOwn (w 1 / rw_)] ∈ TINT_COR_00013_polarU :=
      ⟨by simpa using hrw_pos,
       by simpa using lt_trans (by linarith [hpi.1] : -TINT_PRO_00021_pi < -(TINT_PRO_00021_pi / 2)) hspec.1.1,
       by simpa using lt_trans hspec.1.2 (by linarith [hpi.1] : TINT_PRO_00021_pi / 2 < TINT_PRO_00021_pi)⟩
    have hback := hleft_inv _ hmemU
    rw [hΦ_eq] at hback
    exact congrFun hback 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 0 k) 0) =
        fun t => Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2) := by
      funext t; simp [TINT_COR_00013_polarPsi, TINT_DEF_00032_stdBasis]
    unfold TINT_DEF_00033_HasPartialDerivAt; rw [hfn]; exact hr_dx
  · have hfn : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 1 k) 0) =
        fun t => Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2) := by
      funext t; simp [TINT_COR_00013_polarPsi, TINT_DEF_00032_stdBasis]
    unfold TINT_DEF_00033_HasPartialDerivAt; rw [hfn]; exact hr_dy
  · rcases lt_trichotomy (q 1) 0 with hyneg | hy0 | hypos
    · have hu : q 0 / r ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hlt : |q 0| < r := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hquot : HasDerivAt (fun t : ℝ => (q 0 + t) / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2))
          ((q 1) ^ 2 / (r * r2)) 0 := by
        have hd0 : HasDerivAt (fun t : ℝ => (q 0 + t) / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2))
            ((1 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2) - (q 0 + 0) * (q 0 / r)) /
              (Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2)) ^ 2) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).div hr_dx (by simpa [r, r2] using ne_of_gt hr_pos)
        have hval : (1 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2) - (q 0 + 0) * (q 0 / r)) /
            (Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2)) ^ 2 = (q 1) ^ 2 / (r * r2) := by
          simp only [add_zero]; change (1 * r - q 0 * (q 0 / r)) / r ^ 2 = (q 1) ^ 2 / (r * r2)
          field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos]; nlinarith [hr_sq]
        rwa [hval] at hd0
      have harc : HasDerivAt arccosOwn (-(1 / Real.sqrt (1 - (q 0 / r) ^ 2)))
          ((q 0 + 0) / Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2)) := by
        simpa [r, r2] using hasDerivAt_arccosOwn hu
      have hcomp := (harc.comp (0 : ℝ) hquot).neg
      have hsqrt : Real.sqrt (1 - (q 0 / r) ^ 2) = -(q 1) / r := by
        have h1 : 1 - (q 0 / r) ^ 2 = (-(q 1) / r) ^ 2 := by field_simp [ne_of_gt hr_pos]; linarith
        rw [h1, Real.sqrt_sq (by exact div_nonneg (by linarith) (le_of_lt hr_pos))]
      have hval : -(-(1 / Real.sqrt (1 - (q 0 / r) ^ 2)) * ((q 1) ^ 2 / (r * r2))) = -(q 1) / r2 := by
        rw [hsqrt]; field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos, ne_of_lt hyneg]
      rw [hval] at hcomp
      have heq_fn : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 0 k) 1) =
          fun t => -arccosOwn ((q 0 + t) / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2)) := by
        funext t
        simp only [TINT_COR_00013_polarPsi, TINT_DEF_00032_stdBasis, Fin.isValue, ite_true,
          Fin.reduceEq, ite_false, mul_zero, add_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          if_neg (not_lt.mpr (le_of_lt hyneg)), if_pos hyneg]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [heq_fn]; exact hcomp
    · have hxpos : 0 < q 0 := hq.resolve_right (by simp [hy0])
      have hev : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 0 k) 1) =ᶠ[nhds 0]
          fun t => arcsinOwn (0 / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hxpos] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hwt0 : 0 < (fun k => q k + t * TINT_DEF_00032_stdBasis 0 k) 0 := by
          simp only [TINT_DEF_00032_stdBasis, ite_true, mul_one]; linarith [(abs_lt.mp ht).1]
        rw [hθ_xpos _ hwt0]
        simp [TINT_DEF_00032_stdBasis, hy0]
      have hconst : HasDerivAt (fun _ : ℝ => arcsinOwn 0) 0 0 := hasDerivAt_const 0 _
      unfold TINT_DEF_00033_HasPartialDerivAt
      rw [hy0, neg_zero, zero_div]
      exact hconst.congr_of_eventuallyEq (by simpa [zero_div] using hev)
    · have hu : q 0 / r ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hlt : |q 0| < r := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hquot : HasDerivAt (fun t : ℝ => (q 0 + t) / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2))
          ((q 1) ^ 2 / (r * r2)) 0 := by
        have hd0 : HasDerivAt (fun t : ℝ => (q 0 + t) / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2))
            ((1 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2) - (q 0 + 0) * (q 0 / r)) /
              (Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2)) ^ 2) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).div hr_dx (by simpa [r, r2] using ne_of_gt hr_pos)
        have hval : (1 * Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2) - (q 0 + 0) * (q 0 / r)) /
            (Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2)) ^ 2 = (q 1) ^ 2 / (r * r2) := by
          simp only [add_zero]; change (1 * r - q 0 * (q 0 / r)) / r ^ 2 = (q 1) ^ 2 / (r * r2)
          field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos]; nlinarith [hr_sq]
        rwa [hval] at hd0
      have harc : HasDerivAt arccosOwn (-(1 / Real.sqrt (1 - (q 0 / r) ^ 2)))
          ((q 0 + 0) / Real.sqrt ((q 0 + 0) ^ 2 + (q 1) ^ 2)) := by
        simpa [r, r2] using hasDerivAt_arccosOwn hu
      have hcomp := harc.comp (0 : ℝ) hquot
      have hsqrt : Real.sqrt (1 - (q 0 / r) ^ 2) = q 1 / r := by
        have h1 : 1 - (q 0 / r) ^ 2 = (q 1 / r) ^ 2 := by field_simp [ne_of_gt hr_pos]; linarith
        rw [h1, Real.sqrt_sq (by exact div_nonneg (le_of_lt hypos) (le_of_lt hr_pos))]
      have hval : -(1 / Real.sqrt (1 - (q 0 / r) ^ 2)) * ((q 1) ^ 2 / (r * r2)) = -(q 1) / r2 := by
        rw [hsqrt]; field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos, ne_of_gt hypos]
      rw [hval] at hcomp
      have heq_fn : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 0 k) 1) =
          fun t => arccosOwn ((q 0 + t) / Real.sqrt ((q 0 + t) ^ 2 + (q 1) ^ 2)) := by
        funext t
        simp only [TINT_COR_00013_polarPsi, TINT_DEF_00032_stdBasis, Fin.isValue, ite_true,
          Fin.reduceEq, ite_false, mul_zero, add_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          if_pos hypos]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [heq_fn]; exact hcomp
  · rcases lt_trichotomy (q 1) 0 with hyneg | hy0 | hypos
    · have hu : q 0 / r ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hlt : |q 0| < r := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hquot : HasDerivAt (fun t : ℝ => q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
          (-(q 0 * q 1) / (r * r2)) 0 := by
        have hd0 : HasDerivAt (fun t : ℝ => q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
            ((0 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2) - q 0 * (q 1 / r)) /
              (Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) ^ 2) 0 :=
          (hasDerivAt_const (0 : ℝ) (q 0)).div hr_dy (by simpa [r, r2] using ne_of_gt hr_pos)
        have hval : (0 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2) - q 0 * (q 1 / r)) /
            (Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) ^ 2 = -(q 0 * q 1) / (r * r2) := by
          simp only [add_zero]; change (0 * r - q 0 * (q 1 / r)) / r ^ 2 = -(q 0 * q 1) / (r * r2)
          rw [hr_sq]; field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos]; ring
        rwa [hval] at hd0
      have harc : HasDerivAt arccosOwn (-(1 / Real.sqrt (1 - (q 0 / r) ^ 2)))
          (q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) := by
        simpa [r, r2] using hasDerivAt_arccosOwn hu
      have hcomp := (harc.comp (0 : ℝ) hquot).neg
      have hsqrt : Real.sqrt (1 - (q 0 / r) ^ 2) = -(q 1) / r := by
        have h1 : 1 - (q 0 / r) ^ 2 = (-(q 1) / r) ^ 2 := by field_simp [ne_of_gt hr_pos]; linarith
        rw [h1, Real.sqrt_sq (by exact div_nonneg (by linarith) (le_of_lt hr_pos))]
      have hval : -(-(1 / Real.sqrt (1 - (q 0 / r) ^ 2)) * (-(q 0 * q 1) / (r * r2))) = q 0 / r2 := by
        rw [hsqrt]; field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos, ne_of_lt hyneg]
      rw [hval] at hcomp
      have hev : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 1 k) 1) =ᶠ[nhds 0]
          fun t => -arccosOwn (q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < -(q 1))] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hlt0 : q 1 + t < 0 := by linarith [(abs_lt.mp ht).2]
        simp only [TINT_COR_00013_polarPsi, TINT_DEF_00032_stdBasis, Fin.isValue, ite_true,
          Fin.reduceEq, ite_false, mul_zero, add_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          if_neg (not_lt.mpr (le_of_lt hlt0)), if_pos hlt0]
      unfold TINT_DEF_00033_HasPartialDerivAt
      exact hcomp.congr_of_eventuallyEq hev
    · have hxpos : 0 < q 0 := hq.resolve_right (by simp [hy0])
      have hr_eq : r = q 0 := by
        dsimp only [r, r2]; rw [hy0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (le_of_lt hxpos)]
      have hu : q 1 / r ∈ Set.Ioo (-1 : ℝ) 1 := by rw [hy0, zero_div]; exact ⟨by norm_num, by norm_num⟩
      have hquot : HasDerivAt (fun t : ℝ => (q 1 + t) / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
          (1 / q 0) 0 := by
        have hd0 : HasDerivAt (fun t : ℝ => (q 1 + t) / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
            ((1 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2) - (q 1 + 0) * (q 1 / r)) /
              (Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) ^ 2) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).div hr_dy (by simpa [r, r2] using ne_of_gt hr_pos)
        have hval : (1 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2) - (q 1 + 0) * (q 1 / r)) /
            (Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) ^ 2 = 1 / q 0 := by
          simp only [add_zero]; change (1 * r - q 1 * (q 1 / r)) / r ^ 2 = 1 / q 0
          rw [hy0, hr_eq]; field_simp [ne_of_gt hxpos]; ring
        rwa [hval] at hd0
      have harc : HasDerivAt arcsinOwn (1 / Real.sqrt (1 - (q 1 / r) ^ 2))
          ((q 1 + 0) / Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) := by
        simpa [r, r2] using hasDerivAt_arcsinOwn hu
      have hcomp := harc.comp (0 : ℝ) hquot
      have hval : 1 / Real.sqrt (1 - (q 1 / r) ^ 2) * (1 / q 0) = q 0 / r2 := by
        dsimp only [r2]; rw [hy0, zero_div]; simp [sq]
      rw [hval] at hcomp
      have heq_fn : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 1 k) 1) =
          fun t => arcsinOwn ((q 1 + t) / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2)) := by
        funext t
        have hwt0 : 0 < (fun k => q k + t * TINT_DEF_00032_stdBasis 1 k) 0 := by
          simp only [TINT_DEF_00032_stdBasis, Fin.reduceEq, ite_false, mul_zero, add_zero]; exact hxpos
        rw [hθ_xpos _ hwt0]
        simp [TINT_DEF_00032_stdBasis]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [heq_fn]; exact hcomp
    · have hu : q 0 / r ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hlt : |q 0| < r := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hquot : HasDerivAt (fun t : ℝ => q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
          (-(q 0 * q 1) / (r * r2)) 0 := by
        have hd0 : HasDerivAt (fun t : ℝ => q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2))
            ((0 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2) - q 0 * (q 1 / r)) /
              (Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) ^ 2) 0 :=
          (hasDerivAt_const (0 : ℝ) (q 0)).div hr_dy (by simpa [r, r2] using ne_of_gt hr_pos)
        have hval : (0 * Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2) - q 0 * (q 1 / r)) /
            (Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) ^ 2 = -(q 0 * q 1) / (r * r2) := by
          simp only [add_zero]; change (0 * r - q 0 * (q 1 / r)) / r ^ 2 = -(q 0 * q 1) / (r * r2)
          rw [hr_sq]; field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos]; ring
        rwa [hval] at hd0
      have harc : HasDerivAt arccosOwn (-(1 / Real.sqrt (1 - (q 0 / r) ^ 2)))
          (q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + 0) ^ 2)) := by
        simpa [r, r2] using hasDerivAt_arccosOwn hu
      have hcomp := harc.comp (0 : ℝ) hquot
      have hsqrt : Real.sqrt (1 - (q 0 / r) ^ 2) = q 1 / r := by
        have h1 : 1 - (q 0 / r) ^ 2 = (q 1 / r) ^ 2 := by field_simp [ne_of_gt hr_pos]; linarith
        rw [h1, Real.sqrt_sq (by exact div_nonneg (le_of_lt hypos) (le_of_lt hr_pos))]
      have hval : -(1 / Real.sqrt (1 - (q 0 / r) ^ 2)) * (-(q 0 * q 1) / (r * r2)) = q 0 / r2 := by
        rw [hsqrt]; field_simp [ne_of_gt hr_pos, ne_of_gt hr2_pos, ne_of_gt hypos]
      rw [hval] at hcomp
      have hev : (fun t : ℝ => TINT_COR_00013_polarPsi (fun k => q k + t * TINT_DEF_00032_stdBasis 1 k) 1) =ᶠ[nhds 0]
          fun t => arccosOwn (q 0 / Real.sqrt ((q 0) ^ 2 + (q 1 + t) ^ 2)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hypos] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        have hgt0 : 0 < q 1 + t := by linarith [(abs_lt.mp ht).1]
        simp only [TINT_COR_00013_polarPsi, TINT_DEF_00032_stdBasis, Fin.isValue, ite_true,
          Fin.reduceEq, ite_false, mul_zero, add_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          if_pos hgt0]
      unfold TINT_DEF_00033_HasPartialDerivAt
      exact hcomp.congr_of_eventuallyEq hev

/-- `TINT_COR_00013_polarPhi` es un `C¹`-difeomorfismo `U → V` con `det J_Φ(r, θ) = r` y `λ_2(S) = 0`. -/
private lemma polar_diffeo_and_slit_null :
    TINT_DEF_00022_lebesgueMeasure 2 TINT_COR_00013_polarSlit = 0 ∧
    TINT_DEF_00033_IsC1Diffeo TINT_COR_00013_polarU TINT_COR_00013_polarV
      TINT_COR_00013_polarPhi TINT_COR_00013_polarPsi ∧
    ∀ p ∈ TINT_COR_00013_polarU,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat TINT_COR_00013_polarPhi p) = p 0 := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  -- 1. `λ_2(S) = 0`
  have hslit_null : TINT_DEF_00022_lebesgueMeasure 2 TINT_COR_00013_polarSlit = 0 := by
    have hcov : TINT_COR_00013_polarSlit ⊆
        ⋃ k : ℕ, TINT_DEF_00018_closedBox ![(-((k : ℝ) + 1)), (0 : ℝ)] ![(0 : ℝ), (0 : ℝ)] := by
      rintro q ⟨hq0, hq1⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (-q 0)
      refine Set.mem_iUnion.mpr ⟨k, fun i => ?_⟩
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [Matrix.cons_val_zero]; constructor <;> linarith
      · simp only [Matrix.cons_val_one, hq1]; exact ⟨le_refl 0, le_refl 0⟩
    have hk0 : ∀ k : ℕ, TINT_PRO_00027_lebesgueOuter 2
        (TINT_DEF_00018_closedBox ![(-((k : ℝ) + 1)), (0 : ℝ)] ![(0 : ℝ), (0 : ℝ)]) = 0 := fun k => by
      rw [TINT_THM_00025_box_vol.1 _ _ (fun i => by rcases fin2_eq_zero_or_one i with rfl | rfl <;> (simp; try linarith))]
      have hprod0 : (∏ i : Fin 2,
          ((![(0 : ℝ), (0 : ℝ)] : Fin 2 → ℝ) i - (![(-((k : ℝ) + 1)), (0 : ℝ)] : Fin 2 → ℝ) i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) (by simp)
      rw [hprod0, ofReal_of_nonneg (le_refl 0)]; rfl
    refine le_antisymm ?_ (zero_le _)
    calc TINT_PRO_00027_lebesgueOuter 2 TINT_COR_00013_polarSlit
        ≤ TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter 2
            (TINT_DEF_00018_closedBox ![(-((k : ℝ) + 1)), (0 : ℝ)] ![(0 : ℝ), (0 : ℝ)])) :=
          le_trans ((TINT_PRO_00027_lebesgueOuter 2).mono hcov)
            ((TINT_PRO_00027_lebesgueOuter 2).iUnion_le _)
      _ = 0 := by
          rw [show (fun k : ℕ => TINT_PRO_00027_lebesgueOuter 2
            (TINT_DEF_00018_closedBox ![(-((k : ℝ) + 1)), (0 : ℝ)] ![(0 : ℝ), (0 : ℝ)])) = fun _ => 0 from funext hk0]
          exact TINT_DEF_00016_extSeries_zero
  -- 2. `U` y `V` abiertos
  have hU_open : TINT_DEF_00018_IsOpenN TINT_COR_00013_polarU := by
    rintro p ⟨hp0, hp1a, hp1b⟩
    let δ := min (p 0) (min (p 1 + TINT_PRO_00021_pi) (TINT_PRO_00021_pi - p 1))
    refine ⟨δ, lt_min hp0 (lt_min (by linarith) (by linarith)), fun q hq => ?_⟩
    have h0 := abs_lt.mp (lt_of_lt_of_le (hq 0) (min_le_left _ _))
    have h1a := abs_lt.mp (lt_of_lt_of_le (hq 1) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1b := abs_lt.mp (lt_of_lt_of_le (hq 1) (le_trans (min_le_right _ _) (min_le_right _ _)))
    exact ⟨by linarith, by linarith, by linarith⟩
  have hV_open : TINT_DEF_00018_IsOpenN TINT_COR_00013_polarV := by
    intro q hq
    simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
      Set.mem_setOf_eq, not_and_or, not_le] at hq
    rcases hq with hpos | hne
    · refine ⟨q 0, hpos, fun w hw => ?_⟩
      simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
        Set.mem_setOf_eq, not_and_or, not_le]
      left; linarith [(abs_lt.mp (hw 0)).1]
    · refine ⟨|q 1|, abs_pos.mpr hne, fun w hw => ?_⟩
      simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
        Set.mem_setOf_eq, not_and_or, not_le]
      right; intro hw0; have := hw 1; rw [hw0, zero_sub, abs_neg] at this; linarith
  -- 3. Biyección `Φ : U ↔ V : Ψ`
  have hmaps : ∀ p ∈ TINT_COR_00013_polarU, TINT_COR_00013_polarPhi p ∈ TINT_COR_00013_polarV := by
    rintro p ⟨hp0, hp1a, hp1b⟩ hbad
    obtain ⟨hcos_le, hsin_eq⟩ := hbad
    simp only [TINT_COR_00013_polarPhi, Matrix.cons_val_zero, Matrix.cons_val_one] at hcos_le hsin_eq
    have hs0 : TINT_DEF_00013_sin (p 1) = 0 := (mul_eq_zero.mp hsin_eq).resolve_left (ne_of_gt hp0)
    have hp10 : p 1 = 0 := by
      rcases lt_trichotomy (p 1) 0 with hneg | h0 | hpos
      · linarith [sin_neg_on_Ioo_neg_pi_zero (p 1) ⟨hp1a, hneg⟩]
      · exact h0
      · linarith [sin_pos_on_Ioo_zero_pi (p 1) ⟨hpos, hp1b⟩]
    rw [hp10, TINT_PRO_00021_deriv.2.2.1, mul_one] at hcos_le
    linarith
  have hinv_maps : ∀ q ∈ TINT_COR_00013_polarV, TINT_COR_00013_polarPsi q ∈ TINT_COR_00013_polarU := by
    intro q hq
    simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
      Set.mem_setOf_eq, not_and_or, not_le] at hq
    have hsq_pos : 0 < (q 0) ^ 2 + (q 1) ^ 2 := by
      rcases hq with h0 | h1
      · positivity
      · have : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero h1; positivity
    have hr_pos : 0 < Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := Real.sqrt_pos.mpr hsq_pos
    refine ⟨by simpa [TINT_COR_00013_polarPsi] using hr_pos, ?_⟩
    simp only [TINT_COR_00013_polarPsi, Matrix.cons_val_one, Matrix.cons_val_zero]
    by_cases hypos : 0 < q 1
    · rw [if_pos hypos]
      have hu : q 0 / Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hlt : |q 0| < Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hs := (arccosOwn_spec hu).1
      exact ⟨by linarith [hpi.1, hs.1], hs.2⟩
    · rw [if_neg hypos]
      by_cases hyneg : q 1 < 0
      · rw [if_pos hyneg]
        have hu : q 0 / Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
          have hlt : |q 0| < Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
          rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
          exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
        have hs := (arccosOwn_spec hu).1
        exact ⟨by linarith [hs.2], by linarith [hpi.1, hs.1]⟩
      · rw [if_neg hyneg]
        have hy0 : q 1 = 0 := le_antisymm (le_of_not_gt hypos) (le_of_not_gt hyneg)
        have hu : q 1 / Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
          rw [hy0, zero_div]; exact ⟨by norm_num, by norm_num⟩
        have hs := (arcsinOwn_spec hu).1
        exact ⟨by linarith [hpi.1, hs.1], by linarith [hpi.1, hs.2]⟩
  have hright_inv : ∀ q ∈ TINT_COR_00013_polarV,
      TINT_COR_00013_polarPhi (TINT_COR_00013_polarPsi q) = q := by
    intro q hq
    simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
      Set.mem_setOf_eq, not_and_or, not_le] at hq
    let r := Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)
    have hsq_pos : 0 < (q 0) ^ 2 + (q 1) ^ 2 := by
      rcases hq with h0 | h1
      · positivity
      · have : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero h1; positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    have hr_sq : r ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
    ext i
    simp only [TINT_COR_00013_polarPhi, TINT_COR_00013_polarPsi]
    by_cases hypos : 0 < q 1
    · have hu : q 0 / r ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hlt : |q 0| < r := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
        rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hspec := arccosOwn_spec hu
      have hsin_eq : TINT_DEF_00013_sin (arccosOwn (q 0 / r)) = q 1 / r := by
        have hpos := sin_pos_on_Ioo_zero_pi _ hspec.1
        have hpyth := (TINT_PRO_00021_pythagorean (arccosOwn (q 0 / r))).1
        rw [hspec.2] at hpyth
        have hsq : (TINT_DEF_00013_sin (arccosOwn (q 0 / r))) ^ 2 = (q 1 / r) ^ 2 := by
          have h1 : 1 - (q 0 / r) ^ 2 = (q 1 / r) ^ 2 := by
            field_simp [ne_of_gt hr_pos]; linarith
          linarith
        nlinarith [div_pos hypos hr_pos]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_pos hypos]
        change r * TINT_DEF_00013_cos (arccosOwn (q 0 / r)) = q 0
        rw [hspec.2]; field_simp [ne_of_gt hr_pos]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_pos hypos]
        change r * TINT_DEF_00013_sin (arccosOwn (q 0 / r)) = q 1
        rw [hsin_eq]; field_simp [ne_of_gt hr_pos]
    · by_cases hyneg : q 1 < 0
      · have hu : q 0 / r ∈ Set.Ioo (-1 : ℝ) 1 := by
          have hlt : |q 0| < r := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
          rw [Set.mem_Ioo, div_lt_one hr_pos, lt_div_iff₀ hr_pos, neg_one_mul]
          exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
        have hspec := arccosOwn_spec hu
        have hsin_eq : TINT_DEF_00013_sin (arccosOwn (q 0 / r)) = -(q 1 / r) := by
          have hpos := sin_pos_on_Ioo_zero_pi _ hspec.1
          have hpyth := (TINT_PRO_00021_pythagorean (arccosOwn (q 0 / r))).1
          rw [hspec.2] at hpyth
          have hsq : (TINT_DEF_00013_sin (arccosOwn (q 0 / r))) ^ 2 = (-(q 1 / r)) ^ 2 := by
            have h1 : 1 - (q 0 / r) ^ 2 = (q 1 / r) ^ 2 := by
              field_simp [ne_of_gt hr_pos]; linarith
            linarith
          have hnegdiv : 0 < -(q 1 / r) := by
            have : q 1 / r < 0 := div_neg_of_neg_of_pos hyneg hr_pos
            linarith
          nlinarith
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_neg hypos, if_pos hyneg]
          change r * TINT_DEF_00013_cos (-arccosOwn (q 0 / r)) = q 0
          rw [cos_neg_own, hspec.2]; field_simp [ne_of_gt hr_pos]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_neg hypos, if_pos hyneg]
          change r * TINT_DEF_00013_sin (-arccosOwn (q 0 / r)) = q 1
          rw [sin_neg_own, hsin_eq]; field_simp [ne_of_gt hr_pos]
      · have hy0 : q 1 = 0 := le_antisymm (le_of_not_gt hypos) (le_of_not_gt hyneg)
        have hxpos : 0 < q 0 := hq.resolve_right (by simp [hy0])
        have hr_eq : r = q 0 := by
          dsimp only [r]; rw [hy0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (le_of_lt hxpos)]
        have h0s : arcsinOwn 0 = 0 := by
          have hspec := arcsinOwn_spec (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
          exact sin_strictMonoOn_Icc_half_pi.injOn
            ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩
            ⟨by linarith [hpi.1], by linarith [hpi.1]⟩ (hspec.2.trans TINT_PRO_00021_deriv.2.1.symm)
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_neg hypos, if_neg hyneg]
          rw [hy0, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (le_of_lt hxpos),
            h0s, TINT_PRO_00021_deriv.2.2.1, mul_one]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, if_neg hypos, if_neg hyneg]
          rw [hy0, zero_div, h0s, TINT_PRO_00021_deriv.2.1, mul_zero]
  have hleft_inv : ∀ p ∈ TINT_COR_00013_polarU,
      TINT_COR_00013_polarPsi (TINT_COR_00013_polarPhi p) = p := by
    rintro p ⟨hp0, hp1a, hp1b⟩
    have hpyth := (TINT_PRO_00021_pythagorean (p 1)).1
    have hr_eq : Real.sqrt ((p 0 * TINT_DEF_00013_cos (p 1)) ^ 2 +
        (p 0 * TINT_DEF_00013_sin (p 1)) ^ 2) = p 0 := by
      have hsq : (p 0 * TINT_DEF_00013_cos (p 1)) ^ 2 + (p 0 * TINT_DEF_00013_sin (p 1)) ^ 2 =
          (p 0) ^ 2 := by nlinarith
      rw [hsq, Real.sqrt_sq (le_of_lt hp0)]
    ext i
    simp only [TINT_COR_00013_polarPsi, TINT_COR_00013_polarPhi, Matrix.cons_val_zero,
      Matrix.cons_val_one, hr_eq]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have hdiv_c : p 0 * TINT_DEF_00013_cos (p 1) / p 0 = TINT_DEF_00013_cos (p 1) :=
        mul_div_cancel_left₀ _ (ne_of_gt hp0)
      have hdiv_s : p 0 * TINT_DEF_00013_sin (p 1) / p 0 = TINT_DEF_00013_sin (p 1) :=
        mul_div_cancel_left₀ _ (ne_of_gt hp0)
      rw [hdiv_c, hdiv_s]
      rcases lt_trichotomy (p 1) 0 with hneg | h0 | hpos
      · have hsneg : p 0 * TINT_DEF_00013_sin (p 1) < 0 :=
          mul_neg_of_pos_of_neg hp0 (sin_neg_on_Ioo_neg_pi_zero (p 1) ⟨hp1a, hneg⟩)
        rw [if_neg (not_lt.mpr (le_of_lt hsneg)), if_pos hsneg, ← cos_neg_own (p 1),
          arccosOwn_cos ⟨by linarith, by linarith⟩, neg_neg]
      · rw [h0, TINT_PRO_00021_deriv.2.1, mul_zero, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
        have hspec := arcsinOwn_spec (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
        exact sin_strictMonoOn_Icc_half_pi.injOn
          ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩
          ⟨by linarith [hpi.1], by linarith [hpi.1]⟩ (hspec.2.trans TINT_PRO_00021_deriv.2.1.symm)
      · have hspos : 0 < p 0 * TINT_DEF_00013_sin (p 1) :=
          mul_pos hp0 (sin_pos_on_Ioo_zero_pi (p 1) ⟨hpos, hp1b⟩)
        rw [if_pos hspos, arccosOwn_cos ⟨hpos, hp1b⟩]
  -- 4. `Φ ∈ C¹(U; ℝ²)` y `det J_Φ(r, θ) = r`
  have hΦ_part : ∀ p ∈ TINT_COR_00013_polarU,
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPhi p 0 0 (TINT_DEF_00013_cos (p 1)) ∧
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPhi p 0 1 (-p 0 * TINT_DEF_00013_sin (p 1)) ∧
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPhi p 1 0 (TINT_DEF_00013_sin (p 1)) ∧
      TINT_DEF_00033_HasPartialDerivAt TINT_COR_00013_polarPhi p 1 1 (p 0 * TINT_DEF_00013_cos (p 1)) := by
    intro p _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfn : (fun t : ℝ => TINT_COR_00013_polarPhi (fun k => p k + t * TINT_DEF_00032_stdBasis 0 k) 0) =
          fun t => (p 0 + t) * TINT_DEF_00013_cos (p 1) := by
        funext t; simp [TINT_COR_00013_polarPhi, TINT_DEF_00032_stdBasis]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (TINT_DEF_00013_cos (p 1))
    · have hfn : (fun t : ℝ => TINT_COR_00013_polarPhi (fun k => p k + t * TINT_DEF_00032_stdBasis 1 k) 0) =
          fun t => p 0 * TINT_DEF_00013_cos (p 1 + t) := by
        funext t; simp [TINT_COR_00013_polarPhi, TINT_DEF_00032_stdBasis]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [hfn]
      have h1 := (TINT_PRO_00021_deriv.2.2.2.2 (p 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 1))
      simpa [Function.comp_def, mul_neg, neg_mul] using h1.const_mul (p 0)
    · have hfn : (fun t : ℝ => TINT_COR_00013_polarPhi (fun k => p k + t * TINT_DEF_00032_stdBasis 0 k) 1) =
          fun t => (p 0 + t) * TINT_DEF_00013_sin (p 1) := by
        funext t; simp [TINT_COR_00013_polarPhi, TINT_DEF_00032_stdBasis]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (TINT_DEF_00013_sin (p 1))
    · have hfn : (fun t : ℝ => TINT_COR_00013_polarPhi (fun k => p k + t * TINT_DEF_00032_stdBasis 1 k) 1) =
          fun t => p 0 * TINT_DEF_00013_sin (p 1 + t) := by
        funext t; simp [TINT_COR_00013_polarPhi, TINT_DEF_00032_stdBasis]
      unfold TINT_DEF_00033_HasPartialDerivAt; rw [hfn]
      have h1 := (TINT_PRO_00021_deriv.2.2.2.1 (p 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 1))
      simpa [Function.comp_def] using h1.const_mul (p 0)
  have hcont_coord : ∀ (k : Fin 2) (S : Set (Fin 2 → ℝ)),
      TINT_DEF_00033_IsContinuousOnN S (fun p => p k) := fun k _ x₀ _ ε hε =>
    ⟨ε, hε, fun y _ hy => hy k⟩
  have hcont_comp1 : ∀ (k : Fin 2) (S : Set (Fin 2 → ℝ)) (f : ℝ → ℝ),
      Continuous f → TINT_DEF_00033_IsContinuousOnN S (fun p => f (p k)) := by
    intro k S f hf x₀ _ ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
    exact ⟨δ, hδ, fun y _ hy => by simpa [Real.dist_eq] using hb (by simpa [Real.dist_eq] using hy k)⟩
  have hΦ_C1 : TINT_DEF_00033_IsC1On TINT_COR_00013_polarU TINT_COR_00013_polarPhi := by
    refine ⟨hU_open, fun p hp i j => ?_, fun i j => ?_⟩
    · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · have h := (hΦ_part p hp).1; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
      · have h := (hΦ_part p hp).2.1; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
      · have h := (hΦ_part p hp).2.2.1; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
      · have h := (hΦ_part p hp).2.2.2; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
    · have hcos_c : Continuous TINT_DEF_00013_cos :=
        continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.2 t).continuousAt
      have hsin_c : Continuous TINT_DEF_00013_sin :=
        continuous_iff_continuousAt.mpr fun t => (TINT_PRO_00021_deriv.2.2.2.1 t).continuousAt
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · intro x₀ hx₀ ε hε
        obtain ⟨δ, hδ, hb⟩ := hcont_comp1 1 TINT_COR_00013_polarU TINT_DEF_00013_cos hcos_c x₀ hx₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΦ_part y hy).1,
            partialDeriv_eq_of_hasPartialDerivAt (hΦ_part x₀ hx₀).1]
          exact hb y hy hdist⟩
      · intro x₀ hx₀ ε hε
        have hconst_neg1 : TINT_DEF_00033_IsContinuousOnN TINT_COR_00013_polarU (fun _ => (-1 : ℝ)) :=
          fun _ _ _ hε' => ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε'⟩
        have hprod := continuousOnN_mul
          (continuousOnN_mul hconst_neg1 (hcont_coord 0 TINT_COR_00013_polarU))
          (hcont_comp1 1 TINT_COR_00013_polarU TINT_DEF_00013_sin hsin_c)
        obtain ⟨δ, hδ, hb⟩ := hprod x₀ hx₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΦ_part y hy).2.1,
            partialDeriv_eq_of_hasPartialDerivAt (hΦ_part x₀ hx₀).2.1]
          simpa [neg_mul] using hb y hy hdist⟩
      · intro x₀ hx₀ ε hε
        obtain ⟨δ, hδ, hb⟩ := hcont_comp1 1 TINT_COR_00013_polarU TINT_DEF_00013_sin hsin_c x₀ hx₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΦ_part y hy).2.2.1,
            partialDeriv_eq_of_hasPartialDerivAt (hΦ_part x₀ hx₀).2.2.1]
          exact hb y hy hdist⟩
      · intro x₀ hx₀ ε hε
        have hprod := continuousOnN_mul (hcont_coord 0 TINT_COR_00013_polarU)
          (hcont_comp1 1 TINT_COR_00013_polarU TINT_DEF_00013_cos hcos_c)
        obtain ⟨δ, hδ, hb⟩ := hprod x₀ hx₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΦ_part y hy).2.2.2,
            partialDeriv_eq_of_hasPartialDerivAt (hΦ_part x₀ hx₀).2.2.2]
          exact hb y hy hdist⟩
  -- Determinante `2 × 2`: `det [[a, b], [c, d]] = a*d - b*c`
  have hdet2 : ∀ A : TINT_DEF_00032_MatrixRn 2,
      TINT_DEF_00032_leibnizDet A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    intro A
    unfold TINT_DEF_00032_leibnizDet
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : σ 0 = 0
      · left; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact congrArg Fin.val h0
        · have hne : σ 1 ≠ 0 := fun h => by have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
          have h1 : σ 1 = 1 := (fin2_eq_zero_or_one (σ 1)).resolve_left hne
          exact congrArg Fin.val h1
      · right
        have h01 : σ 0 = 1 := (fin2_eq_zero_or_one (σ 0)).resolve_left h0
        ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp [Equiv.swap_apply_left, h01]
        · have hne : σ 1 ≠ 1 := fun h => by have := σ.injective (h.trans h01.symm); exact absurd this (by decide)
          have h10 : σ 1 = 0 := (fin2_eq_zero_or_one (σ 1)).resolve_right hne
          simp [Equiv.swap_apply_right, h10]
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
      intro h; have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h; simp at this
    rw [huniv, Finset.sum_pair hne, permSign_one, permSign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp [Fin.prod_univ_two]
    ring
  have hdetΦ : ∀ p ∈ TINT_COR_00013_polarU,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat TINT_COR_00013_polarPhi p) = p 0 := by
    intro p hp
    rw [hdet2]
    dsimp only [TINT_DEF_00033_jacobianMat]
    rw [partialDeriv_eq_of_hasPartialDerivAt (hΦ_part p hp).1,
      partialDeriv_eq_of_hasPartialDerivAt (hΦ_part p hp).2.1,
      partialDeriv_eq_of_hasPartialDerivAt (hΦ_part p hp).2.2.1,
      partialDeriv_eq_of_hasPartialDerivAt (hΦ_part p hp).2.2.2]
    have hpyth := (TINT_PRO_00021_pythagorean (p 1)).1
    linear_combination p 0 * hpyth
  -- 5. `Ψ ∈ C¹(V; ℝ²)` vía `polar_psi_part`
  have hΨ_part := polar_psi_part hleft_inv
  have hcont_div : ∀ (S : Set (Fin 2 → ℝ)) (f g : (Fin 2 → ℝ) → ℝ),
      TINT_DEF_00033_IsContinuousOnN S f → TINT_DEF_00033_IsContinuousOnN S g →
      (∀ q ∈ S, g q ≠ 0) → TINT_DEF_00033_IsContinuousOnN S (fun q => f q / g q) := by
    intro S f g hf hg hgnz
    have hinv : TINT_DEF_00033_IsContinuousOnN S (fun q => (g q)⁻¹) := by
      intro q₀ hq₀ ε hε
      have hg0 : 0 < |g q₀| := abs_pos.mpr (hgnz q₀ hq₀)
      obtain ⟨δ₁, hδ₁, hb₁⟩ := hg q₀ hq₀ (|g q₀| / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, hb₂⟩ := hg q₀ hq₀ (ε * |g q₀| ^ 2 / 2) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
      have h1 := hb₁ y hy fun i => lt_of_lt_of_le (hdist i) (min_le_left _ _)
      have h2 := hb₂ y hy fun i => lt_of_lt_of_le (hdist i) (min_le_right _ _)
      have hgy_ge : |g q₀| / 2 < |g y| := by
        have htri : |g q₀| ≤ |g y - g q₀| + |g y| := by
          have : g q₀ = -(g y - g q₀) + g y := by ring
          calc |g q₀| = |-(g y - g q₀) + g y| := congrArg abs this
            _ ≤ |-(g y - g q₀)| + |g y| := abs_add_le _ _
            _ = |g y - g q₀| + |g y| := by rw [abs_neg]
        linarith
      have heq : (g y)⁻¹ - (g q₀)⁻¹ = (g q₀ - g y) / (g y * g q₀) := by
        field_simp [hgnz y hy, hgnz q₀ hq₀]
      rw [heq, abs_div, abs_mul, abs_sub_comm]
      have hden_pos : 0 < |g y| * |g q₀| := mul_pos (abs_pos.mpr (hgnz y hy)) hg0
      rw [div_lt_iff₀ hden_pos]
      have hden_ge : |g q₀| ^ 2 / 2 < |g y| * |g q₀| := by nlinarith
      nlinarith
    simpa [div_eq_mul_inv] using continuousOnN_mul hf hinv
  have hr2_cont : TINT_DEF_00033_IsContinuousOnN TINT_COR_00013_polarV (fun q => (q 0) ^ 2 + (q 1) ^ 2) := by
    have h0 := continuousOnN_mul (hcont_coord 0 TINT_COR_00013_polarV) (hcont_coord 0 TINT_COR_00013_polarV)
    have h1 := continuousOnN_mul (hcont_coord 1 TINT_COR_00013_polarV) (hcont_coord 1 TINT_COR_00013_polarV)
    have hsum := continuousOnN_sum ({0, 1} : Finset (Fin 2)) (fun i q => q i * q i)
      (fun i _ => by rcases fin2_eq_zero_or_one i with rfl | rfl; exact h0; exact h1)
    intro q₀ hq₀ ε hε
    obtain ⟨δ, hδ, hb⟩ := hsum q₀ hq₀ ε hε
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    simpa [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), sq] using hb y hy hdist
  have hr2_pos_V : ∀ q ∈ TINT_COR_00013_polarV, 0 < (q 0) ^ 2 + (q 1) ^ 2 := by
    intro q hq
    simp only [TINT_COR_00013_polarV, Set.mem_compl_iff, TINT_COR_00013_polarSlit,
      Set.mem_setOf_eq, not_and_or, not_le] at hq
    rcases hq with h0 | h1
    · positivity
    · have : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero h1; positivity
  have hr_cont : TINT_DEF_00033_IsContinuousOnN TINT_COR_00013_polarV
      (fun q => Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)) := by
    intro q₀ hq₀ ε hε
    obtain ⟨η, hη, hsq⟩ := Metric.continuousAt_iff.mp (Real.continuous_sqrt.continuousAt (x := (q₀ 0) ^ 2 + (q₀ 1) ^ 2)) ε hε
    obtain ⟨δ, hδ, hb⟩ := hr2_cont q₀ hq₀ η hη
    exact ⟨δ, hδ, fun y hy hdist => by simpa [Real.dist_eq] using hsq (by simpa [Real.dist_eq] using hb y hy hdist)⟩
  have hΨ_C1 : TINT_DEF_00033_IsC1On TINT_COR_00013_polarV TINT_COR_00013_polarPsi := by
    refine ⟨hV_open, fun q hq i j => ?_, fun i j => ?_⟩
    · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · have h := (hΨ_part q hq).1; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
      · have h := (hΨ_part q hq).2.1; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
      · have h := (hΨ_part q hq).2.2.1; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
      · have h := (hΨ_part q hq).2.2.2; rwa [partialDeriv_eq_of_hasPartialDerivAt h]
    · rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · intro q₀ hq₀ ε hε
        obtain ⟨δ, hδ, hb⟩ := hcont_div TINT_COR_00013_polarV (fun q => q 0)
          (fun q => Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2))
          (hcont_coord 0 _) hr_cont (fun q hq => ne_of_gt (Real.sqrt_pos.mpr (hr2_pos_V q hq)))
          q₀ hq₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΨ_part y hy).1,
            partialDeriv_eq_of_hasPartialDerivAt (hΨ_part q₀ hq₀).1]
          exact hb y hy hdist⟩
      · intro q₀ hq₀ ε hε
        obtain ⟨δ, hδ, hb⟩ := hcont_div TINT_COR_00013_polarV (fun q => q 1)
          (fun q => Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2))
          (hcont_coord 1 _) hr_cont (fun q hq => ne_of_gt (Real.sqrt_pos.mpr (hr2_pos_V q hq)))
          q₀ hq₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΨ_part y hy).2.1,
            partialDeriv_eq_of_hasPartialDerivAt (hΨ_part q₀ hq₀).2.1]
          exact hb y hy hdist⟩
      · intro q₀ hq₀ ε hε
        have hneg1 : TINT_DEF_00033_IsContinuousOnN TINT_COR_00013_polarV (fun q => -(q 1)) :=
          fun z _ η hη => ⟨η, hη, fun y _ hd => by dsimp only; rw [neg_sub_neg, abs_sub_comm]; exact hd 1⟩
        obtain ⟨δ, hδ, hb⟩ := hcont_div TINT_COR_00013_polarV (fun q => -(q 1))
          (fun q => (q 0) ^ 2 + (q 1) ^ 2) hneg1 hr2_cont
          (fun q hq => ne_of_gt (hr2_pos_V q hq)) q₀ hq₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΨ_part y hy).2.2.1,
            partialDeriv_eq_of_hasPartialDerivAt (hΨ_part q₀ hq₀).2.2.1]
          exact hb y hy hdist⟩
      · intro q₀ hq₀ ε hε
        obtain ⟨δ, hδ, hb⟩ := hcont_div TINT_COR_00013_polarV (fun q => q 0)
          (fun q => (q 0) ^ 2 + (q 1) ^ 2) (hcont_coord 0 _) hr2_cont
          (fun q hq => ne_of_gt (hr2_pos_V q hq)) q₀ hq₀ ε hε
        exact ⟨δ, hδ, fun y hy hdist => by
          dsimp only
          rw [partialDeriv_eq_of_hasPartialDerivAt (hΨ_part y hy).2.2.2,
            partialDeriv_eq_of_hasPartialDerivAt (hΨ_part q₀ hq₀).2.2.2]
          exact hb y hy hdist⟩
  exact ⟨hslit_null,
    ⟨hU_open, hV_open, hmaps, hinv_maps, hleft_inv, hright_inv, hΦ_C1, hΨ_C1⟩, hdetΦ⟩

/-- Lema abstracto de cambio de variable por equivalencia que preserva medidas (evita despliegues `whnf`). -/
private lemma nnIntegral_equiv_eq {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (e : X ≃ Y)
    (hiff : ∀ E : Set X, E ∈ M.sets ↔ e '' E ∈ N.sets)
    (hmeas : ∀ E ∈ M.sets, ν (e '' E) = μ E)
    (f : Y → TINT_DEF_00015_NNExtReal) (hf : TINT_DEF_00023_NNMeasurable N f) :
    TINT_DEF_00026_nnIntegral ν f = TINT_DEF_00026_nnIntegral μ (fun x => f (e x)) := by
  have hpre1 : ∀ B ∈ N.sets, B ⊆ Set.univ → Set.univ ∩ e ⁻¹' B ∈ M.sets := fun B hB _ => by
    rw [Set.univ_inter]
    exact (hiff _).mpr (by rwa [Set.image_preimage_eq B e.surjective])
  have hpre2 : ∀ B ∈ M.sets, B ⊆ Set.univ → Set.univ ∩ e.symm ⁻¹' B ∈ N.sets := fun B hB _ => by
    rw [Set.univ_inter]
    have hEq : e.symm ⁻¹' B = e '' B := by
      ext y; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ => by rw [← hxy, e.symm_apply_apply]; exact hx⟩
    rw [hEq]; exact (hiff B).mp hB
  have h1 := (nnIntegral_le_weighted_pullback μ ν Set.univ Set.univ M.univ_mem N.univ_mem
    e e.symm (fun _ _ => trivial) (fun _ _ => trivial)
    (fun x _ => e.symm_apply_apply x) (fun y _ => e.apply_symm_apply y)
    hpre1 (fun _ => 1) (nnMeasurable_const M 1)
    (fun E hE _ => by
      unfold TINT_DEF_00026_nnIntegralOn
      rw [nnIntegral_const_mul_nnIndicator μ 1 hE, one_mul, hmeas E hE])
    f hf).2
  have h2 := (nnIntegral_le_weighted_pullback ν μ Set.univ Set.univ N.univ_mem M.univ_mem
    e.symm e (fun _ _ => trivial) (fun _ _ => trivial)
    (fun y _ => e.apply_symm_apply y) (fun x _ => e.symm_apply_apply x)
    hpre2 (fun _ => 1) (nnMeasurable_const N 1)
    (fun E hE _ => by
      unfold TINT_DEF_00026_nnIntegralOn
      rw [nnIntegral_const_mul_nnIndicator ν 1 hE, one_mul]
      have hEm : e.symm '' E ∈ M.sets := by
        have hEq : e '' (e.symm '' E) = E := by
          ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
          exact ⟨fun ⟨w, hw, heq⟩ => by rw [← heq, e.apply_symm_apply]; exact hw,
            fun hy => ⟨y, hy, e.apply_symm_apply y⟩⟩
        exact (hiff _).mpr (by rwa [hEq])
      have hEq : e '' (e.symm '' E) = E := by
        ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
        exact ⟨fun ⟨w, hw, heq⟩ => by rw [← heq, e.apply_symm_apply]; exact hw,
          fun hy => ⟨y, hy, e.apply_symm_apply y⟩⟩
      rw [← hmeas _ hEm, hEq])
    (fun x => f (e x)) (fun a => (hiff _).mpr (by
      have hEq : e '' { x : X | TINT_DEF_00015_ExtReal.finite a < (f (e x)).toExtReal } =
          { y : Y | TINT_DEF_00015_ExtReal.finite a < (f y).toExtReal } := by
        ext y; simp only [Set.mem_image, Set.mem_setOf_eq]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨e.symm y, by simpa [e.apply_symm_apply] using hy, e.apply_symm_apply y⟩⟩
      rw [hEq]; exact hf a))).2
  have h1' : TINT_DEF_00026_nnIntegral ν f ≤ TINT_DEF_00026_nnIntegral μ (fun x => f (e x)) := by
    simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00024_nnIndicator] using h1
  have h2' : TINT_DEF_00026_nnIntegral μ (fun x => f (e x)) ≤ TINT_DEF_00026_nnIntegral ν f := by
    simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00024_nnIndicator, e.apply_symm_apply] using h2
  exact le_antisymm h1' h2'

/-- Tonelli en `ℝ² = ℝ × ℝ` para `λ_2` y `λ_1` (puente directo entre `TINT-PRO-00036` y `TINT-COR-00011`). -/
private lemma tonelli_R2 (f : (Fin 2 → ℝ) → TINT_DEF_00015_NNExtReal)
    (hf : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 2) f) :
    TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 2) f =
      TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun y => f ![x, y])) := by
  let e11 := TINT_PRO_00036_prodEquiv 1 1
  -- Equivalencia de medibilidad entre `λ_1` en `ℝ` y `λ_1` en `Fin 1 → ℝ` vía `TINT_DEF_00022_embed1D`
  have h1D_iff : ∀ E : Set ℝ,
      E ∈ TINT_DEF_00022_lebesgueSigma1D.sets ↔
        TINT_DEF_00022_embed1D '' E ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
    intro E
    constructor
    · intro hE T
      have hT : T = TINT_DEF_00022_embed1D '' (TINT_DEF_00022_embed1D ⁻¹' T) :=
        (Set.image_preimage_eq T TINT_DEF_00022_embed1D.surjective).symm
      have hEq1 : T ∩ (TINT_DEF_00022_embed1D '' E) =
          TINT_DEF_00022_embed1D '' ((TINT_DEF_00022_embed1D ⁻¹' T) ∩ E) := by
        rw [Set.image_inter TINT_DEF_00022_embed1D.injective, ← hT]
      have hEq2 : T \ (TINT_DEF_00022_embed1D '' E) =
          TINT_DEF_00022_embed1D '' ((TINT_DEF_00022_embed1D ⁻¹' T) \ E) := by
        rw [Set.image_sdiff TINT_DEF_00022_embed1D.injective, ← hT]
      rw [hEq1, hEq2]
      conv_lhs => rw [hT]
      exact hE (TINT_DEF_00022_embed1D ⁻¹' T)
    · intro hE T
      have hEq1 : TINT_DEF_00022_embed1D '' (T ∩ E) =
          (TINT_DEF_00022_embed1D '' T) ∩ (TINT_DEF_00022_embed1D '' E) :=
        Set.image_inter TINT_DEF_00022_embed1D.injective
      have hEq2 : TINT_DEF_00022_embed1D '' (T \ E) =
          (TINT_DEF_00022_embed1D '' T) \ (TINT_DEF_00022_embed1D '' E) :=
        Set.image_sdiff TINT_DEF_00022_embed1D.injective T E
      change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' T) =
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T ∩ E)) +
        TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (T \ E))
      rw [hEq1, hEq2]
      exact hE (TINT_DEF_00022_embed1D '' T)
  have hembed_int : ∀ g : (Fin 1 → ℝ) → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 1) g →
      TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 1) g =
        TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
          (fun x => g (TINT_DEF_00022_embed1D x)) := fun g hg =>
    nnIntegral_equiv_eq TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00022_lebesgueMeasure 1)
      TINT_DEF_00022_embed1D h1D_iff (fun _ _ => rfl) g hg
  -- Identificación `(ℝ¹ × ℝ¹, \overline{λ₁ ⊗ λ₁}) ↔ (ℝ², λ₂)` vía `TINT-PRO-00036`
  have hprod := TINT_PRO_00036_lebesgue_product_and_completion 1 1
  let μp := TINT_THM_00036_productMeasure (TINT_DEF_00022_lebesgueMeasure 1)
    (TINT_DEF_00022_lebesgueMeasure 1)
    (TINT_THM_00025_complete_and_sigmaFinite 1).2 (TINT_THM_00025_complete_and_sigmaFinite 1).2
  have hprod_iff : ∀ E : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)),
      E ∈ (TINT_PRO_00034_completedSigma μp).sets ↔
        e11 '' E ∈ (TINT_DEF_00022_lebesgueSigma 2).sets := fun E => by
    rw [← hprod.2.2.1]; rfl
  have hf_comp_m : TINT_DEF_00023_NNMeasurable (TINT_PRO_00034_completedSigma μp) (fun p => f (e11 p)) := by
    intro a
    rw [hprod_iff]
    show e11 '' (e11 ⁻¹' { z : Fin 2 → ℝ | TINT_DEF_00015_ExtReal.finite a < (f z).toExtReal }) ∈
      (TINT_DEF_00022_lebesgueSigma 2).sets
    rw [Set.image_preimage_eq _ e11.surjective]
    exact hf a
  have hf_int_eq : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 2) f =
      TINT_DEF_00026_nnIntegral (TINT_PRO_00034_completedMeasure μp) (fun p => f (e11 p)) :=
    nnIntegral_equiv_eq (TINT_PRO_00034_completedMeasure μp) (TINT_DEF_00022_lebesgueMeasure 2)
      e11 hprod_iff (fun E hE => hprod.2.2.2 E (hprod.2.2.1.symm ▸ hE)) f hf
  have hton := (TINT_COR_00011_completed_tonelli (TINT_DEF_00022_lebesgueMeasure 1)
    (TINT_DEF_00022_lebesgueMeasure 1)
    (TINT_THM_00025_complete_and_sigmaFinite 1).1 (TINT_THM_00025_complete_and_sigmaFinite 1).1
    (TINT_THM_00025_complete_and_sigmaFinite 1).2 (TINT_THM_00025_complete_and_sigmaFinite 1).2
    hf_comp_m).1
  obtain ⟨E0, hE0m, hE00, hsec_m, hΦ_spec⟩ := hton
  let Φx : (Fin 1 → ℝ) → TINT_DEF_00015_NNExtReal :=
    fun x => TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 1) (fun y => f (e11 (x, y)))
  obtain ⟨hΦx_m, hΦx_eq⟩ := hΦ_spec Φx (fun _ _ => rfl)
  rw [hf_int_eq, hΦx_eq, hembed_int Φx hΦx_m]
  -- Modificamos `Φx (embed1D x)` por la integral 1D fuera del conjunto nulo `embed1D ⁻¹' E0`
  have hE01D_m : TINT_DEF_00022_embed1D ⁻¹' E0 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    (h1D_iff _).mpr (by rwa [Set.image_preimage_eq E0 TINT_DEF_00022_embed1D.surjective])
  have hE01D_0 : TINT_DEF_00022_lebesgueMeasure1D (TINT_DEF_00022_embed1D ⁻¹' E0) = 0 := by
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' (TINT_DEF_00022_embed1D ⁻¹' E0)) = 0
    rw [Set.image_preimage_eq E0 TINT_DEF_00022_embed1D.surjective]
    exact hE00
  refine (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).2
    ⟨TINT_DEF_00022_embed1D ⁻¹' E0, hE01D_m, hE01D_0, fun x hx => ?_⟩
  have hxm : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 1)
      (fun y => f (e11 (TINT_DEF_00022_embed1D x, y))) := hsec_m (TINT_DEF_00022_embed1D x) hx
  have h1 := hembed_int (fun y => f (e11 (TINT_DEF_00022_embed1D x, y))) hxm
  have hpair : ∀ y : ℝ, e11 (TINT_DEF_00022_embed1D x, TINT_DEF_00022_embed1D y) = ![x, y] := fun y => by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp [e11, TINT_PRO_00036_prodEquiv, TINT_DEF_00022_embed1D]
    · simp [e11, TINT_PRO_00036_prodEquiv, TINT_DEF_00022_embed1D]
  simpa only [Φx, hpair] using h1

/-- `TINT-COR-00013` (Parte 1, `choice-use: AC_omega`): Fórmula de integración en coordenadas
polares en `ℝ²`. -/
theorem TINT_COR_00013_polar_coordinates :
    TINT_DEF_00022_lebesgueMeasure 2 TINT_COR_00013_polarSlit = 0 ∧
    TINT_DEF_00033_IsC1Diffeo TINT_COR_00013_polarU TINT_COR_00013_polarV
      TINT_COR_00013_polarPhi TINT_COR_00013_polarPsi ∧
    (∀ p ∈ TINT_COR_00013_polarU,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat TINT_COR_00013_polarPhi p) = p 0) ∧
    ∀ f : (Fin 2 → ℝ) → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 2) f →
      TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 2) f =
        TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0)
          (fun r => TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
            (Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi)
            (fun θ => f ![r * TINT_DEF_00013_cos θ, r * TINT_DEF_00013_sin θ] * ofReal r)) := by
  obtain ⟨hslit0, hD, hdetΦ⟩ := polar_diffeo_and_slit_null
  refine ⟨hslit0, hD, hdetΦ, fun f hf => ?_⟩
  have hslit_m : TINT_COR_00013_polarSlit ∈ (TINT_DEF_00022_lebesgueSigma 2).sets :=
    (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter 2)).1 _ hslit0
  have hV_eq : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 2) f =
      TINT_DEF_00026_nnIntegralOn (TINT_DEF_00022_lebesgueMeasure 2) TINT_COR_00013_polarV f := by
    unfold TINT_DEF_00026_nnIntegralOn
    refine (TINT_PRO_00032_ae_invariance (TINT_DEF_00022_lebesgueMeasure 2)).2
      ⟨TINT_COR_00013_polarSlit, hslit_m, hslit0, fun q hq => ?_⟩
    dsimp only
    rw [nnIndicator_of_mem (show q ∈ TINT_COR_00013_polarV from hq), mul_one]
  obtain ⟨hg_m, hcov_eq⟩ := (TINT_THM_00040_change_of_variables hD).2.1 f hf
  rw [hV_eq, hcov_eq]
  unfold TINT_DEF_00026_nnIntegralOn
  rw [tonelli_R2 _ hg_m]
  congr 1; funext r
  by_cases hr : 0 < r
  · rw [nnIndicator_of_mem (Set.mem_Ioi.mpr hr), mul_one]
    congr 1; funext θ
    by_cases hθ : θ ∈ Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi
    · have hmemU : ![r, θ] ∈ TINT_COR_00013_polarU := ⟨hr, hθ.1, hθ.2⟩
      rw [nnIndicator_of_mem hmemU, mul_one, nnIndicator_of_mem hθ, mul_one,
        hdetΦ ![r, θ] hmemU]
      simp [TINT_COR_00013_polarPhi, abs_of_pos hr]
    · have hnotU : ![r, θ] ∉ TINT_COR_00013_polarU := fun h => hθ ⟨h.2.1, h.2.2⟩
      rw [nnIndicator_of_not_mem hnotU, mul_zero, nnIndicator_of_not_mem hθ, mul_zero]
  · rw [nnIndicator_of_not_mem (by simpa [Set.mem_Ioi] using hr), mul_zero]
    have hzero_fn : (fun θ : ℝ =>
        f (TINT_COR_00013_polarPhi ![r, θ]) *
          ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00033_jacobianMat TINT_COR_00013_polarPhi ![r, θ])| *
          TINT_DEF_00024_nnIndicator TINT_COR_00013_polarU ![r, θ]) = fun _ => 0 := by
      funext θ
      have hnotU : ![r, θ] ∉ TINT_COR_00013_polarU := fun h => hr h.1
      rw [TINT_DEF_00024_nnIndicator, if_neg hnotU, mul_zero]
    rw [hzero_fn]
    exact (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
      (nnMeasurable_const _ 0)).1.mpr ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem,
      TINT_DEF_00022_lebesgueMeasure1D.empty, fun _ _ => rfl⟩

/-! #### Propiedades de la exponencial real propia `TINT_COR_00013_exp` -/

private lemma exp_dom_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (2 * R) ^ n / (n.factorial : ℝ) ≤ M := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
  have htail : ∀ m : ℕ, (2 * R) ^ (N + m) / ((N + m).factorial : ℝ) ≤
      (2 * R) ^ N / (N.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : ((N + m + 1).factorial : ℝ) = ((N + m + 1 : ℕ) : ℝ) * ((N + m).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hge : 2 * R ≤ ((N + m + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + m + 1)
        linarith
      have hrat : (2 * R) / ((N + m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hge
      have hrew : (2 * R) ^ (N + (m + 1)) / ((N + (m + 1)).factorial : ℝ) =
          ((2 * R) / ((N + m + 1 : ℕ) : ℝ)) * ((2 * R) ^ (N + m) / ((N + m).factorial : ℝ)) := by
        have heq : N + (m + 1) = N + m + 1 := by omega
        rw [heq, pow_succ, hfac]; ring
      rw [hrew]
      calc ((2 * R) / ((N + m + 1 : ℕ) : ℝ)) * ((2 * R) ^ (N + m) / ((N + m).factorial : ℝ))
          ≤ 1 * ((2 * R) ^ (N + m) / ((N + m).factorial : ℝ)) := mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = (2 * R) ^ (N + m) / ((N + m).factorial : ℝ) := one_mul _
        _ ≤ (2 * R) ^ N / (N.factorial : ℝ) := ih
  let M : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), (2 * R) ^ k / (k.factorial : ℝ)
  refine ⟨M, by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), (2 * R) ^ k / (k.factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp [M]; linarith, fun n => ?_⟩
  have hle_sum : ∀ k ≤ N, (2 * R) ^ k / (k.factorial : ℝ) ≤ M := fun k hk => by
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => (2 * R) ^ j / (j.factorial : ℝ))
      (fun _ _ => by positivity) hk_mem
    dsimp [M]; linarith
  rcases le_or_gt n N with hle | hgt
  · exact hle_sum n hle
  · rw [show n = N + (n - N) by omega]; exact le_trans (htail (n - N)) (hle_sum N le_rfl)

private lemma summable_exp_abs (t : ℝ) :
    Summable (fun m : ℕ => |t ^ m / (m.factorial : ℝ)|) := by
  obtain ⟨M, _, hM⟩ := exp_dom_bound (abs_nonneg t)
  have hgeom : Summable (fun n : ℕ => M * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hgeom
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  have heq : |t| ^ n / (n.factorial : ℝ) = ((2 * |t|) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by
    have h21 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow]
    calc |t| ^ n / (n.factorial : ℝ)
        = |t| ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by rw [h21, mul_one]
      _ = (2 : ℝ) ^ n * |t| ^ n / (n.factorial : ℝ) * (1 / 2 : ℝ) ^ n := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

private lemma summable_exp_term (t : ℝ) : Summable (fun m : ℕ => t ^ m / (m.factorial : ℝ)) :=
  (summable_exp_abs t).of_abs

private lemma pow_quad_rem (m : ℕ) {R x h : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (hxh : |x + h| ≤ R) :
    |(x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h| ≤
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hid : (x + h) ^ (m + 2) - x ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * h =
          x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h) +
          h * ((x + h) ^ (m + 1) - x ^ (m + 1)) := by
        push_cast; rw [pow_succ, pow_succ]; ring
      have hlip : ∀ k : ℕ, |(x + h) ^ k - x ^ k| ≤ (k : ℝ) * R ^ (k - 1) * |h| := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          cases k with
          | zero => simp
          | succ k =>
            have h1 : (x + h) ^ (k + 2) - x ^ (k + 2) =
                (x + h) * ((x + h) ^ (k + 1) - x ^ (k + 1)) + x ^ (k + 1) * h := by ring
            rw [h1]
            have h2 := abs_add_le ((x + h) * ((x + h) ^ (k + 1) - x ^ (k + 1))) (x ^ (k + 1) * h)
            rw [abs_mul, abs_mul, abs_pow] at h2
            have h3 := mul_le_mul hxh ihk (abs_nonneg _) hR
            have h4 : |x| ^ (k + 1) * |h| ≤ R ^ (k + 1) * |h| :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (k + 1)) (abs_nonneg h)
            have hc : R * (((k + 1 : ℕ) : ℝ) * R ^ k * |h|) + R ^ (k + 1) * |h| =
                ((k + 2 : ℕ) : ℝ) * R ^ (k + 1) * |h| := by
              push_cast; rw [pow_succ]; ring
            rw [show k + 1 + 1 - 1 = k + 1 by omega]
            rw [show k + 1 - 1 = k by omega] at h3
            exact le_trans h2 (by linarith)
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega]
      rw [hid]
      have htri := abs_add_le
        (x * ((x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h))
        (h * ((x + h) ^ (m + 1) - x ^ (m + 1)))
      rw [abs_mul, abs_mul] at htri
      have h1 : |x| * |(x + h) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x ^ m * h| ≤
          R * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * R ^ (m - 1) * h ^ 2) := by
        simpa [Nat.add_sub_cancel] using mul_le_mul hx ih (abs_nonneg _) hR
      have h2 : |h| * |(x + h) ^ (m + 1) - x ^ (m + 1)| ≤ ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by
        have hstep := mul_le_mul_of_nonneg_left (hlip (m + 1)) (abs_nonneg h)
        rw [show m + 1 - 1 = m by omega] at hstep
        have hsq : |h| * |h| = h ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
        have hrew : |h| * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|) = ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by
          calc |h| * (((m + 1 : ℕ) : ℝ) * R ^ m * |h|)
              = ((m + 1 : ℕ) : ℝ) * R ^ m * (|h| * |h|) := by ring
            _ = ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2 := by rw [hsq]
        rwa [hrew] at hstep
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_zero, mul_zero, zero_mul, pow_zero, mul_one,
          Nat.cast_one] at h1 h2 htri ⊢
        push_cast
        have hsq0 : 0 ≤ h ^ 2 := sq_nonneg h
        linarith
      | succ m =>
        have h1' : R * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m * h ^ 2) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 := by
          rw [pow_succ]; ring
        rw [show m + 1 - 1 = m by omega, h1'] at h1
        have hcalc : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 +
            ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 ≤
            ((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) * R ^ (m + 1) * h ^ 2 := by
          have hnn : 0 ≤ R ^ (m + 1) * h ^ 2 := mul_nonneg (pow_nonneg hR (m + 1)) (sq_nonneg h)
          have hcoef : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) ≤
              ((m + 1 + 2 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith
          nlinarith
        linarith

private lemma exp_zero_own : TINT_COR_00013_exp 0 = 1 := by
  unfold TINT_COR_00013_exp
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

private lemma hasDerivAt_exp_own (x : ℝ) :
    HasDerivAt TINT_COR_00013_exp (TINT_COR_00013_exp x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let R := |x| + 1
  have hR : 0 ≤ R := by positivity
  have hsumR : Summable (fun m : ℕ => R ^ m / (m.factorial : ℝ)) := by
    have := summable_exp_abs R
    refine this.congr fun m => by rw [abs_of_nonneg (by positivity)]
  let C := ∑' m : ℕ, R ^ m / (m.factorial : ℝ)
  have hC0 : 0 ≤ C := tsum_nonneg fun _ => by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / (2 * (C + 1))), lt_min zero_lt_one (by positivity), fun h hh hhnz => ?_⟩
  simp only [Real.dist_eq, sub_zero] at hh ⊢
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hhnz
  have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hxh : |x + h| ≤ R := le_trans (abs_add_le x h) (by dsimp [R]; linarith)
  have hxR : |x| ≤ R := by dsimp [R]; linarith
  -- Desplazamiento `∑' m, (m+1) x^m / (m+1)! = exp x`
  have hshift : TINT_COR_00013_exp x =
      ∑' m : ℕ, ((m : ℝ) * x ^ (m - 1)) / (m.factorial : ℝ) := by
    have hsum_sh : Summable (fun m : ℕ => ((m : ℝ) * x ^ (m - 1)) / (m.factorial : ℝ)) := by
      have h1 : Summable (fun m : ℕ => x ^ m / (m.factorial : ℝ)) := summable_exp_term x
      rw [← summable_nat_add_iff 1]
      refine h1.congr fun m => ?_
      rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
    rw [hsum_sh.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    unfold TINT_COR_00013_exp
    congr 1; funext m
    rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
  have hdiff_eq : TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x - TINT_COR_00013_exp x * h =
      ∑' m : ℕ, ((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ) := by
    have hs1 := summable_exp_term (x + h)
    have hs2 := summable_exp_term x
    have hs3 : Summable (fun m : ℕ => ((m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine (hs2.mul_right h).congr fun m => ?_
      rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_add_one_ne_zero m]
    have h3eq : TINT_COR_00013_exp x * h =
        ∑' m : ℕ, ((m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ) := by
      rw [hshift, ← tsum_mul_right]
      congr 1; funext m; ring
    rw [h3eq]
    unfold TINT_COR_00013_exp
    rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3]
    congr 1; funext m; ring
  have hmaj : Summable (fun m : ℕ => (((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2) / (m.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 2]
    refine (hsumR.mul_right (h ^ 2)).congr fun m => ?_
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, hfac]
    have h1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hmaj_sum : (∑' m : ℕ, (((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2) / (m.factorial : ℝ)) =
      C * h ^ 2 := by
    rw [hmaj.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    have hmaj1 : Summable (fun m : ℕ =>
        ((((m + 1 : ℕ) : ℝ) * ((m + 1 - 1 : ℕ) : ℝ)) * R ^ (m + 1 - 2) * h ^ 2) / ((m + 1).factorial : ℝ)) :=
      hmaj.comp_injective Nat.succ_injective
    rw [hmaj1.tsum_eq_zero_add]
    simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
    rw [← tsum_mul_right]
    congr 1; funext m
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have heq : m + 1 + 1 = m + 2 := by omega
    rw [heq, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, hfac]
    have h1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hterm_le : ∀ m : ℕ,
      |((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)| ≤
        (((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * R ^ (m - 2) * h ^ 2) / (m.factorial : ℝ) := fun m => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
    exact div_le_div_of_nonneg_right (pow_quad_rem m hR hxR hxh) (by positivity)
  have hsum_abs : Summable (fun m : ℕ =>
      |((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hmaj
  have hrem_le : |TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x - TINT_COR_00013_exp x * h| ≤
      C * h ^ 2 := by
    rw [hdiff_eq, ← hmaj_sum]
    have hnorm : Summable (fun m : ℕ =>
        ‖((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    have habs : |∑' m : ℕ, ((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)| ≤
        ∑' m : ℕ, |((x + h) ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * h) / (m.factorial : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    exact le_trans habs (hsum_abs.tsum_le_tsum hterm_le hmaj)
  have hquot : h⁻¹ * (TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x) - TINT_COR_00013_exp x =
      h⁻¹ * (TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x - TINT_COR_00013_exp x * h) := by
    field_simp [hhnz]
  change |h⁻¹ * (TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x) - TINT_COR_00013_exp x| < ε
  rw [hquot, abs_mul, abs_inv]
  have hh2 : |h| < ε / (2 * (C + 1)) := lt_of_lt_of_le hh (min_le_right _ _)
  have hposh : 0 < |h| := abs_pos.mpr hhnz
  have hbound : |h|⁻¹ * |TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x - TINT_COR_00013_exp x * h| ≤
      C * |h| := by
    calc |h|⁻¹ * |TINT_COR_00013_exp (x + h) - TINT_COR_00013_exp x - TINT_COR_00013_exp x * h|
        ≤ |h|⁻¹ * (C * h ^ 2) := mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr (le_of_lt hposh))
      _ = C * |h| := by
          rw [← sq_abs]
          field_simp [ne_of_gt hposh]
  have hC_lt : C * |h| < ε := by
    have h1 : C * |h| ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (le_of_lt hh2) hC0
    have h2 : C * (ε / (2 * (C + 1))) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt hbound hC_lt

private lemma exp_add_own (t s : ℝ) :
    TINT_COR_00013_exp (t + s) = TINT_COR_00013_exp t * TINT_COR_00013_exp s := by
  let a := t + s
  let h : ℝ → ℝ := fun u => TINT_COR_00013_exp u * TINT_COR_00013_exp (a - u)
  have hderiv : ∀ u : ℝ, HasDerivAt h 0 u := fun u => by
    have h1 := hasDerivAt_exp_own u
    have h2 := (hasDerivAt_exp_own (a - u)).comp u ((hasDerivAt_id u).const_sub a)
    have h3 : HasDerivAt h
        (TINT_COR_00013_exp u * TINT_COR_00013_exp (a - u) +
          TINT_COR_00013_exp u * (TINT_COR_00013_exp (a - u) * -1)) u := h1.mul h2
    have hval : TINT_COR_00013_exp u * TINT_COR_00013_exp (a - u) +
        TINT_COR_00013_exp u * (TINT_COR_00013_exp (a - u) * -1) = 0 := by ring
    rwa [hval] at h3
  have hconst : h t = h 0 := is_const_of_deriv_eq_zero
    (fun u => (hderiv u).differentiableAt) (fun u => (hderiv u).deriv) t 0
  have hat : a - t = s := by dsimp [a]; ring
  simp only [h, hat, sub_zero, exp_zero_own, one_mul] at hconst
  exact hconst.symm

private lemma exp_pos_and_inv_bound :
    (∀ t : ℝ, 0 < TINT_COR_00013_exp t) ∧
    (∀ u : ℝ, 0 ≤ u → TINT_COR_00013_exp (-u) ≤ 1 / (1 + u)) := by
  have hge_nonneg : ∀ u : ℝ, 0 ≤ u → 1 + u ≤ TINT_COR_00013_exp u := fun u hu => by
    unfold TINT_COR_00013_exp
    have hsum := summable_exp_term u
    have h01 : 1 + u = ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ) := by
      simp [Finset.sum_range_succ]
    rw [h01]
    exact hsum.sum_le_tsum (Finset.range 2) (fun m _ => by positivity)
  have hpos : ∀ t : ℝ, 0 < TINT_COR_00013_exp t := fun t => by
    rcases le_or_gt 0 t with ht | ht
    · linarith [hge_nonneg t ht]
    · have hprod : TINT_COR_00013_exp t * TINT_COR_00013_exp (-t) = 1 := by
        rw [← exp_add_own, add_neg_cancel, exp_zero_own]
      have hneg_pos : 0 < TINT_COR_00013_exp (-t) := by linarith [hge_nonneg (-t) (by linarith)]
      nlinarith
  refine ⟨hpos, fun u hu => ?_⟩
  have hprod : TINT_COR_00013_exp (-u) * TINT_COR_00013_exp u = 1 := by
    rw [← exp_add_own, neg_add_cancel, exp_zero_own]
  have hge := hge_nonneg u hu
  rw [le_div_iff₀ (by linarith : 0 < 1 + u)]
  nlinarith [hpos (-u)]

private lemma open_mem_borelSigmaR {U : Set ℝ} (hU : IsOpen U) :
    U ∈ TINT_DEF_00019_borelSigmaR.sets :=
  fun _ hM => hM (Set.mem_setOf_eq.mpr hU)

private lemma closed_mem_borelSigmaR {F : Set ℝ} (hF : IsClosed F) :
    F ∈ TINT_DEF_00019_borelSigmaR.sets := by
  simpa using TINT_DEF_00019_borelSigmaR.compl_mem (open_mem_borelSigmaR hF.isOpen_compl)

private lemma ofReal_of_nonpos {r : ℝ} (hr : r ≤ 0) : ofReal r = 0 :=
  ext_finite (max_eq_right hr)

/-- `TINT-COR-00013` (Parte 2, `choice-use: AC_omega`): La función gaussiana `x ↦ exp(-x²)`
(construida desde la serie de potencias propia `TINT_COR_00013_exp`) es continua, positiva,
pertenece a `ℒ¹(ℝ, λ₁)` y satisface `∫_ℝ exp(-x²) dλ₁(x) = √π`. -/
theorem TINT_COR_00013_gaussian_integral :
    Continuous (fun x : ℝ => TINT_COR_00013_exp (-(x ^ 2))) ∧
    (∀ x : ℝ, 0 < TINT_COR_00013_exp (-(x ^ 2))) ∧
    TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => .finite (TINT_COR_00013_exp (-(x ^ 2)))) ∧
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => ofReal (TINT_COR_00013_exp (-(x ^ 2)))) =
        ofReal (Real.sqrt TINT_PRO_00021_pi) ∧
    TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => .finite (TINT_COR_00013_exp (-(x ^ 2)))) =
        Real.sqrt TINT_PRO_00021_pi := by
  have hpi := TINT_PRO_00021_pi_and_zeros
  have hexp_cont : Continuous TINT_COR_00013_exp :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_own t).continuousAt
  have hg_cont : Continuous (fun x : ℝ => TINT_COR_00013_exp (-(x ^ 2))) :=
    hexp_cont.comp (continuous_pow 2).neg
  have hg_pos : ∀ x : ℝ, 0 < TINT_COR_00013_exp (-(x ^ 2)) :=
    fun x => exp_pos_and_inv_bound.1 (-(x ^ 2))
  have hg_meas1 : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
      (fun x => ofReal (TINT_COR_00013_exp (-(x ^ 2)))) := fun a => by
    have hopen : IsOpen { x : ℝ | a < TINT_COR_00013_exp (-(x ^ 2)) } :=
      isOpen_lt continuous_const hg_cont
    have hset : { x : ℝ | TINT_DEF_00015_ExtReal.finite a <
        (ofReal (TINT_COR_00013_exp (-(x ^ 2)))).toExtReal } =
        { x : ℝ | a < TINT_COR_00013_exp (-(x ^ 2)) } := by
      ext x
      simp only [Set.mem_setOf_eq, ofReal_of_nonneg (le_of_lt (hg_pos x)),
        TINT_DEF_00015_NNExtReal.toExtReal]
      rfl
    rw [hset]
    exact borelR_subset_lebesgue1D (open_mem_borelSigmaR hopen)
  have hg_cont2 : TINT_DEF_00033_IsContinuousOnN Set.univ
      (fun q : Fin 2 → ℝ => TINT_COR_00013_exp (-((q 0) ^ 2 + (q 1) ^ 2))) := by
    have h0 : TINT_DEF_00033_IsContinuousOnN Set.univ (fun q : Fin 2 → ℝ => TINT_COR_00013_exp (-((q 0) ^ 2))) := by
      intro x₀ _ ε hε
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x₀ 0)) ε hε
      exact ⟨δ, hδ, fun y _ hd => by simpa [Real.dist_eq] using hb (by simpa [Real.dist_eq] using hd 0)⟩
    have h1 : TINT_DEF_00033_IsContinuousOnN Set.univ (fun q : Fin 2 → ℝ => TINT_COR_00013_exp (-((q 1) ^ 2))) := by
      intro x₀ _ ε hε
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x₀ 1)) ε hε
      exact ⟨δ, hδ, fun y _ hd => by simpa [Real.dist_eq] using hb (by simpa [Real.dist_eq] using hd 1)⟩
    have hmul := continuousOnN_mul h0 h1
    intro x₀ hx₀ ε hε
    obtain ⟨δ, hδ, hb⟩ := hmul x₀ hx₀ ε hε
    refine ⟨δ, hδ, fun y hy hd => ?_⟩
    have heq : ∀ q : Fin 2 → ℝ, TINT_COR_00013_exp (-((q 0) ^ 2 + (q 1) ^ 2)) =
        TINT_COR_00013_exp (-((q 0) ^ 2)) * TINT_COR_00013_exp (-((q 1) ^ 2)) := fun q => by
      rw [← exp_add_own]; congr 1; ring
    dsimp only; rw [heq y, heq x₀]; exact hb y hy hd
  have hg_meas2 : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma 2)
      (fun q : Fin 2 → ℝ => ofReal (TINT_COR_00013_exp (-((q 0) ^ 2 + (q 1) ^ 2)))) := by
    have h1 := borelMeasurable_of_continuousOnN (U := Set.univ)
      (fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩)
      hg_cont2 (fun q _ => le_of_lt (exp_pos_and_inv_bound.1 _))
    have heq : (fun q : Fin 2 → ℝ => ofReal (TINT_COR_00013_exp (-((q 0) ^ 2 + (q 1) ^ 2))) *
        TINT_DEF_00024_nnIndicator Set.univ q) =
        fun q => ofReal (TINT_COR_00013_exp (-((q 0) ^ 2 + (q 1) ^ 2))) := by
      funext q; simp [TINT_DEF_00024_nnIndicator]
    rw [heq] at h1
    exact fun a => TINT_THM_00025_borel_subset_lebesgue 2 (h1 a)
  -- Paso A: `∫_{ℝ²} exp(-(x²+y²)) dλ_2 = I * I`, distinguiendo explícitamente `I = posInf` vs `I < posInf`
  let I := TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
    (fun x => ofReal (TINT_COR_00013_exp (-(x ^ 2))))
  have hI_sq : TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure 2)
      (fun q : Fin 2 → ℝ => ofReal (TINT_COR_00013_exp (-((q 0) ^ 2 + (q 1) ^ 2)))) = I * I := by
    rw [tonelli_R2 _ hg_meas2]
    have hinner : ∀ x : ℝ, TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun y => ofReal (TINT_COR_00013_exp (-((![x, y] 0) ^ 2 + (![x, y] 1) ^ 2)))) =
        ofReal (TINT_COR_00013_exp (-(x ^ 2))) * I := fun x => by
      have hfn : (fun y : ℝ => ofReal (TINT_COR_00013_exp (-((![x, y] 0) ^ 2 + (![x, y] 1) ^ 2)))) =
          fun y => ofReal (TINT_COR_00013_exp (-(x ^ 2))) * ofReal (TINT_COR_00013_exp (-(y ^ 2))) := by
        funext y
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hadd : TINT_COR_00013_exp (-(x ^ 2 + y ^ 2)) =
            TINT_COR_00013_exp (-(x ^ 2)) * TINT_COR_00013_exp (-(y ^ 2)) := by
          rw [← exp_add_own]; congr 1; ring
        rw [hadd, ofReal_of_nonneg (le_of_lt (hg_pos x)), ofReal_of_nonneg (le_of_lt (hg_pos y)),
          ofReal_of_nonneg (mul_nonneg (le_of_lt (hg_pos x)) (le_of_lt (hg_pos y))), finite_mul_finite]
      rw [hfn]
      exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun y => ofReal (TINT_COR_00013_exp (-(y ^ 2))))
        (fun y => ofReal (TINT_COR_00013_exp (-(y ^ 2))))).2.2.1
        (TINT_COR_00013_exp (-(x ^ 2))) (le_of_lt (hg_pos x))
    simp_rw [hinner]
    cases hIval : I with
    | posInf =>
      rw [posInf_mul_posInf]
      have hfn_inf : (fun x : ℝ => ofReal (TINT_COR_00013_exp (-(x ^ 2))) * posInf) = fun _ => posInf := by
        funext x
        rw [ofReal_of_nonneg (le_of_lt (hg_pos x)), finite_mul_posInf, if_neg (ne_of_gt (hg_pos x))]
      rw [hfn_inf]
      refine le_antisymm (le_posInf _) ?_
      have hIcc_m : Set.Icc (0 : ℝ) 1 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
        borelR_subset_lebesgue1D (closed_mem_borelSigmaR isClosed_Icc)
      have hIcc_1 : TINT_DEF_00022_lebesgueMeasure1D (Set.Icc (0 : ℝ) 1) = 1 := by
        have hEq : TINT_DEF_00022_embed1D '' Set.Icc (0 : ℝ) 1 =
            TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
          ext v; simp only [Set.mem_image, Set.mem_Icc, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
          constructor
          · rintro ⟨x, hx, rfl⟩ _; exact hx
          · intro hv; exact ⟨v 0, hv 0, funext fun i => by fin_cases i; rfl⟩
        change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Icc 0 1) = 1
        rw [hEq, TINT_THM_00025_box_vol.1 _ _ (fun _ => zero_le_one)]
        simp; rfl
      cases hJ : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => posInf) with
      | posInf => exact le_refl posInf
      | finite r hr =>
        have hM_le : ofReal (r + 1) ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => posInf) := by
          calc ofReal (r + 1)
              = ofReal (r + 1) * TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 1) := by rw [hIcc_1, mul_one]
            _ = TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
                  (fun x => ofReal (r + 1) * TINT_DEF_00024_nnIndicator (Set.Icc 0 1) x) :=
                (nnIntegral_const_mul_nnIndicator TINT_DEF_00022_lebesgueMeasure1D _ hIcc_m).symm
            _ ≤ TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => posInf) :=
                (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun _ => le_posInf _
        rw [hJ, ofReal_of_nonneg (by linarith)] at hM_le
        exact False.elim (by linarith [show r + 1 ≤ r from hM_le])
    | finite r hr =>
      have hcomm : (fun x : ℝ => ofReal (TINT_COR_00013_exp (-(x ^ 2))) * finite r hr) =
          fun x => ofReal r * ofReal (TINT_COR_00013_exp (-(x ^ 2))) :=
        funext fun x => by rw [ofReal_of_nonneg hr, mul_comm]
      rw [hcomm]
      exact ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal (TINT_COR_00013_exp (-(x ^ 2))))
        (fun x => ofReal (TINT_COR_00013_exp (-(x ^ 2))))).2.2.1 r hr).trans
        (by rw [ofReal_of_nonneg hr]; exact congrArg (finite r hr * ·) hIval)
  -- Paso B: evaluación por coordenadas polares (`TINT-COR-00013(1)`)
  have hpolar := (TINT_COR_00013_polar_coordinates.2.2.2 _ hg_meas2)
  rw [hI_sq] at hpolar
  have hlen_pi : TINT_DEF_00022_lebesgueMeasure1D (Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi) =
      ofReal (2 * TINT_PRO_00021_pi) := by
    have hEq : TINT_DEF_00022_embed1D '' Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi =
        TINT_DEF_00018_openBox (fun _ : Fin 1 => -TINT_PRO_00021_pi) (fun _ : Fin 1 => TINT_PRO_00021_pi) := by
      ext v; simp only [Set.mem_image, Set.mem_Ioo, TINT_DEF_00018_openBox, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩ _; exact hx
      · intro hv; exact ⟨v 0, hv 0, funext fun i => by fin_cases i; rfl⟩
    change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi) = _
    rw [hEq, TINT_THM_00025_box_vol.2.1 _ _ (fun _ => by linarith [hpi.1])]
    congr 1; simp; ring
  have hIoo_pi_m : Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D (open_mem_borelSigmaR isOpen_Ioo)
  have hinner_polar : ∀ r : ℝ,
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D
        (Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi)
        (fun θ => ofReal (TINT_COR_00013_exp (-((![r * TINT_DEF_00013_cos θ, r * TINT_DEF_00013_sin θ] 0) ^ 2 +
          (![r * TINT_DEF_00013_cos θ, r * TINT_DEF_00013_sin θ] 1) ^ 2))) * ofReal r) =
      ofReal (2 * TINT_PRO_00021_pi) * (ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r) := fun r => by
    unfold TINT_DEF_00026_nnIntegralOn
    have hconst : (fun θ : ℝ =>
        ofReal (TINT_COR_00013_exp (-((![r * TINT_DEF_00013_cos θ, r * TINT_DEF_00013_sin θ] 0) ^ 2 +
          (![r * TINT_DEF_00013_cos θ, r * TINT_DEF_00013_sin θ] 1) ^ 2))) * ofReal r *
          TINT_DEF_00024_nnIndicator (Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi) θ) =
        fun θ => (ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r) *
          TINT_DEF_00024_nnIndicator (Set.Ioo (-TINT_PRO_00021_pi) TINT_PRO_00021_pi) θ := by
      funext θ
      have hsq : (r * TINT_DEF_00013_cos θ) ^ 2 + (r * TINT_DEF_00013_sin θ) ^ 2 = r ^ 2 := by
        have hp := (TINT_PRO_00021_pythagorean θ).1; nlinarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
    rw [hconst, nnIntegral_const_mul_nnIndicator TINT_DEF_00022_lebesgueMeasure1D _ hIoo_pi_m,
      hlen_pi, mul_comm]
  simp_rw [hinner_polar] at hpolar
  -- Paso C: cálculo de `∫_{(0,∞)} r e^{-r²} dλ₁ = 1/2` vía Beppo Levi + Riemann (`TINT-THM-00032`) + TFC2 (`TINT-THM-00010`)
  let radFun : ℝ → ℝ := fun r => r * TINT_COR_00013_exp (-(r ^ 2))
  have hrad_cont : Continuous radFun := continuous_id.mul hg_cont
  have hrad_int_Icc : ∀ k : ℕ,
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 ((k : ℝ) + 1))
        (fun r => ofReal (radFun r)) =
        ofReal ((1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hriem : radFun ∈ TINT_NOT_00002_RiemannSet hk_pos :=
      (TINT_THM_00008_continuous_integrable hk_pos hrad_cont.continuousOn).1
    let G : ℝ → ℝ := fun r => -(1 / 2) * TINT_COR_00013_exp (-(r ^ 2))
    have hG_deriv : ∀ r : ℝ, HasDerivAt G (radFun r) r := fun r => by
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * r)) r := by
        have hm : HasDerivAt (fun t : ℝ => t * t) (1 * r + r * 1) r :=
          (hasDerivAt_id r).mul (hasDerivAt_id r)
        have hfn : (fun t : ℝ => t * t) = fun t => t ^ 2 := funext fun t => (sq t).symm
        have hv : 1 * r + r * 1 = 2 * r := by ring
        rw [hfn, hv] at hm
        exact hm.neg
      have h2 := (hasDerivAt_exp_own (-(r ^ 2))).comp r h1
      have h3 : HasDerivAt G (-(1 / 2 : ℝ) * (TINT_COR_00013_exp (-(r ^ 2)) * -(2 * r))) r :=
        h2.const_mul (-(1 / 2 : ℝ))
      have hval : -(1 / 2 : ℝ) * (TINT_COR_00013_exp (-(r ^ 2)) * -(2 * r)) = radFun r := by
        dsimp only [radFun]; ring
      rwa [hval] at h3
    have hftc := TINT_THM_00010_ftc2 hriem
      (fun r _ => (hG_deriv r).continuousAt.continuousWithinAt)
      (fun r _ => hG_deriv r)
    have hrl := (TINT_THM_00032_riemann_subset_lebesgue hk_pos hriem).2.2
    rw [hftc] at hrl
    have heval : TINT_NOT_00001_evalBar G 0 ((k : ℝ) + 1) =
        (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 := by
      unfold TINT_NOT_00001_evalBar
      dsimp only [G]
      rw [show -((0 : ℝ) ^ 2) = 0 by ring, exp_zero_own]; ring
    rw [heval] at hrl
    -- Igualamos `nnIntegralOn` con `l1IntegralOnR` (ya que `radFun ≥ 0` en `[0, k+1]`)
    have hfn_pos : (fun r : ℝ => extPosPart (.finite (radFun r * TINT_DEF_00024_indicator (Set.Icc 0 ((k : ℝ) + 1)) r))) =
        fun r => ofReal (radFun r) * TINT_DEF_00024_nnIndicator (Set.Icc 0 ((k : ℝ) + 1)) r := by
      funext r
      by_cases hr : r ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1)
      · have hrad_nn : 0 ≤ radFun r := mul_nonneg hr.1 (le_of_lt (hg_pos r))
        simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hr, mul_one,
          extPosPart, ofReal_of_nonneg hrad_nn]
      · simp only [TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hr, mul_zero,
          extPosPart]
        exact ext_finite (max_eq_right (le_refl 0))
    have hfn_neg : (fun r : ℝ => extNegPart (.finite (radFun r * TINT_DEF_00024_indicator (Set.Icc 0 ((k : ℝ) + 1)) r))) =
        fun _ => 0 := by
      funext r
      by_cases hr : r ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1)
      · have hrad_nn : 0 ≤ radFun r := mul_nonneg hr.1 (le_of_lt (hg_pos r))
        simp only [TINT_DEF_00024_indicator, if_pos hr, mul_one, extNegPart]
        exact ext_finite (max_eq_right (by linarith))
      · simp only [TINT_DEF_00024_indicator, if_neg hr, mul_zero, extNegPart]
        exact ext_finite (max_eq_right (by norm_num))
    have hL1 := (TINT_THM_00032_riemann_subset_lebesgue hk_pos hriem).2.1
    have hfin_pos : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D
        (fun r => ofReal (radFun r) * TINT_DEF_00024_nnIndicator (Set.Icc 0 ((k : ℝ) + 1)) r) < posInf := by
      rw [← hfn_pos]; exact hL1.2.1
    have hneg_zero : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => (0 : TINT_DEF_00015_NNExtReal)) = 0 :=
      (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
        (nnMeasurable_const _ 0)).1.mpr ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem,
        TINT_DEF_00022_lebesgueMeasure1D.empty, fun _ _ => rfl⟩
    have htoReal : (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 ((k : ℝ) + 1))
        (fun r => ofReal (radFun r))).toReal =
        (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 := by
      rw [l1IntegralOnR_eq_mul_indicator] at hrl
      unfold l1IntegralR TINT_DEF_00028_l1Integral ofRealFun at hrl
      rw [hfn_pos, hfn_neg, hneg_zero] at hrl
      simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00015_NNExtReal.toReal] using hrl
    have hval_nn : 0 ≤ (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 := by
      have hle := exp_pos_and_inv_bound.2 (((k : ℝ) + 1) ^ 2) (by positivity)
      have hlt1 : 1 / (1 + ((k : ℝ) + 1) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    cases hEq : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 ((k : ℝ) + 1))
        (fun r => ofReal (radFun r)) with
    | posInf => exact False.elim (lt_irrefl _ (hEq ▸ hfin_pos))
    | finite v hv =>
      rw [hEq] at htoReal
      rw [ofReal_of_nonneg hval_nn]
      exact ext_finite htoReal
  have hrad_total : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0)
      (fun r => ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r) = ofReal (1 / 2) := by
    have hrad_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun r => ofReal (radFun r)) := by
      intro a
      by_cases ha : a < 0
      · have heq : { r : ℝ | TINT_DEF_00015_ExtReal.finite a < (ofReal (radFun r)).toExtReal } = Set.univ := by
          ext r; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          cases ofReal (radFun r) with
          | posInf => trivial
          | finite v hv => exact show a < v from lt_of_lt_of_le ha hv
        rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · have ha0 : 0 ≤ a := le_of_not_gt ha
        have heq : { r : ℝ | TINT_DEF_00015_ExtReal.finite a < (ofReal (radFun r)).toExtReal } =
            { r : ℝ | a < radFun r } := by
          ext r; simp only [Set.mem_setOf_eq]
          by_cases hr : 0 ≤ radFun r
          · rw [ofReal_of_nonneg hr]; rfl
          · rw [ofReal_of_nonpos (le_of_not_ge hr)]
            exact ⟨fun h => False.elim (not_lt.mpr ha0 h), fun h => False.elim (hr (le_trans ha0 (le_of_lt h)))⟩
        rw [heq]
        exact borelR_subset_lebesgue1D (open_mem_borelSigmaR (isOpen_lt continuous_const hrad_cont))
    let gk : ℕ → ℝ → TINT_DEF_00015_NNExtReal := fun k r =>
      ofReal (radFun r) * TINT_DEF_00024_nnIndicator (Set.Icc 0 ((k : ℝ) + 1)) r
    have hgk_m : ∀ k, TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (gk k) := fun k =>
      nnMeasurable_mul hrad_m (nnMeasurable_nnIndicator (borelR_subset_lebesgue1D (closed_mem_borelSigmaR isClosed_Icc)))
    have hgk_mono : ∀ k r, gk k r ≤ gk (k + 1) r := fun k r => by
      dsimp only [gk]
      by_cases hr : r ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1)
      · have hr' : r ∈ Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) + 1) :=
          ⟨hr.1, by push_cast; linarith [hr.2]⟩
        rw [TINT_DEF_00024_nnIndicator, if_pos hr, TINT_DEF_00024_nnIndicator, if_pos hr']
      · rw [TINT_DEF_00024_nnIndicator, if_neg hr, mul_zero]; exact zero_le _
    have hbl := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D gk hgk_m hgk_mono).2
    have hsup_eq : nnSeqSup gk = fun r => ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r *
        TINT_DEF_00024_nnIndicator (Set.Ioi 0) r := by
      funext r
      by_cases hr : 0 < r
      · rw [nnIndicator_of_mem (Set.mem_Ioi.mpr hr), mul_one]
        have hmul_eq : ofReal (radFun r) = ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r := by
          dsimp only [radFun]
          rw [ofReal_of_nonneg (mul_nonneg (le_of_lt hr) (le_of_lt (hg_pos r))),
            ofReal_of_nonneg (le_of_lt (hg_pos r)), ofReal_of_nonneg (le_of_lt hr), finite_mul_finite]
          exact ext_finite (mul_comm _ _)
        rw [← hmul_eq]
        refine le_antisymm (nnSup_le ?_) ?_
        · rintro _ ⟨k, rfl⟩
          dsimp only [gk]
          by_cases hk : r ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1)
          · rw [nnIndicator_of_mem hk, mul_one]
          · rw [nnIndicator_of_not_mem hk, mul_zero]; exact zero_le _
        · obtain ⟨k, hk⟩ := exists_nat_gt r
          have hmem : r ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1) := ⟨le_of_lt hr, by linarith⟩
          have hval : gk k r = ofReal (radFun r) := by
            dsimp only [gk]; rw [nnIndicator_of_mem hmem, mul_one]
          exact hval ▸ le_nnSup ⟨k, rfl⟩
      · rw [nnIndicator_of_not_mem (by simpa [Set.mem_Ioi] using hr), mul_zero]
        refine le_antisymm (nnSup_le ?_) (zero_le _)
        rintro _ ⟨k, rfl⟩
        dsimp only [gk]
        rcases eq_or_lt_of_le (le_of_not_gt hr) with rfl | hneg
        · rw [show radFun 0 = 0 by simp [radFun], ofReal_of_nonneg (le_refl 0)]
          change (0 : TINT_DEF_00015_NNExtReal) * _ ≤ 0
          rw [zero_mul]
        · have hnot : r ∉ Set.Icc (0 : ℝ) ((k : ℝ) + 1) := fun h => not_le.mpr hneg h.1
          rw [nnIndicator_of_not_mem hnot, mul_zero]
    unfold TINT_DEF_00026_nnIntegralOn
    rw [← hsup_eq, hbl]
    refine le_antisymm (nnSup_le ?_) ?_
    · rintro _ ⟨k, rfl⟩
      change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 ((k : ℝ) + 1))
        (fun r => ofReal (radFun r)) ≤ ofReal (1 / 2)
      rw [hrad_int_Icc k]
      have hpos_e : 0 < TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2)) := exp_pos_and_inv_bound.1 _
      have hval_nn : 0 ≤ (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 := by
        have hle := exp_pos_and_inv_bound.2 (((k : ℝ) + 1) ^ 2) (by positivity)
        have hlt1 : 1 / (1 + ((k : ℝ) + 1) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      rw [ofReal_of_nonneg hval_nn, ofReal_of_nonneg (by norm_num)]
      show (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 ≤ 1 / 2
      linarith
    · cases hsup : TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gk k)) with
      | posInf => exact le_posInf _
      | finite v hv =>
        rw [ofReal_of_nonneg (by norm_num)]
        show (1 / 2 : ℝ) ≤ v
        by_contra hlt; push Not at hlt
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - 2 * v))
        have hkle : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (gk k) ≤ finite v hv :=
          hsup ▸ le_nnSup ⟨k, rfl⟩
        change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc 0 ((k : ℝ) + 1))
          (fun r => ofReal (radFun r)) ≤ finite v hv at hkle
        rw [hrad_int_Icc k] at hkle
        have hle_e := exp_pos_and_inv_bound.2 (((k : ℝ) + 1) ^ 2) (by positivity)
        have hval_nn : 0 ≤ (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 := by
          have hlt1 : 1 / (1 + ((k : ℝ) + 1) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        rw [ofReal_of_nonneg hval_nn] at hkle
        have hreal : (1 - TINT_COR_00013_exp (-(((k : ℝ) + 1) ^ 2))) / 2 ≤ v := hkle
        have hsmall : 1 / (1 + ((k : ℝ) + 1) ^ 2) < 1 - 2 * v := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ (by linarith : 0 < 1 - 2 * v)).mp hk
          have h2 : (k : ℝ) < 1 + ((k : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith
        linarith
  -- Sustituimos `hrad_total` en `hpolar` para obtener `I * I = ofReal π`
  have hI_sq_pi : I * I = ofReal TINT_PRO_00021_pi := by
    rw [hpolar]
    unfold TINT_DEF_00026_nnIntegralOn
    have hassoc : (fun r : ℝ =>
        ofReal (2 * TINT_PRO_00021_pi) * (ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r) *
          TINT_DEF_00024_nnIndicator (Set.Ioi 0) r) =
        fun r => ofReal (2 * TINT_PRO_00021_pi) *
          (ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r * TINT_DEF_00024_nnIndicator (Set.Ioi 0) r) :=
      funext fun r => mul_assoc _ _ _
    rw [hassoc,
      (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D
        (fun r => ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r * TINT_DEF_00024_nnIndicator (Set.Ioi 0) r)
        (fun r => ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r * TINT_DEF_00024_nnIndicator (Set.Ioi 0) r)).2.2.1
        (2 * TINT_PRO_00021_pi) (by linarith [hpi.1])]
    change ofReal (2 * TINT_PRO_00021_pi) *
      TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioi 0)
        (fun r => ofReal (TINT_COR_00013_exp (-(r ^ 2))) * ofReal r) = _
    rw [hrad_total, ofReal_of_nonneg (by linarith [hpi.1]), ofReal_of_nonneg (by norm_num),
      ofReal_of_nonneg (le_of_lt hpi.1), finite_mul_finite]
    exact ext_finite (by ring)
  have hI_val : I = ofReal (Real.sqrt TINT_PRO_00021_pi) := by
    cases hIeq : I with
    | posInf =>
      rw [hIeq, posInf_mul_posInf, ofReal_of_nonneg (le_of_lt hpi.1)] at hI_sq_pi
      exact False.elim (by cases hI_sq_pi)
    | finite v hv =>
      rw [hIeq, finite_mul_finite, ofReal_of_nonneg (le_of_lt hpi.1)] at hI_sq_pi
      have hvsq : v * v = TINT_PRO_00021_pi := congrArg TINT_DEF_00015_NNExtReal.toReal hI_sq_pi
      have hv_eq : v = Real.sqrt TINT_PRO_00021_pi := by
        rw [← hvsq, ← sq, Real.sqrt_sq hv]
      rw [ofReal_of_nonneg (Real.sqrt_nonneg _)]
      exact ext_finite hv_eq
  -- Conclusión en `ℒ¹(ℝ, λ₁)`
  have hg_ext_m : TINT_DEF_00023_LebesgueMeasurableR
      (fun x => .finite (TINT_COR_00013_exp (-(x ^ 2)))) := fun a => by
    have h1 := hg_meas1 a
    have hset : { x : ℝ | TINT_DEF_00015_ExtReal.finite a < .finite (TINT_COR_00013_exp (-(x ^ 2))) } =
        { x : ℝ | TINT_DEF_00015_ExtReal.finite a < (ofReal (TINT_COR_00013_exp (-(x ^ 2)))).toExtReal } := by
      ext x; simp [ofReal_of_nonneg (le_of_lt (hg_pos x)), TINT_DEF_00015_NNExtReal.toExtReal]
    rw [hset]; exact h1
  have hpos_fn : (fun x : ℝ => extPosPart (.finite (TINT_COR_00013_exp (-(x ^ 2))))) =
      fun x => ofReal (TINT_COR_00013_exp (-(x ^ 2))) := funext fun x => by
    simp only [extPosPart, ofReal_of_nonneg (le_of_lt (hg_pos x))]
  have hneg_fn : (fun x : ℝ => extNegPart (.finite (TINT_COR_00013_exp (-(x ^ 2))))) = fun _ => 0 :=
    funext fun x => by
      simp only [extNegPart]
      exact ext_finite (max_eq_right (by linarith [hg_pos x]))
  have hneg_zero : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => (0 : TINT_DEF_00015_NNExtReal)) = 0 :=
    (TINT_PRO_00032_zero_and_finite_ae TINT_DEF_00022_lebesgueMeasure1D
      (nnMeasurable_const _ 0)).1.mpr ⟨∅, TINT_DEF_00022_lebesgueSigma1D.empty_mem,
      TINT_DEF_00022_lebesgueMeasure1D.empty, fun _ _ => rfl⟩
  have hL1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => .finite (TINT_COR_00013_exp (-(x ^ 2)))) := by
    refine ⟨hg_ext_m, ?_, ?_⟩
    · rw [hpos_fn]
      change I < posInf
      rw [hI_val, ofReal_of_nonneg (Real.sqrt_nonneg _)]
      exact finite_lt_posInf _ _
    · rw [hneg_fn, hneg_zero]
      exact finite_lt_posInf 0 (le_refl 0)
  have hl1_val : TINT_DEF_00028_l1Integral TINT_DEF_00022_lebesgueMeasure1D
      (fun x => .finite (TINT_COR_00013_exp (-(x ^ 2)))) = Real.sqrt TINT_PRO_00021_pi := by
    unfold TINT_DEF_00028_l1Integral
    rw [hpos_fn, hneg_fn, hneg_zero]
    change I.toReal - (0 : TINT_DEF_00015_NNExtReal).toReal = _
    rw [hI_val, ofReal_of_nonneg (Real.sqrt_nonneg _)]
    simp [TINT_DEF_00015_NNExtReal.toReal]
  exact ⟨hg_cont, hg_pos, hL1, hI_val, hl1_val⟩

end TratadoIntegracion.Chapter7.ChangeOfVariables
