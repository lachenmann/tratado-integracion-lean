import TratadoIntegracion.Chapter7.FubiniTonelli

/-!
# Capítulo 7 (§7.5) — Transformaciones lineales y acción sobre la medida de Lebesgue en `ℝⁿ`

Certificación formal en Lean 4 de los 4 nodos de §7.5 de `TINT-C07 v1.0.0`:
- `TINT-DEF-00032` (§7.5.1, `choice-use: none`): aplicaciones lineales, matrices `n × n`,
  norma matricial `ℓ_∞`, determinante de Leibniz por inversiones en `Equiv.Perm (Fin n)`,
  matrices elementales (`P_{pq}`, `D_p(c)`, `E_{pq}(c)`) y grupo ortogonal `O(n)`.
- `TINT-LEM-00009` (§7.5.2, `choice-use: none`): propiedades por filas del determinante de Leibniz,
  eliminación determinista de Gauss en forma escalonada reducida, multiplicatividad
  `det(AB) = det(A) det(B)`, traspuesta `det(Aᵀ) = det(A)`, criterio de invertibilidad,
  `|det Q| = 1` para `Q ∈ O(n)` y cota Lipschitz / homeomorfismo en la topología `𝒯_n`.
- `TINT-THM-00039` (§7.5.3, `choice-use: AC_omega`): transformación lineal de la medida de
  Lebesgue `λ_n(T(E)) = |det T| · λ_n(E)` (casos invertible y singular) y fórmulas integrales
  lineales para funciones no negativas y en `ℒ¹(ℝⁿ, λ_n)`.
- `TINT-COR-00012` (§7.5.4, `choice-use: AC_omega`): invariancia de `ℒ(ℝⁿ)`, `λ_n` y las integrales
  de Lebesgue bajo isometrías afines ortogonales `x ↦ Qx + v` (`Q ∈ O(n)`).
-/

namespace TratadoIntegracion.Chapter7.LinearLebesgue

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
open TratadoIntegracion.Chapter7.ExtensionCompletion
open TratadoIntegracion.Chapter7.ProductMeasure
open TratadoIntegracion.Chapter7.FubiniTonelli

/-! ### `TINT-DEF-00032` (§7.5.1, `choice-use: none`): Aplicaciones lineales, determinante de Leibniz, matrices elementales y grupo ortogonal -/

/-- Aplicación lineal `T : ℝⁿ → ℝⁿ`. -/
def TINT_DEF_00032_IsLinearMapRn {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (α β : ℝ) (x y : Fin n → ℝ),
    T (fun i => α * x i + β * y i) = fun i => α * T x i + β * T y i

/-- Espacio `M_n(ℝ)` de matrices reales `n × n`. -/
abbrev TINT_DEF_00032_MatrixRn (n : ℕ) := Fin n → Fin n → ℝ

/-- Vector de la base canónica `e_j ∈ ℝⁿ`. -/
def TINT_DEF_00032_stdBasis {n : ℕ} (j : Fin n) : Fin n → ℝ :=
  fun i => if i = j then 1 else 0

/-- Acción lineal `T_A(x) = Ax` asociada a una matriz `A ∈ M_n(ℝ)`. -/
def TINT_DEF_00032_matApply {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

/-- Matriz asociada a una aplicación `T : ℝⁿ → ℝⁿ` (cuya `j`-ésima columna es `T(e_j)`). -/
def TINT_DEF_00032_matOfLinear {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) :
    TINT_DEF_00032_MatrixRn n :=
  fun i j => T (TINT_DEF_00032_stdBasis j) i

/-- Producto matricial `(AB)_{ij} = ∑_k a_{ik} b_{kj}`. -/
def TINT_DEF_00032_matMul {n : ℕ} (A B : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_MatrixRn n :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Matriz identidad `I_n ∈ M_n(ℝ)`. -/
def TINT_DEF_00032_matId (n : ℕ) : TINT_DEF_00032_MatrixRn n :=
  fun i j => if i = j then 1 else 0

/-- Matriz traspuesta `(Aᵀ)_{ij} = a_{ji}`. -/
def TINT_DEF_00032_matTranspose {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_MatrixRn n :=
  fun i j => A j i

/-- Predicado de invertibilidad `A ∈ GL_n(ℝ)`. -/
def TINT_DEF_00032_IsInvertibleMat {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) : Prop :=
  ∃ B : TINT_DEF_00032_MatrixRn n,
    TINT_DEF_00032_matMul A B = TINT_DEF_00032_matId n ∧
    TINT_DEF_00032_matMul B A = TINT_DEF_00032_matId n

/-- Norma vectorial `‖x‖_∞ = max_i |x_i|` (vale `0` si `n = 0`). -/
def TINT_DEF_00032_vecInfNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => |x i|)
  else 0

/-- Norma matricial `‖A‖_∞ = max_i ∑_j |a_{ij}|` (vale `0` si `n = 0`). -/
def TINT_DEF_00032_matInfNorm {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => ∑ j : Fin n, |A i j|)
  else 0

/-- Número de inversiones `I(σ) = #{(r, s) : r < s ∧ σ(r) > σ(s)}` de una permutación `σ ∈ S_n`. -/
def TINT_DEF_00032_permInversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

/-- Signo `sgn(σ) = (-1)^{I(σ)} ∈ {-1, 1}` de una permutación `σ ∈ S_n`. -/
def TINT_DEF_00032_permSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (TINT_DEF_00032_permInversions σ)

/-- Determinante de Leibniz `det(A) = ∑_{σ ∈ S_n} sgn(σ) ∏_i a_{i, σ(i)}` construido desde cero. -/
def TINT_DEF_00032_leibnizDet {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), TINT_DEF_00032_permSign σ * ∏ i : Fin n, A i (σ i)

/-- Matriz elemental de permutación `P_{pq}` (intercambia las coordenadas `p` y `q`). -/
def TINT_DEF_00032_permMat {n : ℕ} (p q : Fin n) : TINT_DEF_00032_MatrixRn n :=
  fun i j => if j = Equiv.swap p q i then 1 else 0

/-- Matriz elemental de escalado coordenado `D_p(c)`. -/
def TINT_DEF_00032_scaleMat {n : ℕ} (p : Fin n) (c : ℝ) : TINT_DEF_00032_MatrixRn n :=
  fun i j => if i = j then (if i = p then c else 1) else 0

/-- Matriz elemental de cizalla `E_{pq}(c)` (`x_p ↦ x_p + c x_q`). -/
def TINT_DEF_00032_shearMat {n : ℕ} (p q : Fin n) (c : ℝ) : TINT_DEF_00032_MatrixRn n :=
  fun i j => (if i = j then 1 else 0) + (if i = p ∧ j = q then c else 0)

/-- Grupo ortogonal `O(n)`: matrices `Q ∈ M_n(ℝ)` tales que `Qᵀ Q = I_n`. -/
def TINT_DEF_00032_IsOrthogonalMat {n : ℕ} (Q : TINT_DEF_00032_MatrixRn n) : Prop :=
  TINT_DEF_00032_matMul (TINT_DEF_00032_matTranspose Q) Q = TINT_DEF_00032_matId n

/-! ### Propiedades algebraicas básicas de matrices, normas y signos de permutaciones -/

lemma matApply_linear {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_IsLinearMapRn (TINT_DEF_00032_matApply A) := by
  intro α β x y
  ext i
  simp only [TINT_DEF_00032_matApply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma matApply_stdBasis {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) (j : Fin n) :
    TINT_DEF_00032_matApply A (TINT_DEF_00032_stdBasis j) = fun i => A i j := by
  ext i
  simp [TINT_DEF_00032_matApply, TINT_DEF_00032_stdBasis]

lemma matOfLinear_matApply {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matOfLinear (TINT_DEF_00032_matApply A) = A := by
  ext i j
  simp [TINT_DEF_00032_matOfLinear, matApply_stdBasis]

lemma matApply_matOfLinear {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : TINT_DEF_00032_IsLinearMapRn T) (x : Fin n → ℝ) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_matOfLinear T) x = T x := by
  have hzero : T (fun _ => 0) = fun _ => 0 := by
    have h := hT 0 0 (fun _ => 0) (fun _ => 0)
    simpa using h
  have hadd : ∀ u v : Fin n → ℝ, T (fun i => u i + v i) = fun i => T u i + T v i := by
    intro u v
    have h := hT 1 1 u v
    simpa using h
  have hsmul : ∀ (c : ℝ) (u : Fin n → ℝ), T (fun i => c * u i) = fun i => c * T u i := by
    intro c u
    have h := hT c 0 u (fun _ => 0)
    simpa using h
  have hsum : ∀ (S : Finset (Fin n)),
      T (fun i => ∑ j ∈ S, x j * TINT_DEF_00032_stdBasis j i) =
        fun i => ∑ j ∈ S, x j * T (TINT_DEF_00032_stdBasis j) i := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simpa using hzero
    · intro a s ha ih
      have h1 : (fun i => ∑ j ∈ insert a s, x j * TINT_DEF_00032_stdBasis j i) =
          fun i => (x a * TINT_DEF_00032_stdBasis a i) +
            ∑ j ∈ s, x j * TINT_DEF_00032_stdBasis j i := by
        ext i; rw [Finset.sum_insert ha]
      rw [h1, hadd, hsmul, ih]
      ext i
      rw [Finset.sum_insert ha]
  have hx : x = fun i => ∑ j : Fin n, x j * TINT_DEF_00032_stdBasis j i := by
    ext i
    simp [TINT_DEF_00032_stdBasis]
  conv_rhs => rw [hx]
  rw [hsum Finset.univ]
  ext i
  simp only [TINT_DEF_00032_matApply, TINT_DEF_00032_matOfLinear]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma matApply_matId {n : ℕ} (x : Fin n → ℝ) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) x = x := by
  ext i
  simp [TINT_DEF_00032_matApply, TINT_DEF_00032_matId]

lemma matApply_matMul {n : ℕ} (A B : TINT_DEF_00032_MatrixRn n) (x : Fin n → ℝ) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_matMul A B) x =
      TINT_DEF_00032_matApply A (TINT_DEF_00032_matApply B x) := by
  ext i
  simp only [TINT_DEF_00032_matApply, TINT_DEF_00032_matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma matMul_assoc {n : ℕ} (A B C : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_matMul A B) C =
      TINT_DEF_00032_matMul A (TINT_DEF_00032_matMul B C) := by
  ext i j
  simp only [TINT_DEF_00032_matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma matId_matMul {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_matId n) A = A := by
  ext i j
  simp [TINT_DEF_00032_matMul, TINT_DEF_00032_matId]

lemma matMul_matId {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matMul A (TINT_DEF_00032_matId n) = A := by
  ext i j
  simp [TINT_DEF_00032_matMul, TINT_DEF_00032_matId]

lemma matApply_sub {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) (x y : Fin n → ℝ) :
    (fun i => TINT_DEF_00032_matApply A x i - TINT_DEF_00032_matApply A y i) =
      TINT_DEF_00032_matApply A (fun i => x i - y i) := by
  ext i
  simp only [TINT_DEF_00032_matApply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma vecInfNorm_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ TINT_DEF_00032_vecInfNorm x := by
  unfold TINT_DEF_00032_vecInfNorm
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg (x i)) (Finset.le_sup' (fun j => |x j|) hi)
  · exact le_refl 0

lemma abs_le_vecInfNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ TINT_DEF_00032_vecInfNorm x := by
  unfold TINT_DEF_00032_vecInfNorm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dif_pos hne]
  exact Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)

lemma vecInfNorm_le {n : ℕ} (x : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |x i| ≤ M) :
    TINT_DEF_00032_vecInfNorm x ≤ M := by
  unfold TINT_DEF_00032_vecInfNorm
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ => h i
  · exact hM

lemma matInfNorm_nonneg {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    0 ≤ TINT_DEF_00032_matInfNorm A := by
  unfold TINT_DEF_00032_matInfNorm
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (Finset.sum_nonneg fun j _ => abs_nonneg (A i j))
      (Finset.le_sup' (fun r => ∑ j : Fin n, |A r j|) hi)
  · exact le_refl 0

lemma row_sum_abs_le_matInfNorm {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) (i : Fin n) :
    ∑ j : Fin n, |A i j| ≤ TINT_DEF_00032_matInfNorm A := by
  unfold TINT_DEF_00032_matInfNorm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dif_pos hne]
  exact Finset.le_sup' (fun r => ∑ j : Fin n, |A r j|) (Finset.mem_univ i)

lemma matInfNorm_le {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ∑ j : Fin n, |A i j| ≤ M) :
    TINT_DEF_00032_matInfNorm A ≤ M := by
  unfold TINT_DEF_00032_matInfNorm
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ => h i
  · exact hM

lemma matInfNorm_matId {n : ℕ} (hn : 1 ≤ n) :
    TINT_DEF_00032_matInfNorm (TINT_DEF_00032_matId n) = 1 := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, |TINT_DEF_00032_matId n i j| = 1 := fun i => by
    rw [Finset.sum_eq_single i]
    · simp [TINT_DEF_00032_matId]
    · intro j _ hji; simp [TINT_DEF_00032_matId, Ne.symm hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  refine le_antisymm (matInfNorm_le _ zero_le_one fun i => (hrow i).le) ?_
  have h0 := row_sum_abs_le_matInfNorm (TINT_DEF_00032_matId n) ⟨0, by omega⟩
  rwa [hrow] at h0

lemma permMat_mul {n : ℕ} (p q : Fin n) (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_permMat p q) A =
      fun i j => A (Equiv.swap p q i) j := by
  ext i j
  simp [TINT_DEF_00032_matMul, TINT_DEF_00032_permMat]

lemma permMat_apply {n : ℕ} (p q : Fin n) (x : Fin n → ℝ) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_permMat p q) x =
      fun i => x (Equiv.swap p q i) := by
  ext i
  simp [TINT_DEF_00032_matApply, TINT_DEF_00032_permMat]

lemma permMat_self_mul {n : ℕ} (p q : Fin n) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_permMat p q) (TINT_DEF_00032_permMat p q) =
      TINT_DEF_00032_matId n := by
  rw [permMat_mul]
  ext i j
  simp [TINT_DEF_00032_permMat, TINT_DEF_00032_matId, eq_comm]

lemma scaleMat_mul {n : ℕ} (p : Fin n) (c : ℝ) (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_scaleMat p c) A =
      fun i j => (if i = p then c else 1) * A i j := by
  ext i j
  simp [TINT_DEF_00032_matMul, TINT_DEF_00032_scaleMat]

lemma scaleMat_apply {n : ℕ} (p : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_scaleMat p c) x =
      fun i => (if i = p then c else 1) * x i := by
  ext i
  simp [TINT_DEF_00032_matApply, TINT_DEF_00032_scaleMat]

lemma scaleMat_inv_mul {n : ℕ} (p : Fin n) {c : ℝ} (hc : c ≠ 0) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_scaleMat p c) (TINT_DEF_00032_scaleMat p c⁻¹) =
      TINT_DEF_00032_matId n := by
  rw [scaleMat_mul]
  ext i j
  simp only [TINT_DEF_00032_scaleMat, TINT_DEF_00032_matId]
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p
    · subst hip; simp [mul_inv_cancel₀ hc]
    · simp [hip]
  · simp [hij]

lemma shearMat_mul {n : ℕ} (p q : Fin n) (c : ℝ) (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat p q c) A =
      fun i j => A i j + if i = p then c * A q j else 0 := by
  ext i j
  simp only [TINT_DEF_00032_matMul, TINT_DEF_00032_shearMat, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * A k j) = A i j := by simp
  have h2 : (∑ k : Fin n, (if i = p ∧ k = q then c else 0) * A k j) =
      if i = p then c * A q j else 0 := by
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  rw [h1, h2]

lemma shearMat_apply {n : ℕ} (p q : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat p q c) x =
      fun i => x i + if i = p then c * x q else 0 := by
  ext i
  simp only [TINT_DEF_00032_matApply, TINT_DEF_00032_shearMat, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * x k) = x i := by simp
  have h2 : (∑ k : Fin n, (if i = p ∧ k = q then c else 0) * x k) =
      if i = p then c * x q else 0 := by
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  rw [h1, h2]

lemma shearMat_inv_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c : ℝ) :
    TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat p q c) (TINT_DEF_00032_shearMat p q (-c)) =
      TINT_DEF_00032_matId n := by
  rw [shearMat_mul]
  ext i j
  simp only [TINT_DEF_00032_shearMat, TINT_DEF_00032_matId]
  by_cases hip : i = p
  · subst hip
    have hqp : ¬ (q = i) := hpq.symm
    by_cases hjq : j = q
    · subst hjq
      simp [hpq, hqp]
    · have hqj : ¬ (q = j) := Ne.symm hjq
      simp [hjq, hqj, hqp]
  · simp [hip]

/-! ### Propiedades combinatorias de `permInversions` y `permSign` -/

lemma permInversions_one {n : ℕ} :
    TINT_DEF_00032_permInversions (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold TINT_DEF_00032_permInversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  simp only [Equiv.Perm.coe_one, id_eq, not_and, not_lt]
  exact le_of_lt

lemma permSign_one {n : ℕ} :
    TINT_DEF_00032_permSign (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [TINT_DEF_00032_permSign, permInversions_one]

lemma permInversions_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TINT_DEF_00032_permInversions σ⁻¹ = TINT_DEF_00032_permInversions σ := by
  unfold TINT_DEF_00032_permInversions
  refine Finset.card_bij (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ⁻¹.injective h.2) (σ⁻¹.injective h.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(σ q.2, σ q.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.2, by simpa using hq.1⟩

lemma permSign_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TINT_DEF_00032_permSign σ⁻¹ = TINT_DEF_00032_permSign σ := by
  simp [TINT_DEF_00032_permSign, permInversions_inv]

/-- Paridad de inversiones bajo composición: `I(σ) + I(σ * τ) ≡ I(τ⁻¹) (mod 2)`. -/
lemma permInversions_mul_parity {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (TINT_DEF_00032_permInversions σ + TINT_DEF_00032_permInversions (σ * τ)) % 2 =
      TINT_DEF_00032_permInversions τ⁻¹ % 2 := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if τ⁻¹ p.1 < τ⁻¹ p.2 then (τ⁻¹ p.1, τ⁻¹ p.2) else (τ⁻¹ p.2, τ⁻¹ p.1)
  have hφ_mem : ∀ p ∈ pairs, φ p ∈ pairs := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp only [φ]
    split_ifs with hlt
    · exact hlt
    · have hne : τ⁻¹ p.1 ≠ τ⁻¹ p.2 := fun h => ne_of_lt hp (τ⁻¹.injective h)
      exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
  have hφ_inj : Set.InjOn φ (pairs : Set (Fin n × Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only [φ] at heq
    split_ifs at heq with h1 h2 h2
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (τ⁻¹.injective heq.1) (τ⁻¹.injective heq.2)
    · simp only [Prod.mk.injEq] at heq
      have h1' := τ⁻¹.injective heq.1
      have h2' := τ⁻¹.injective heq.2
      exact False.elim (lt_asymm hp₁ (h1' ▸ h2' ▸ hp₂))
    · simp only [Prod.mk.injEq] at heq
      have h1' := τ⁻¹.injective heq.1
      have h2' := τ⁻¹.injective heq.2
      exact False.elim (lt_asymm hp₁ (h1' ▸ h2' ▸ hp₂))
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (τ⁻¹.injective heq.2) (τ⁻¹.injective heq.1)
  have hφ_bij : ∀ q ∈ pairs, ∃ p ∈ pairs, φ p = q := by
    intro q hq
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases hlt : τ q.1 < τ q.2
    · refine ⟨(τ q.1, τ q.2), ?_, ?_⟩
      · simp [pairs, hlt]
      · simp [φ, hq]
    · have hne : τ q.1 ≠ τ q.2 := fun h => ne_of_lt hq (τ.injective h)
      have hgt : τ q.2 < τ q.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      refine ⟨(τ q.2, τ q.1), ?_, ?_⟩
      · simp [pairs, hgt]
      · dsimp only [φ]
        have hτinv : ∀ a, τ⁻¹ (τ a) = a := fun a => τ.symm_apply_apply a
        rw [hτinv, hτinv, if_neg (not_lt.mpr (le_of_lt hq))]
  let ind : Equiv.Perm (Fin n) → Fin n × Fin n → ℕ :=
    fun ρ p => if ρ p.2 < ρ p.1 then 1 else 0
  have hcard : ∀ ρ : Equiv.Perm (Fin n),
      TINT_DEF_00032_permInversions ρ = ∑ p ∈ pairs, ind ρ p := fun ρ => by
    unfold TINT_DEF_00032_permInversions
    rw [show Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ρ p.2 < ρ p.1) =
        pairs.filter (fun p => ρ p.2 < ρ p.1) by
          ext p; simp [pairs]]
    rw [Finset.card_filter]
  rw [hcard σ, hcard (σ * τ), hcard τ⁻¹]
  have hreindex : ∑ p ∈ pairs, ind (σ * τ) p = ∑ p ∈ pairs, ind (σ * τ) (φ p) := by
    symm
    exact Finset.sum_bij (fun p _ => φ p) hφ_mem (fun a ha b hb h => hφ_inj ha hb h)
      (fun q hq => let ⟨p, hp, hEq⟩ := hφ_bij q hq; ⟨p, hp, hEq⟩)
      (fun _ _ => rfl)
  rw [hreindex, ← Finset.sum_add_distrib]
  have hterm : ∀ p ∈ pairs,
      (ind σ p + ind (σ * τ) (φ p)) % 2 = ind τ⁻¹ p % 2 := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hneσ : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hp (σ.injective h)
    have hneτ : τ⁻¹ p.1 ≠ τ⁻¹ p.2 := fun h => ne_of_lt hp (τ⁻¹.injective h)
    dsimp only [φ, ind]
    have hτapp : ∀ a, (σ * τ) (τ⁻¹ a) = σ a := fun a => by
      change σ (τ (τ.symm a)) = σ a
      rw [τ.apply_symm_apply]
    by_cases hτ : τ⁻¹ p.1 < τ⁻¹ p.2
    · rw [if_pos hτ, if_neg (not_lt.mpr (le_of_lt hτ))]
      dsimp only
      rw [hτapp, hτapp]
      by_cases hσ : σ p.2 < σ p.1
      · simp [hσ]
      · simp [hσ]
    · have hτ' : τ⁻¹ p.2 < τ⁻¹ p.1 := lt_of_le_of_ne (le_of_not_gt hτ) hneτ.symm
      rw [if_neg hτ, if_pos hτ']
      dsimp only
      rw [hτapp, hτapp]
      by_cases hσ : σ p.2 < σ p.1
      · rw [if_pos hσ, if_neg (not_lt.mpr (le_of_lt hσ))]
      · have hσ' : σ p.1 < σ p.2 := lt_of_le_of_ne (le_of_not_gt hσ) hneσ
        rw [if_neg hσ, if_pos hσ']
  have hsum_mod : ∀ (S : Finset (Fin n × Fin n)) (f g : Fin n × Fin n → ℕ),
      (∀ p ∈ S, f p % 2 = g p % 2) → (∑ p ∈ S, f p) % 2 = (∑ p ∈ S, g p) % 2 := by
    intro S f g
    refine Finset.induction_on S (fun _ => by simp) fun a s ha ih hfg => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
      hfg a (Finset.mem_insert_self a s), ih (fun p hp => hfg p (Finset.mem_insert_of_mem hp)),
      ← Nat.add_mod]
  exact hsum_mod pairs (fun p => ind σ p + ind (σ * τ) (φ p)) (fun p => ind τ⁻¹ p) hterm

lemma permSign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    TINT_DEF_00032_permSign (σ * τ) =
      TINT_DEF_00032_permSign σ * TINT_DEF_00032_permSign τ := by
  unfold TINT_DEF_00032_permSign
  rw [← pow_add, ← permInversions_inv τ]
  have hpar := permInversions_mul_parity σ τ
  have hpar' : TINT_DEF_00032_permInversions (σ * τ) % 2 =
      (TINT_DEF_00032_permInversions σ + TINT_DEF_00032_permInversions τ⁻¹) % 2 := by
    omega
  rw [neg_one_pow_eq_pow_mod_two, hpar', ← neg_one_pow_eq_pow_mod_two]

/-- Una transposición `swap p q` (`p ≠ q`) tiene un número impar de inversiones, luego `sgn = -1`. -/
lemma permSign_swap {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    TINT_DEF_00032_permSign (Equiv.swap p q) = -1 := by
  suffices hlt : ∀ {a b : Fin n}, a < b →
      TINT_DEF_00032_permSign (Equiv.swap a b) = -1 by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact hlt h
    · rw [Equiv.swap_comm]; exact hlt h
  intro a b hab
  unfold TINT_DEF_00032_permSign
  rw [neg_one_pow_eq_pow_mod_two]
  have hodd : TINT_DEF_00032_permInversions (Equiv.swap a b) % 2 = 1 := by
    let S := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun x => x.1 < x.2 ∧ Equiv.swap a b x.2 < Equiv.swap a b x.1)
    let M₁ := (Finset.univ : Finset (Fin n)).filter (fun t => a < t ∧ t < b)
    let A₁ : Finset (Fin n × Fin n) := M₁.image (fun t => (a, t))
    let A₂ : Finset (Fin n × Fin n) := M₁.image (fun t => (t, b))
    have hS_eq : S = insert (a, b) (A₁ ∪ A₂) := by
      ext ⟨r, s⟩
      simp only [S, A₁, A₂, M₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hrs, hswap⟩
        by_cases hra : r = a
        · by_cases hsb : s = b
          · left; exact ⟨hra, hsb⟩
          · right; left
            have hsa : s ≠ a := ne_of_gt (hra ▸ hrs)
            rw [hra, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hsa hsb] at hswap
            exact ⟨s, ⟨hra ▸ hrs, hswap⟩, hra.symm, rfl⟩
        · by_cases hrb : r = b
          · have hsa : s ≠ a := ne_of_gt (lt_trans hab (hrb ▸ hrs))
            have hsb : s ≠ b := ne_of_gt (hrb ▸ hrs)
            rw [hrb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hsa hsb] at hswap
            exact False.elim (lt_asymm (lt_trans hab (hrb ▸ hrs)) hswap)
          · by_cases hsb : s = b
            · right; right
              rw [hsb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hra hrb] at hswap
              exact ⟨r, ⟨hswap, hsb ▸ hrs⟩, rfl, hsb.symm⟩
            · by_cases hsa : s = a
              · rw [hsa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hra hrb] at hswap
                exact False.elim (lt_asymm (lt_trans (hsa ▸ hrs) hab) hswap)
              · rw [Equiv.swap_apply_of_ne_of_ne hra hrb,
                  Equiv.swap_apply_of_ne_of_ne hsa hsb] at hswap
                exact False.elim (lt_asymm hrs hswap)
      · rintro (⟨rfl, rfl⟩ | ⟨t, ⟨hat, htb⟩, rfl, rfl⟩ | ⟨t, ⟨hat, htb⟩, rfl, rfl⟩)
        · exact ⟨hab, by simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hab⟩
        · exact ⟨hat, by
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hat) (ne_of_lt htb)]
            exact htb⟩
        · exact ⟨htb, by
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hat) (ne_of_lt htb)]
            exact hat⟩
    have hnotmem : (a, b) ∉ A₁ ∪ A₂ := by
      simp only [Finset.mem_union, A₁, A₂, M₁, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq, not_or, not_exists, not_and]
      refine ⟨fun t ⟨_, htb⟩ h => lt_irrefl b (h ▸ htb),
        fun t ⟨hat, _⟩ h _ => lt_irrefl a (h ▸ hat)⟩
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A₁, A₂, M₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨t₁, ⟨_, ht₁b⟩, rfl⟩ := hx1
      obtain ⟨t₂, ⟨ha₂, _⟩, heq⟩ := hx2
      simp only [Prod.mk.injEq] at heq
      exact lt_irrefl a (heq.1 ▸ ha₂)
    have hcard1 : A₁.card = M₁.card :=
      Finset.card_image_of_injective M₁ (fun _ _ h => (Prod.mk.inj h).2)
    have hcard2 : A₂.card = M₁.card :=
      Finset.card_image_of_injective M₁ (fun _ _ h => (Prod.mk.inj h).1)
    change S.card % 2 = 1
    rw [hS_eq, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
      hcard1, hcard2]
    omega
  rw [hodd, pow_one]

/-! ### `TINT-LEM-00009` (§7.5.2, `choice-use: none`): Determinante, Gauss determinista y continuidad Lipschitz -/

/-- Parte (1a): `det(I_n) = 1`. -/
lemma leibnizDet_matId (n : ℕ) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matId n) = 1 := by
  unfold TINT_DEF_00032_leibnizDet
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [permSign_one, TINT_DEF_00032_matId]
  · intro σ _ hσ
    have hex : ∃ i : Fin n, i ≠ σ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext fun i => (h i).symm)
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod : (∏ i : Fin n, TINT_DEF_00032_matId n i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [TINT_DEF_00032_matId, hi₀])
    rw [hprod, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ 1))

/-- Parte (1b): linealidad del determinante de Leibniz en la fila `p`. -/
lemma leibnizDet_row_linear {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) (p : Fin n)
    (α β : ℝ) (u v : Fin n → ℝ) :
    TINT_DEF_00032_leibnizDet (fun i j => if i = p then α * u j + β * v j else A i j) =
      α * TINT_DEF_00032_leibnizDet (fun i j => if i = p then u j else A i j) +
      β * TINT_DEF_00032_leibnizDet (fun i j => if i = p then v j else A i j) := by
  unfold TINT_DEF_00032_leibnizDet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsplit : ∀ (r : Fin n → ℝ),
      (∏ i : Fin n, (if i = p then r (σ i) else A i (σ i))) =
        r (σ p) * ∏ i ∈ Finset.univ.erase p, A i (σ i) := fun r => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [hsplit (fun j => α * u j + β * v j), hsplit u, hsplit v]
  ring

/-- Parte (1c): intercambiar dos filas distintas cambia el signo de `det`. -/
lemma leibnizDet_permMat_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_DEF_00032_permMat p q) A) =
      -TINT_DEF_00032_leibnizDet A := by
  rw [permMat_mul]
  unfold TINT_DEF_00032_leibnizDet
  let τ : Equiv.Perm (Fin n) := Equiv.swap p q
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight]
  rw [permSign_mul, permSign_swap hpq]
  have hprod : (∏ i : Fin n, A (τ i) ((σ * τ) i)) = ∏ i : Fin n, A i (σ i) := by
    simpa [Equiv.Perm.coe_mul, Function.comp_apply] using
      (Equiv.prod_comp τ (fun i => A i (σ i)))
  rw [hprod]
  ring

/-- Si dos filas distintas de `A` coinciden, entonces `det(A) = 0`. -/
lemma leibnizDet_eq_zero_of_row_eq {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (A : TINT_DEF_00032_MatrixRn n) (hrow : ∀ j, A p j = A q j) :
    TINT_DEF_00032_leibnizDet A = 0 := by
  have h1 := leibnizDet_permMat_mul hpq A
  have hEq : TINT_DEF_00032_matMul (TINT_DEF_00032_permMat p q) A = A := by
    rw [permMat_mul]
    ext i j
    by_cases hip : i = p
    · subst hip; rw [Equiv.swap_apply_left]; exact (hrow j).symm
    · by_cases hiq : i = q
      · subst hiq; rw [Equiv.swap_apply_right]; exact hrow j
      · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
  rw [hEq] at h1
  linarith

/-- Parte (1d): escalado de una fila `det(D_p(c) A) = c det(A)`. -/
lemma leibnizDet_scaleMat_mul {n : ℕ} (p : Fin n) (c : ℝ)
    (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_DEF_00032_scaleMat p c) A) =
      c * TINT_DEF_00032_leibnizDet A := by
  have hEq : TINT_DEF_00032_matMul (TINT_DEF_00032_scaleMat p c) A =
      fun i j => if i = p then c * A p j + 0 * (0 : ℝ) else A i j := by
    rw [scaleMat_mul]
    ext i j
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  rw [hEq, leibnizDet_row_linear A p c 0 (fun j => A p j) (fun _ => 0)]
  have hA : (fun i j => if i = p then A p j else A i j) = A := by
    ext i j; by_cases hip : i = p <;> simp [hip]
  rw [hA, zero_mul, add_zero]

/-- Si una fila de `A` es nula, entonces `det(A) = 0`. -/
lemma leibnizDet_eq_zero_of_row_zero {n : ℕ} (p : Fin n)
    (A : TINT_DEF_00032_MatrixRn n) (hrow : ∀ j, A p j = 0) :
    TINT_DEF_00032_leibnizDet A = 0 := by
  have hEq : TINT_DEF_00032_matMul (TINT_DEF_00032_scaleMat p 0) A = A := by
    rw [scaleMat_mul]
    ext i j
    by_cases hip : i = p
    · subst hip; simp [hrow j]
    · simp [hip]
  have h1 := leibnizDet_scaleMat_mul p 0 A
  rw [hEq, zero_mul] at h1
  exact h1

/-- Parte (1e): cizalla elemental `det(E_{pq}(c) A) = det(A)` (`p ≠ q`). -/
lemma leibnizDet_shearMat_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c : ℝ)
    (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat p q c) A) =
      TINT_DEF_00032_leibnizDet A := by
  have hEq : TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat p q c) A =
      fun i j => if i = p then 1 * A p j + c * A q j else A i j := by
    rw [shearMat_mul]
    ext i j
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  rw [hEq, leibnizDet_row_linear A p 1 c (fun j => A p j) (fun j => A q j)]
  have hA : (fun i j => if i = p then A p j else A i j) = A := by
    ext i j; by_cases hip : i = p <;> simp [hip]
  have hdup : TINT_DEF_00032_leibnizDet (fun i j => if i = p then A q j else A i j) = 0 :=
    leibnizDet_eq_zero_of_row_eq hpq _ fun j => by simp [hpq.symm]
  rw [hA, hdup, one_mul, mul_zero, add_zero]

/-- Tipo inductivo de matrices elementales para la eliminación de Gauss (`TINT-LEM-00009`). -/
inductive TINT_LEM_00009_ElemMat (n : ℕ) where
  | perm (p q : Fin n) (hpq : p ≠ q)
  | scale (p : Fin n) (c : ℝ) (hc : c ≠ 0)
  | shear (p q : Fin n) (hpq : p ≠ q) (c : ℝ)

/-- Matriz `n × n` asociada a una matriz elemental. -/
def TINT_LEM_00009_ElemMat.toMat {n : ℕ} :
    TINT_LEM_00009_ElemMat n → TINT_DEF_00032_MatrixRn n
  | .perm p q _ => TINT_DEF_00032_permMat p q
  | .scale p c _ => TINT_DEF_00032_scaleMat p c
  | .shear p q _ c => TINT_DEF_00032_shearMat p q c

/-- Inversa elemental de una matriz elemental. -/
noncomputable def TINT_LEM_00009_ElemMat.inv {n : ℕ} :
    TINT_LEM_00009_ElemMat n → TINT_LEM_00009_ElemMat n
  | .perm p q hpq => .perm p q hpq
  | .scale p c hc => .scale p c⁻¹ (inv_ne_zero hc)
  | .shear p q hpq c => .shear p q hpq (-c)

/-- Producto finito de una lista de matrices elementales. -/
def TINT_LEM_00009_elemListProd {n : ℕ} :
    List (TINT_LEM_00009_ElemMat n) → TINT_DEF_00032_MatrixRn n
  | [] => TINT_DEF_00032_matId n
  | F :: Fs => TINT_DEF_00032_matMul F.toMat (TINT_LEM_00009_elemListProd Fs)

lemma elemMat_mul_inv {n : ℕ} (F : TINT_LEM_00009_ElemMat n) :
    TINT_DEF_00032_matMul F.toMat F.inv.toMat = TINT_DEF_00032_matId n ∧
    TINT_DEF_00032_matMul F.inv.toMat F.toMat = TINT_DEF_00032_matId n := by
  cases F with
  | perm p q _ => exact ⟨permMat_self_mul p q, permMat_self_mul p q⟩
  | scale p c hc =>
    refine ⟨scaleMat_inv_mul p hc, ?_⟩
    have h := scaleMat_inv_mul p (inv_ne_zero hc)
    rwa [inv_inv] at h
  | shear p q hpq c =>
    refine ⟨shearMat_inv_mul hpq c, ?_⟩
    have h := shearMat_inv_mul hpq (-c)
    rwa [neg_neg] at h

lemma elemMat_det_mul {n : ℕ} (F : TINT_LEM_00009_ElemMat n) (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul F.toMat A) =
      TINT_DEF_00032_leibnizDet F.toMat * TINT_DEF_00032_leibnizDet A := by
  cases F with
  | perm p q hpq =>
    dsimp only [TINT_LEM_00009_ElemMat.toMat]
    have h1 := leibnizDet_permMat_mul hpq A
    have h2 := leibnizDet_permMat_mul hpq (TINT_DEF_00032_matId n)
    rw [matMul_matId, leibnizDet_matId] at h2
    rw [h1, h2]; ring
  | scale p c _ =>
    dsimp only [TINT_LEM_00009_ElemMat.toMat]
    have h1 := leibnizDet_scaleMat_mul p c A
    have h2 := leibnizDet_scaleMat_mul p c (TINT_DEF_00032_matId n)
    rw [matMul_matId, leibnizDet_matId, mul_one] at h2
    rw [h1, h2]
  | shear p q hpq c =>
    dsimp only [TINT_LEM_00009_ElemMat.toMat]
    have h1 := leibnizDet_shearMat_mul hpq c A
    have h2 := leibnizDet_shearMat_mul hpq c (TINT_DEF_00032_matId n)
    rw [matMul_matId, leibnizDet_matId] at h2
    rw [h1, h2, one_mul]

lemma elemMat_det_ne_zero {n : ℕ} (F : TINT_LEM_00009_ElemMat n) :
    TINT_DEF_00032_leibnizDet F.toMat ≠ 0 := by
  cases F with
  | perm p q hpq =>
    dsimp only [TINT_LEM_00009_ElemMat.toMat]
    have h := leibnizDet_permMat_mul hpq (TINT_DEF_00032_matId n)
    rw [matMul_matId, leibnizDet_matId] at h
    rw [h]; norm_num
  | scale p c hc =>
    dsimp only [TINT_LEM_00009_ElemMat.toMat]
    have h := leibnizDet_scaleMat_mul p c (TINT_DEF_00032_matId n)
    rw [matMul_matId, leibnizDet_matId, mul_one] at h
    rwa [h]
  | shear p q hpq c =>
    dsimp only [TINT_LEM_00009_ElemMat.toMat]
    have h := leibnizDet_shearMat_mul hpq c (TINT_DEF_00032_matId n)
    rw [matMul_matId, leibnizDet_matId] at h
    rw [h]; norm_num

lemma elemListProd_append {n : ℕ} (L₁ L₂ : List (TINT_LEM_00009_ElemMat n)) :
    TINT_LEM_00009_elemListProd (L₁ ++ L₂) =
      TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L₁) (TINT_LEM_00009_elemListProd L₂) := by
  induction L₁ with
  | nil => simp [TINT_LEM_00009_elemListProd, matId_matMul]
  | cons F Fs ih =>
    simp only [List.cons_append, TINT_LEM_00009_elemListProd, ih, matMul_assoc]

lemma elemListProd_det_mul {n : ℕ} (L : List (TINT_LEM_00009_ElemMat n))
    (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A) =
      TINT_DEF_00032_leibnizDet (TINT_LEM_00009_elemListProd L) * TINT_DEF_00032_leibnizDet A := by
  induction L with
  | nil => simp [TINT_LEM_00009_elemListProd, matId_matMul, leibnizDet_matId]
  | cons F Fs ih =>
    simp only [TINT_LEM_00009_elemListProd]
    rw [matMul_assoc, elemMat_det_mul, ih, elemMat_det_mul, mul_assoc]

lemma elemListProd_det_ne_zero {n : ℕ} (L : List (TINT_LEM_00009_ElemMat n)) :
    TINT_DEF_00032_leibnizDet (TINT_LEM_00009_elemListProd L) ≠ 0 := by
  induction L with
  | nil => simp [TINT_LEM_00009_elemListProd, leibnizDet_matId]
  | cons F Fs ih =>
    simp only [TINT_LEM_00009_elemListProd]
    rw [elemMat_det_mul]
    exact mul_ne_zero (elemMat_det_ne_zero F) ih

lemma elemListProd_inv {n : ℕ} (L : List (TINT_LEM_00009_ElemMat n)) :
    TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L)
      (TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv)) =
        TINT_DEF_00032_matId n ∧
    TINT_DEF_00032_matMul
      (TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv))
      (TINT_LEM_00009_elemListProd L) = TINT_DEF_00032_matId n := by
  induction L with
  | nil => simp [TINT_LEM_00009_elemListProd, matId_matMul]
  | cons F Fs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      elemListProd_append, TINT_LEM_00009_elemListProd, matMul_matId]
    constructor
    · rw [matMul_assoc, ← matMul_assoc (TINT_LEM_00009_elemListProd Fs), ih.1, matId_matMul]
      exact (elemMat_mul_inv F).1
    · rw [matMul_assoc, ← matMul_assoc F.inv.toMat, (elemMat_mul_inv F).2, matId_matMul]
      exact ih.2

/-- Eliminación de Gauss en una columna `j` con pivote normalizado en la fila `r`:
anula todas las demás entradas de la columna `j` sin modificar las columnas `< j`. -/
private lemma gauss_clear_col {n : ℕ} (j r : Fin n) (R : TINT_DEF_00032_MatrixRn n)
    (hRpiv : R r j = 1)
    (hRzero_r : ∀ c : Fin n, c.val < j.val → R r c = 0) :
    ∃ L : List (TINT_LEM_00009_ElemMat n),
      let R' := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) R
      (∀ i c : Fin n, c.val < j.val → R' i c = R i c) ∧
      (∀ i : Fin n, R' i j = if i = r then 1 else 0) ∧
      (∀ c : Fin n, R' r c = R r c) := by
  suffices hstep : ∀ k : ℕ, k ≤ n →
      ∃ L : List (TINT_LEM_00009_ElemMat n),
        let R' := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) R
        (∀ i c : Fin n, c.val < j.val → R' i c = R i c) ∧
        (∀ i : Fin n, i.val < k → R' i j = if i = r then 1 else 0) ∧
        (∀ c : Fin n, R' r c = R r c) by
    obtain ⟨L, h1, h2, h3⟩ := hstep n (le_refl n)
    exact ⟨L, h1, fun i => h2 i i.isLt, h3⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], fun _ _ _ => by simp [TINT_LEM_00009_elemListProd, matId_matMul],
      fun i hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ => by simp [TINT_LEM_00009_elemListProd, matId_matMul]⟩
  | succ k ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk)
    let R' := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) R
    let kFin : Fin n := ⟨k, hk⟩
    by_cases hkr : kFin = r
    · refine ⟨L, h1, fun i hi => ?_, h3⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact h2 i hlt
      · have hir : i = r := by
          have : i = kFin := Fin.ext heq
          exact this.trans hkr
        subst hir
        simpa [R', h3 j] using hRpiv
    · let F := TINT_LEM_00009_ElemMat.shear kFin r hkr (-R' kFin j)
      refine ⟨F :: L, ?_, ?_, ?_⟩
      · intro i c hc
        show (TINT_DEF_00032_matMul (TINT_DEF_00032_matMul F.toMat (TINT_LEM_00009_elemListProd L)) R) i c = R i c
        rw [matMul_assoc]
        change (TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat kFin r (-R' kFin j)) R') i c = R i c
        rw [shearMat_mul]
        dsimp only
        have hrc : R' r c = 0 := (h3 c).trans (hRzero_r c hc)
        by_cases hik : i = kFin
        · subst hik; rw [if_pos rfl, hrc, mul_zero, add_zero]; exact h1 kFin c hc
        · rw [if_neg hik, add_zero]; exact h1 i c hc
      · intro i hi
        show (TINT_DEF_00032_matMul (TINT_DEF_00032_matMul F.toMat (TINT_LEM_00009_elemListProd L)) R) i j = _
        rw [matMul_assoc]
        change (TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat kFin r (-R' kFin j)) R') i j = _
        rw [shearMat_mul]
        dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · have hik : i ≠ kFin := fun h => ne_of_lt hlt (congrArg Fin.val h)
          rw [if_neg hik, add_zero]; exact h2 i hlt
        · have hik : i = kFin := Fin.ext heq
          subst hik
          have hrj : R' r j = 1 := (h3 j).trans hRpiv
          rw [if_pos rfl, if_neg hkr, hrj]; ring
      · intro c
        show (TINT_DEF_00032_matMul (TINT_DEF_00032_matMul F.toMat (TINT_LEM_00009_elemListProd L)) R) r c = R r c
        rw [matMul_assoc]
        change (TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat kFin r (-R' kFin j)) R') r c = R r c
        rw [shearMat_mul]
        dsimp only
        have hrk : r ≠ kFin := Ne.symm hkr
        rw [if_neg hrk, add_zero]; exact h3 c

/-- Forma escalonada reducida por filas (RREF) de una matriz `R ∈ M_n(ℝ)`. -/
def TINT_LEM_00009_IsRREF {n : ℕ} (R : TINT_DEF_00032_MatrixRn n) : Prop :=
  ∃ (r : ℕ) (hr : r ≤ n) (pivCol : Fin r → Fin n),
    StrictMono pivCol ∧
    (∀ k : Fin r, R ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ (pivCol k) = 1) ∧
    (∀ k : Fin r, ∀ i : Fin n, i.val ≠ k.val → R i (pivCol k) = 0) ∧
    (∀ k : Fin r, ∀ c : Fin n, c.val < (pivCol k).val →
      R ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ c = 0) ∧
    (∀ i : Fin n, r ≤ i.val → ∀ c : Fin n, R i c = 0)

/-- Invariante de eliminación de Gauss hasta las primeras `j` columnas (`j ≤ n`). -/
private lemma gauss_reduce_prefix {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) (j : ℕ) (hj : j ≤ n) :
    ∃ (L : List (TINT_LEM_00009_ElemMat n)) (r : ℕ) (hr : r ≤ j) (pivCol : Fin r → Fin n),
      let R := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A
      StrictMono pivCol ∧
      (∀ k : Fin r, (pivCol k).val < j) ∧
      (∀ k : Fin r, R ⟨k.val, lt_of_lt_of_le (lt_of_lt_of_le k.isLt hr) hj⟩ (pivCol k) = 1) ∧
      (∀ k : Fin r, ∀ i : Fin n, i.val ≠ k.val → R i (pivCol k) = 0) ∧
      (∀ k : Fin r, ∀ c : Fin n, c.val < (pivCol k).val →
        R ⟨k.val, lt_of_lt_of_le (lt_of_lt_of_le k.isLt hr) hj⟩ c = 0) ∧
      (∀ i : Fin n, r ≤ i.val → ∀ c : Fin n, c.val < j → R i c = 0) := by
  induction j with
  | zero =>
    refine ⟨[], 0, le_refl 0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun _ _ c hc => False.elim (Nat.not_lt_zero _ hc)⟩
  | succ j ih =>
    obtain ⟨L, r, hr, pivCol, hmono, hpivlt, hones, hcolzero, hleftzero, hbotzero⟩ :=
      ih (Nat.le_of_succ_le hj)
    let R := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A
    let jFin : Fin n := ⟨j, hj⟩
    by_cases hex : ∃ i : Fin n, r ≤ i.val ∧ R i jFin ≠ 0
    · -- Elegimos deterministamente el menor índice de fila `p ≥ r` con `R p j ≠ 0`
      let S : Finset (Fin n) := Finset.univ.filter (fun i => r ≤ i.val ∧ R i jFin ≠ 0)
      have hSne : S.Nonempty := by
        obtain ⟨i, hi1, hi2⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1, hi2⟩⟩
      let p : Fin n := S.min' hSne
      have hp_mem : r ≤ p.val ∧ R p jFin ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hr_lt_n : r < n := lt_of_le_of_lt hp_mem.1 p.isLt
      let rFin : Fin n := ⟨r, hr_lt_n⟩
      -- Paso 1: llevar la fila `p` a la fila `r` (si `p ≠ r`)
      let L1 : List (TINT_LEM_00009_ElemMat n) :=
        if hpr : rFin = p then [] else [TINT_LEM_00009_ElemMat.perm rFin p hpr]
      let R1 := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L1) R
      have hR1_top : ∀ i : Fin n, i.val < r → ∀ c : Fin n, R1 i c = R i c := by
        intro i hi c
        dsimp only [R1, L1]
        split_ifs with hpr
        · simp [TINT_LEM_00009_elemListProd, matId_matMul]
        · simp only [TINT_LEM_00009_elemListProd, matMul_matId, TINT_LEM_00009_ElemMat.toMat,
            permMat_mul]
          have hi1 : i ≠ rFin := fun h => ne_of_lt hi (congrArg Fin.val h)
          have hi2 : i ≠ p := fun h => by
            have := congrArg Fin.val h
            omega
          rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      have hR1_bot : ∀ i : Fin n, r ≤ i.val → ∀ c : Fin n, c.val < j → R1 i c = 0 := by
        intro i hi c hc
        dsimp only [R1, L1]
        split_ifs with hpr
        · simp only [TINT_LEM_00009_elemListProd, matId_matMul]
          exact hbotzero i hi c hc
        · simp only [TINT_LEM_00009_elemListProd, matMul_matId, TINT_LEM_00009_ElemMat.toMat,
            permMat_mul]
          by_cases hir : i = rFin
          · subst hir; rw [Equiv.swap_apply_left]; exact hbotzero p hp_mem.1 c hc
          · by_cases hip : i = p
            · subst hip; rw [Equiv.swap_apply_right]; exact hbotzero rFin (le_refl r) c hc
            · rw [Equiv.swap_apply_of_ne_of_ne hir hip]; exact hbotzero i hi c hc
      have hR1_piv_ne : R1 rFin jFin ≠ 0 := by
        dsimp only [R1, L1]
        split_ifs with hpr
        · simp only [TINT_LEM_00009_elemListProd, matId_matMul]
          rw [hpr]; exact hp_mem.2
        · simp only [TINT_LEM_00009_elemListProd, matMul_matId, TINT_LEM_00009_ElemMat.toMat,
            permMat_mul, Equiv.swap_apply_left]
          exact hp_mem.2
      -- Paso 2: normalizar el pivote `R1 rFin jFin` a `1`
      let cval := R1 rFin jFin
      let L2 : List (TINT_LEM_00009_ElemMat n) := [TINT_LEM_00009_ElemMat.scale rFin cval⁻¹ (inv_ne_zero hR1_piv_ne)]
      let R2 := TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L2) R1
      have hR2_top : ∀ i : Fin n, i.val < r → ∀ c : Fin n, R2 i c = R i c := by
        intro i hi c
        simp only [R2, L2, TINT_LEM_00009_elemListProd, matMul_matId, TINT_LEM_00009_ElemMat.toMat,
          scaleMat_mul]
        have hir : i ≠ rFin := fun h => ne_of_lt hi (congrArg Fin.val h)
        rw [if_neg hir, one_mul]
        exact hR1_top i hi c
      have hR2_bot : ∀ i : Fin n, r ≤ i.val → ∀ c : Fin n, c.val < j → R2 i c = 0 := by
        intro i hi c hc
        simp only [R2, L2, TINT_LEM_00009_elemListProd, matMul_matId, TINT_LEM_00009_ElemMat.toMat,
          scaleMat_mul]
        rw [hR1_bot i hi c hc, mul_zero]
      have hR2_piv : R2 rFin jFin = 1 := by
        simp only [R2, L2, TINT_LEM_00009_elemListProd, matMul_matId, TINT_LEM_00009_ElemMat.toMat,
          scaleMat_mul, ite_true]
        exact inv_mul_cancel₀ hR1_piv_ne
      -- Paso 3: anular las restantes filas en la columna `jFin`
      obtain ⟨L3, hR3_left, hR3_colj, hR3_rowr⟩ :=
        gauss_clear_col jFin rFin R2 hR2_piv (fun c hc => hR2_bot rFin (le_refl r) c hc)
      let Lnew := L3 ++ L2 ++ L1 ++ L
      have hRnew : TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd Lnew) A =
          TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L3) R2 := by
        simp only [Lnew, elemListProd_append, matMul_assoc, R2, R1, R]
      let pivNew : Fin (r + 1) → Fin n := fun k =>
        if hk : k.val < r then pivCol ⟨k.val, hk⟩ else jFin
      refine ⟨Lnew, r + 1, Nat.succ_le_succ hr, pivNew, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        dsimp only [pivNew]
        by_cases ha : a.val < r
        · by_cases hb : b.val < r
          · rw [dif_pos ha, dif_pos hb]; exact hmono hab
          · rw [dif_pos ha, dif_neg hb]; exact hpivlt ⟨a.val, ha⟩
        · have hb : ¬ (b.val < r) := by omega
          have : a = b := Fin.ext (by omega)
          exact False.elim (ne_of_lt hab this)
      · intro k
        dsimp only [pivNew]
        split_ifs with hk
        · exact Nat.lt_succ_of_lt (hpivlt ⟨k.val, hk⟩)
        · exact Nat.lt_succ_self j
      · intro k
        rw [hRnew]
        dsimp only [pivNew]
        split_ifs with hk
        · have hc : (pivCol ⟨k.val, hk⟩).val < j := hpivlt ⟨k.val, hk⟩
          rw [hR3_left _ _ hc, hR2_top _ hk]
          exact hones ⟨k.val, hk⟩
        · have hkr : (⟨k.val, lt_of_lt_of_le (lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)) hj⟩ : Fin n) = rFin :=
            Fin.ext (by dsimp [rFin]; omega)
          rw [hkr, hR3_colj rFin, if_pos rfl]
      · intro k i hi
        rw [hRnew]
        dsimp only [pivNew]
        split_ifs with hk
        · have hc : (pivCol ⟨k.val, hk⟩).val < j := hpivlt ⟨k.val, hk⟩
          rw [hR3_left _ _ hc]
          by_cases hir : i.val < r
          · rw [hR2_top i hir]; exact hcolzero ⟨k.val, hk⟩ i hi
          · exact hR2_bot i (Nat.le_of_not_lt hir) _ hc
        · have hir : i ≠ rFin := fun h => hi (by simpa [rFin, h] using show r = k.val by omega)
          rw [hR3_colj i, if_neg hir]
      · intro k c hc
        rw [hRnew]
        dsimp only [pivNew] at hc ⊢
        split_ifs at hc with hk
        · have hcj : c.val < j := lt_trans hc (hpivlt ⟨k.val, hk⟩)
          rw [hR3_left _ _ hcj, hR2_top _ hk]
          exact hleftzero ⟨k.val, hk⟩ c hc
        · have hkr : (⟨k.val, lt_of_lt_of_le (lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)) hj⟩ : Fin n) = rFin :=
            Fin.ext (by dsimp [rFin]; omega)
          rw [hkr, hR3_rowr c]
          exact hR2_bot rFin (le_refl r) c hc
      · intro i hi c hc
        rw [hRnew]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
        · rw [hR3_left i c hlt]
          exact hR2_bot i (Nat.le_of_succ_le hi) c hlt
        · have hcj : c = jFin := Fin.ext heq
          subst hcj
          have hir : i ≠ rFin := fun h => by
            have := congrArg Fin.val h
            dsimp [rFin] at this; omega
          rw [hR3_colj i, if_neg hir]
    · -- Sin pivote en la columna `j`: todas las filas `i ≥ r` tienen `R i j = 0`
      push Not at hex
      refine ⟨L, r, Nat.le_succ_of_le hr, pivCol, hmono,
        fun k => Nat.lt_succ_of_lt (hpivlt k), hones, hcolzero, hleftzero, ?_⟩
      intro i hi c hc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
      · exact hbotzero i hi c hlt
      · have hcj : c = jFin := Fin.ext heq
        subst hcj
        exact hex i hi

/-- `TINT-LEM-00009` (Parte 2, `choice-use: none`): Reducción de Gauss a forma escalonada
reducida por filas (`EA = R`) y dicotomía `R = I_n` vs última fila nula. -/
theorem TINT_LEM_00009_gauss_reduction {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    ∃ L : List (TINT_LEM_00009_ElemMat n),
      let E := TINT_LEM_00009_elemListProd L
      let R := TINT_DEF_00032_matMul E A
      TINT_LEM_00009_IsRREF R ∧
      (R = TINT_DEF_00032_matId n →
        A = TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv) ∧
        TINT_DEF_00032_IsInvertibleMat A ∧
        TINT_DEF_00032_leibnizDet A ≠ 0) ∧
      (R ≠ TINT_DEF_00032_matId n →
        (∀ (hn : 1 ≤ n) (c : Fin n), R ⟨n - 1, by omega⟩ c = 0) ∧
        (∀ (hn : 1 ≤ n) (x : Fin n → ℝ), TINT_DEF_00032_matApply R x ⟨n - 1, by omega⟩ = 0) ∧
        TINT_DEF_00032_leibnizDet A = 0 ∧
        ¬ TINT_DEF_00032_IsInvertibleMat A) := by
  obtain ⟨L, r, hr, pivCol, hmono, _, hones, hcolzero, hleftzero, hbotzero⟩ :=
    gauss_reduce_prefix A n (le_refl n)
  let E := TINT_LEM_00009_elemListProd L
  let R := TINT_DEF_00032_matMul E A
  have hRREF : TINT_LEM_00009_IsRREF R :=
    ⟨r, hr, pivCol, hmono, hones, hcolzero, hleftzero, fun i hi c => hbotzero i hi c c.isLt⟩
  refine ⟨L, hRREF, ?_, ?_⟩
  · intro hId
    have hinv := elemListProd_inv L
    have hA_eq : A = TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv) := by
      calc A = TINT_DEF_00032_matMul (TINT_DEF_00032_matId n) A := (matId_matMul A).symm
        _ = TINT_DEF_00032_matMul
              (TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv)) E) A := by
            rw [hinv.2]
        _ = TINT_DEF_00032_matMul
              (TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv)) R := by
            rw [matMul_assoc]
        _ = TINT_LEM_00009_elemListProd (L.reverse.map TINT_LEM_00009_ElemMat.inv) := by
            dsimp only [R]; rw [hId, matMul_matId]
    have hA_inv : TINT_DEF_00032_IsInvertibleMat A := by
      refine ⟨E, ?_, hId⟩
      rw [hA_eq]; exact hinv.2
    have hdet : TINT_DEF_00032_leibnizDet A ≠ 0 := by
      intro h0
      have h1 : TINT_DEF_00032_leibnizDet R =
          TINT_DEF_00032_leibnizDet E * TINT_DEF_00032_leibnizDet A :=
        elemListProd_det_mul L A
      dsimp only [R] at h1
      rw [hId, leibnizDet_matId, h0, mul_zero] at h1
      norm_num at h1
    exact ⟨hA_eq, hA_inv, hdet⟩
  · intro hneId
    have hr_lt : r < n := by
      rcases lt_or_eq_of_le hr with hlt | hrn
      · exact hlt
      · exfalso
        apply hneId
        -- Como `pivCol : Fin r → Fin n` con `r = n` es estrictamente creciente, `(pivCol k).val = k.val`
        have hpiv_val : ∀ k : Fin r, (pivCol k).val = k.val := by
          have hge : ∀ m (hm : m < r), m ≤ (pivCol ⟨m, hm⟩).val := by
            intro m
            induction m with
            | zero => intro _; exact Nat.zero_le _
            | succ m ih =>
              intro hm
              have hlt' : (pivCol ⟨m, Nat.lt_of_succ_lt hm⟩).val < (pivCol ⟨m + 1, hm⟩).val :=
                hmono (Nat.lt_succ_self m)
              have hle' := ih (Nat.lt_of_succ_lt hm)
              omega
          have hle : ∀ m (hm : m < r), (pivCol ⟨r - 1 - m, by omega⟩).val ≤ r - 1 - m := by
            intro m
            induction m with
            | zero =>
              intro hm
              have hlt_n := (pivCol ⟨r - 1 - 0, by omega⟩).isLt
              omega
            | succ m ih =>
              intro hm
              have hlt' : (pivCol ⟨r - 1 - (m + 1), by omega⟩).val <
                  (pivCol ⟨r - 1 - m, by omega⟩).val :=
                hmono (by show r - 1 - (m + 1) < r - 1 - m; omega)
              have hle' := ih (Nat.lt_of_succ_lt hm)
              omega
          intro k
          have h1 : k.val ≤ (pivCol k).val := hge k.val k.isLt
          have h2 := hle (r - 1 - k.val) (by omega)
          have hidx : (⟨r - 1 - (r - 1 - k.val), by omega⟩ : Fin r) = k := by
            ext; dsimp; omega
          rw [hidx] at h2
          omega
        ext i c
        let cR : Fin r := ⟨c.val, by omega⟩
        have hpc : pivCol cR = c := Fin.ext (hpiv_val cR)
        by_cases hic : i = c
        · subst hic
          rw [show TINT_DEF_00032_matId n i i = 1 from by simp [TINT_DEF_00032_matId]]
          have h1 := hones cR
          rw [hpc] at h1
          exact h1
        · rw [show TINT_DEF_00032_matId n i c = 0 from by simp [TINT_DEF_00032_matId, hic]]
          have h0 := hcolzero cR i (fun h => hic (Fin.ext h))
          rw [hpc] at h0
          exact h0
    have hlast_row : ∀ (hn : 1 ≤ n) (c : Fin n), R ⟨n - 1, by omega⟩ c = 0 := fun hn c =>
      hbotzero ⟨n - 1, by omega⟩ (by show r ≤ n - 1; omega) c c.isLt
    have hlast_apply : ∀ (hn : 1 ≤ n) (x : Fin n → ℝ),
        TINT_DEF_00032_matApply R x ⟨n - 1, by omega⟩ = 0 := fun hn x => by
      simp [TINT_DEF_00032_matApply, hlast_row hn]
    have hdetA : TINT_DEF_00032_leibnizDet A = 0 := by
      have hn : 1 ≤ n := by omega
      have hdetR : TINT_DEF_00032_leibnizDet R = 0 :=
        leibnizDet_eq_zero_of_row_zero ⟨n - 1, by omega⟩ R (hlast_row hn)
      have hmul : TINT_DEF_00032_leibnizDet R =
          TINT_DEF_00032_leibnizDet E * TINT_DEF_00032_leibnizDet A :=
        elemListProd_det_mul L A
      rw [hdetR] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left (elemListProd_det_ne_zero L)
    have hnotinv : ¬ TINT_DEF_00032_IsInvertibleMat A := by
      rintro ⟨B, hAB, _⟩
      have hn : 1 ≤ n := by omega
      have hRB : TINT_DEF_00032_matMul R B = E := by
        dsimp only [R]; rw [matMul_assoc, hAB, matMul_matId]
      have hE_last : ∀ c : Fin n, E ⟨n - 1, by omega⟩ c = 0 := fun c => by
        rw [← hRB]
        simp [TINT_DEF_00032_matMul, hlast_row hn]
      have hdetE0 : TINT_DEF_00032_leibnizDet E = 0 :=
        leibnizDet_eq_zero_of_row_zero ⟨n - 1, by omega⟩ E hE_last
      exact elemListProd_det_ne_zero L hdetE0
    exact ⟨hlast_row, hlast_apply, hdetA, hnotinv⟩

/-- `TINT-LEM-00009` (Parte 1): resumen de propiedades por filas y matrices elementales. -/
theorem TINT_LEM_00009_row_and_elem_ops {n : ℕ} (A : TINT_DEF_00032_MatrixRn n) :
    TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matId n) = 1 ∧
    (∀ (p : Fin n) (α β : ℝ) (u v : Fin n → ℝ),
      TINT_DEF_00032_leibnizDet (fun i j => if i = p then α * u j + β * v j else A i j) =
        α * TINT_DEF_00032_leibnizDet (fun i j => if i = p then u j else A i j) +
        β * TINT_DEF_00032_leibnizDet (fun i j => if i = p then v j else A i j)) ∧
    (∀ {p q : Fin n}, p ≠ q →
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_DEF_00032_permMat p q) A) =
        -TINT_DEF_00032_leibnizDet A ∧
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat p q) = -1) ∧
    (∀ (p : Fin n) (c : ℝ),
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_DEF_00032_scaleMat p c) A) =
        c * TINT_DEF_00032_leibnizDet A ∧
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_scaleMat p c) = c) ∧
    (∀ {p q : Fin n} (c : ℝ), p ≠ q →
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul (TINT_DEF_00032_shearMat p q c) A) =
        TINT_DEF_00032_leibnizDet A ∧
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_shearMat p q c) = 1) := by
  refine ⟨leibnizDet_matId n, fun p α β u v => leibnizDet_row_linear A p α β u v, ?_, ?_, ?_⟩
  · intro p q hpq
    refine ⟨leibnizDet_permMat_mul hpq A, ?_⟩
    have h := leibnizDet_permMat_mul hpq (TINT_DEF_00032_matId n)
    rwa [matMul_matId, leibnizDet_matId] at h
  · intro p c
    refine ⟨leibnizDet_scaleMat_mul p c A, ?_⟩
    have h := leibnizDet_scaleMat_mul p c (TINT_DEF_00032_matId n)
    rwa [matMul_matId, leibnizDet_matId, mul_one] at h
  · intro p q c hpq
    refine ⟨leibnizDet_shearMat_mul hpq c A, ?_⟩
    have h := leibnizDet_shearMat_mul hpq c (TINT_DEF_00032_matId n)
    rwa [matMul_matId, leibnizDet_matId] at h

/-- `TINT-LEM-00009` (Parte 3, `choice-use: none`): Multiplicatividad `det(AB) = det(A) det(B)`,
traspuesta `det(Aᵀ) = det(A)`, caracterización `A ∈ GL_n(ℝ) ↔ det(A) ≠ 0`, `det(A⁻¹) = (det A)⁻¹`
y `|det Q| = 1` para `Q ∈ O(n)`. -/
theorem TINT_LEM_00009_det_mul_transpose_orth {n : ℕ} :
    (∀ A B : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul A B) =
        TINT_DEF_00032_leibnizDet A * TINT_DEF_00032_leibnizDet B) ∧
    (∀ A : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matTranspose A) =
        TINT_DEF_00032_leibnizDet A) ∧
    (∀ A : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_IsInvertibleMat A ↔ TINT_DEF_00032_leibnizDet A ≠ 0) ∧
    (∀ A B : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_matMul A B = TINT_DEF_00032_matId n →
        TINT_DEF_00032_leibnizDet B = (TINT_DEF_00032_leibnizDet A)⁻¹) ∧
    (∀ Q : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_IsOrthogonalMat Q → |TINT_DEF_00032_leibnizDet Q| = 1) := by
  have hmul : ∀ A B : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul A B) =
        TINT_DEF_00032_leibnizDet A * TINT_DEF_00032_leibnizDet B := by
    intro A B
    obtain ⟨L, _, hEqId, hNeId⟩ := TINT_LEM_00009_gauss_reduction A
    by_cases hR : TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A = TINT_DEF_00032_matId n
    · obtain ⟨hA_eq, _, _⟩ := hEqId hR
      rw [hA_eq]
      exact elemListProd_det_mul _ B
    · obtain ⟨hlast, _, hdetA0, _⟩ := hNeId hR
      have hdetE : TINT_DEF_00032_leibnizDet (TINT_LEM_00009_elemListProd L) ≠ 0 :=
        elemListProd_det_ne_zero L
      have hn : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hR (by ext i; exact Fin.elim0 i)
      have hRB_last : ∀ c : Fin n,
          TINT_DEF_00032_matMul (TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A) B
            ⟨n - 1, by omega⟩ c = 0 := fun c => by
        change ∑ k : Fin n,
          TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A ⟨n - 1, by omega⟩ k * B k c = 0
        exact Finset.sum_eq_zero fun k _ => by rw [hlast hn k, zero_mul]
      have hdetRB : TINT_DEF_00032_leibnizDet
          (TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) (TINT_DEF_00032_matMul A B)) = 0 := by
        rw [← matMul_assoc]
        exact leibnizDet_eq_zero_of_row_zero ⟨n - 1, by omega⟩ _ hRB_last
      rw [elemListProd_det_mul] at hdetRB
      have hdetAB : TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matMul A B) = 0 :=
        (mul_eq_zero.mp hdetRB).resolve_left hdetE
      rw [hdetAB, hdetA0, zero_mul]
  have htrans : ∀ A : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_leibnizDet (TINT_DEF_00032_matTranspose A) =
        TINT_DEF_00032_leibnizDet A := by
    intro A
    unfold TINT_DEF_00032_leibnizDet TINT_DEF_00032_matTranspose
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply]
    rw [permSign_inv]
    congr 1
    have hσinv : ∀ j, σ⁻¹ (σ j) = j := fun j => σ.symm_apply_apply j
    calc (∏ i : Fin n, A (σ⁻¹ i) i)
        = ∏ j : Fin n, A (σ⁻¹ (σ j)) (σ j) := (Equiv.prod_comp σ (fun i => A (σ⁻¹ i) i)).symm
      _ = ∏ j : Fin n, A j (σ j) :=
          Finset.prod_congr rfl fun j _ => by rw [hσinv j]
  have hinv_iff : ∀ A : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_IsInvertibleMat A ↔ TINT_DEF_00032_leibnizDet A ≠ 0 := by
    intro A
    obtain ⟨L, _, hEqId, hNeId⟩ := TINT_LEM_00009_gauss_reduction A
    by_cases hR : TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A = TINT_DEF_00032_matId n
    · obtain ⟨_, hinv, hdet⟩ := hEqId hR
      exact ⟨fun _ => hdet, fun _ => hinv⟩
    · obtain ⟨_, _, hdet0, hnotinv⟩ := hNeId hR
      exact ⟨fun h => False.elim (hnotinv h), fun h => False.elim (h hdet0)⟩
  have hdet_inv : ∀ A B : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_matMul A B = TINT_DEF_00032_matId n →
        TINT_DEF_00032_leibnizDet B = (TINT_DEF_00032_leibnizDet A)⁻¹ := by
    intro A B hAB
    have h1 := congrArg TINT_DEF_00032_leibnizDet hAB
    rw [hmul, leibnizDet_matId] at h1
    have hA0 : TINT_DEF_00032_leibnizDet A ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact eq_inv_of_mul_eq_one_right h1
  have horth : ∀ Q : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_IsOrthogonalMat Q → |TINT_DEF_00032_leibnizDet Q| = 1 := by
    intro Q hQ
    have h1 := congrArg TINT_DEF_00032_leibnizDet hQ
    rw [hmul, htrans, leibnizDet_matId] at h1
    have hsq : |TINT_DEF_00032_leibnizDet Q| ^ 2 = 1 ^ 2 := by
      rw [sq_abs, sq, h1]; ring
    nlinarith [abs_nonneg (TINT_DEF_00032_leibnizDet Q)]
  exact ⟨hmul, htrans, hinv_iff, hdet_inv, horth⟩

/-- `TINT-LEM-00009` (Parte 4, `choice-use: none`): Cotas de norma `‖Ax‖_∞ ≤ ‖A‖_∞ ‖x‖_∞`,
`‖AB‖_∞ ≤ ‖A‖_∞ ‖B‖_∞`, continuidad en `𝒯_n` y carácter de homeomorfismo para `A ∈ GL_n(ℝ)`. -/
theorem TINT_LEM_00009_norm_and_continuity {n : ℕ} :
    (∀ (A : TINT_DEF_00032_MatrixRn n) (x : Fin n → ℝ),
      TINT_DEF_00032_vecInfNorm (TINT_DEF_00032_matApply A x) ≤
        TINT_DEF_00032_matInfNorm A * TINT_DEF_00032_vecInfNorm x) ∧
    (∀ A B : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_matInfNorm (TINT_DEF_00032_matMul A B) ≤
        TINT_DEF_00032_matInfNorm A * TINT_DEF_00032_matInfNorm B) ∧
    (∀ (A : TINT_DEF_00032_MatrixRn n) (W : Set (Fin n → ℝ)),
      TINT_DEF_00018_IsOpenN W → TINT_DEF_00018_IsOpenN (TINT_DEF_00032_matApply A ⁻¹' W)) ∧
    (∀ (A : TINT_DEF_00032_MatrixRn n), TINT_DEF_00032_IsInvertibleMat A →
      Function.Bijective (TINT_DEF_00032_matApply A) ∧
      ∀ W : Set (Fin n → ℝ),
        TINT_DEF_00018_IsOpenN W ↔ TINT_DEF_00018_IsOpenN (TINT_DEF_00032_matApply A '' W)) := by
  have hAx : ∀ (A : TINT_DEF_00032_MatrixRn n) (x : Fin n → ℝ),
      TINT_DEF_00032_vecInfNorm (TINT_DEF_00032_matApply A x) ≤
        TINT_DEF_00032_matInfNorm A * TINT_DEF_00032_vecInfNorm x := by
    intro A x
    refine vecInfNorm_le _ (mul_nonneg (matInfNorm_nonneg A) (vecInfNorm_nonneg x)) fun i => ?_
    calc |TINT_DEF_00032_matApply A x i|
        = |∑ j : Fin n, A i j * x j| := rfl
      _ ≤ ∑ j : Fin n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |A i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |A i j| * TINT_DEF_00032_vecInfNorm x :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (abs_le_vecInfNorm x j) (abs_nonneg _)
      _ = (∑ j : Fin n, |A i j|) * TINT_DEF_00032_vecInfNorm x := (Finset.sum_mul _ _ _).symm
      _ ≤ TINT_DEF_00032_matInfNorm A * TINT_DEF_00032_vecInfNorm x :=
          mul_le_mul_of_nonneg_right (row_sum_abs_le_matInfNorm A i) (vecInfNorm_nonneg x)
  have hAB : ∀ A B : TINT_DEF_00032_MatrixRn n,
      TINT_DEF_00032_matInfNorm (TINT_DEF_00032_matMul A B) ≤
        TINT_DEF_00032_matInfNorm A * TINT_DEF_00032_matInfNorm B := by
    intro A B
    refine matInfNorm_le _ (mul_nonneg (matInfNorm_nonneg A) (matInfNorm_nonneg B)) fun i => ?_
    calc ∑ j : Fin n, |TINT_DEF_00032_matMul A B i j|
        = ∑ j : Fin n, |∑ k : Fin n, A i k * B k j| := rfl
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, |A i k * B k j| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, ∑ j : Fin n, |A i k| * |B k j| := by
          rw [Finset.sum_comm]; simp_rw [abs_mul]
      _ = ∑ k : Fin n, |A i k| * ∑ j : Fin n, |B k j| := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ∑ k : Fin n, |A i k| * TINT_DEF_00032_matInfNorm B :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (row_sum_abs_le_matInfNorm B k) (abs_nonneg _)
      _ = (∑ k : Fin n, |A i k|) * TINT_DEF_00032_matInfNorm B := (Finset.sum_mul _ _ _).symm
      _ ≤ TINT_DEF_00032_matInfNorm A * TINT_DEF_00032_matInfNorm B :=
          mul_le_mul_of_nonneg_right (row_sum_abs_le_matInfNorm A i) (matInfNorm_nonneg B)
  have hcont : ∀ (A : TINT_DEF_00032_MatrixRn n) (W : Set (Fin n → ℝ)),
      TINT_DEF_00018_IsOpenN W → TINT_DEF_00018_IsOpenN (TINT_DEF_00032_matApply A ⁻¹' W) := by
    intro A W hW x₀ hx₀
    obtain ⟨r, hr, hball⟩ := hW (TINT_DEF_00032_matApply A x₀) hx₀
    let δ := r / (TINT_DEF_00032_matInfNorm A + 1)
    have hden : 0 < TINT_DEF_00032_matInfNorm A + 1 := by linarith [matInfNorm_nonneg A]
    have hδ : 0 < δ := div_pos hr hden
    refine ⟨δ, hδ, fun y hy => hball fun i => ?_⟩
    have hdiff : TINT_DEF_00032_matApply A y i - TINT_DEF_00032_matApply A x₀ i =
        TINT_DEF_00032_matApply A (fun j => y j - x₀ j) i :=
      congrFun (matApply_sub A y x₀) i
    rw [hdiff]
    have h1 := abs_le_vecInfNorm (TINT_DEF_00032_matApply A (fun j => y j - x₀ j)) i
    have h2 := hAx A (fun j => y j - x₀ j)
    have h3 : TINT_DEF_00032_vecInfNorm (fun j => y j - x₀ j) ≤ δ :=
      vecInfNorm_le _ (le_of_lt hδ) fun j => le_of_lt (hy j)
    have h4 : TINT_DEF_00032_matInfNorm A * δ < r := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [matInfNorm_nonneg A]
    exact lt_of_le_of_lt (le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (matInfNorm_nonneg A)))) h4
  have hhomeo : ∀ (A : TINT_DEF_00032_MatrixRn n), TINT_DEF_00032_IsInvertibleMat A →
      Function.Bijective (TINT_DEF_00032_matApply A) ∧
      ∀ W : Set (Fin n → ℝ),
        TINT_DEF_00018_IsOpenN W ↔ TINT_DEF_00018_IsOpenN (TINT_DEF_00032_matApply A '' W) := by
    rintro A ⟨B, hAB, hBA⟩
    have hleft : Function.LeftInverse (TINT_DEF_00032_matApply B) (TINT_DEF_00032_matApply A) :=
      fun x => by rw [← matApply_matMul, hBA, matApply_matId]
    have hright : Function.RightInverse (TINT_DEF_00032_matApply B) (TINT_DEF_00032_matApply A) :=
      fun y => by rw [← matApply_matMul, hAB, matApply_matId]
    have hbij : Function.Bijective (TINT_DEF_00032_matApply A) :=
      ⟨hleft.injective, hright.surjective⟩
    refine ⟨hbij, fun W => ⟨fun hW => ?_, fun hAW => ?_⟩⟩
    · have himg : TINT_DEF_00032_matApply A '' W = TINT_DEF_00032_matApply B ⁻¹' W := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; rwa [hleft x]
        · intro hy; exact ⟨TINT_DEF_00032_matApply B y, hy, hright y⟩
      rw [himg]; exact hcont B W hW
    · have hpre : W = TINT_DEF_00032_matApply A ⁻¹' (TINT_DEF_00032_matApply A '' W) :=
        (Set.preimage_image_eq W hbij.1).symm
      rw [hpre]; exact hcont A _ hAW
  exact ⟨hAx, hAB, hcont, hhomeo⟩

/-! ### `TINT-THM-00039` (§7.5.3, `choice-use: AC_omega`): Transformación lineal de la medida y la integral de Lebesgue -/

/-- Una matriz invertible preserva `ℬ(ℝⁿ)` en ambos sentidos. -/
private lemma invertible_preserves_borel {n : ℕ} {A : TINT_DEF_00032_MatrixRn n}
    (hA : TINT_DEF_00032_IsInvertibleMat A) (B : Set (Fin n → ℝ)) :
    B ∈ (TINT_DEF_00019_borelSigma n).sets ↔
      TINT_DEF_00032_matApply A '' B ∈ (TINT_DEF_00019_borelSigma n).sets := by
  have hhomeo := TINT_LEM_00009_norm_and_continuity.2.2.2 A hA
  have hbij := hhomeo.1
  have himg_imp : ∀ {S : TINT_DEF_00032_MatrixRn n}, TINT_DEF_00032_IsInvertibleMat S →
      ∀ E ∈ (TINT_DEF_00019_borelSigma n).sets,
        TINT_DEF_00032_matApply S '' E ∈ (TINT_DEF_00019_borelSigma n).sets := by
    intro S hS E hE
    have hS_homeo := TINT_LEM_00009_norm_and_continuity.2.2.2 S hS
    let M : TINT_DEF_00017_SigmaAlgebra (Fin n → ℝ) := {
      sets := { X | TINT_DEF_00032_matApply S '' X ∈ (TINT_DEF_00019_borelSigma n).sets }
      univ_mem := by
        show TINT_DEF_00032_matApply S '' Set.univ ∈ (TINT_DEF_00019_borelSigma n).sets
        rw [Set.image_univ_of_surjective hS_homeo.1.2]
        exact (TINT_DEF_00019_borelSigma n).univ_mem
      compl_mem := fun {X} hX => by
        show TINT_DEF_00032_matApply S '' Xᶜ ∈ (TINT_DEF_00019_borelSigma n).sets
        rw [Set.image_compl_eq hS_homeo.1]
        exact (TINT_DEF_00019_borelSigma n).compl_mem hX
      iUnion_mem := fun f hf => by
        show TINT_DEF_00032_matApply S '' (⋃ k, f k) ∈ (TINT_DEF_00019_borelSigma n).sets
        rw [Set.image_iUnion]
        exact (TINT_DEF_00019_borelSigma n).iUnion_mem _ hf
    }
    have hsub : { U : Set (Fin n → ℝ) | TINT_DEF_00018_IsOpenN U } ⊆ M.sets := by
      intro U hU
      show TINT_DEF_00032_matApply S '' U ∈ (TINT_DEF_00019_borelSigma n).sets
      exact TINT_DEF_00019_open_mem_borel ((hS_homeo.2 U).mp hU)
    exact hE M hsub
  constructor
  · exact himg_imp hA B
  · intro hAB
    obtain ⟨Bmat, hABmat, hBAmat⟩ := hA
    have hBinv : TINT_DEF_00032_IsInvertibleMat Bmat := ⟨A, hBAmat, hABmat⟩
    have hback := himg_imp hBinv _ hAB
    have heq : TINT_DEF_00032_matApply Bmat '' (TINT_DEF_00032_matApply A '' B) = B := by
      rw [← Set.image_comp]
      have hcomp : TINT_DEF_00032_matApply Bmat ∘ TINT_DEF_00032_matApply A = id := by
        funext x; simp [← matApply_matMul, hBAmat, matApply_matId]
      rw [hcomp, Set.image_id]
    rwa [heq] at hback

/-- Si una matriz invertible `S` satisface `λ_n(S(B)) = |det S| λ_n(B)` sobre `ℬ(ℝⁿ)`,
entonces preserva `ℒ(ℝⁿ)` y cumple la fórmula sobre todo `E ∈ ℒ(ℝⁿ)`. -/
private lemma lift_borel_to_lebesgue {n : ℕ} {S : TINT_DEF_00032_MatrixRn n}
    (hS : TINT_DEF_00032_IsInvertibleMat S)
    (hborel : ∀ B ∈ (TINT_DEF_00019_borelSigma n).sets,
      TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' B) =
        ofReal |TINT_DEF_00032_leibnizDet S| * TINT_DEF_00022_lebesgueMeasure n B)
    (E : Set (Fin n → ℝ)) (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00032_matApply S '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' E) =
      ofReal |TINT_DEF_00032_leibnizDet S| * TINT_DEF_00022_lebesgueMeasure n E := by
  have hbij := (TINT_LEM_00009_norm_and_continuity.2.2.2 S hS).1
  obtain ⟨F, hF_fsig, hFE, hEF0⟩ := (TINT_THM_00026_regularity_characterization E).2.2.2.mp hE
  obtain ⟨G, hG_gdel, hEG, hGE0⟩ := (TINT_THM_00026_regularity_characterization E).2.1.mp hE
  have hF_bor : F ∈ (TINT_DEF_00019_borelSigma n).sets := TINT_DEF_00019_fSigma_mem_borel hF_fsig
  have hG_bor : G ∈ (TINT_DEF_00019_borelSigma n).sets := TINT_DEF_00019_gDelta_mem_borel hG_gdel
  have hGF_bor : G \ F ∈ (TINT_DEF_00019_borelSigma n).sets :=
    (TINT_DEF_00019_borelSigma n).sdiff_mem hG_bor hF_bor
  have hGF0 : TINT_DEF_00022_lebesgueMeasure n (G \ F) = 0 := by
    have hsub : G \ F ⊆ (G \ E) ∪ (E \ F) := by
      rintro x ⟨hxG, hxF⟩
      by_cases hxE : x ∈ E
      · exact Or.inr ⟨hxE, hxF⟩
      · exact Or.inl ⟨hxG, hxE⟩
    have hle : TINT_PRO_00027_lebesgueOuter n (G \ F) ≤
        TINT_PRO_00027_lebesgueOuter n (G \ E) + TINT_PRO_00027_lebesgueOuter n (E \ F) := by
      let seq : ℕ → Set (Fin n → ℝ) := fun k => match k with | 0 => G \ E | 1 => E \ F | _ => ∅
      have hcov : G \ F ⊆ ⋃ k, seq k := by
        intro x hx
        rcases hsub hx with h1 | h2
        · exact Set.mem_iUnion.mpr ⟨0, h1⟩
        · exact Set.mem_iUnion.mpr ⟨1, h2⟩
      have hser : TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n (seq k)) =
          TINT_PRO_00027_lebesgueOuter n (G \ E) + TINT_PRO_00027_lebesgueOuter n (E \ F) := by
        rw [TINT_THM_00022_extSeries_eq_sSup_finset]
        refine le_antisymm (nnSup_le ?_) ?_
        · rintro _ ⟨S, rfl⟩
          have hsub01 : S.filter (fun k => k < 2) ⊆ {0, 1} := fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have hsum_eq : ∑ k ∈ S, TINT_PRO_00027_lebesgueOuter n (seq k) =
              ∑ k ∈ S.filter (fun k => k < 2), TINT_PRO_00027_lebesgueOuter n (seq k) := by
            rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k < 2)]
            have hz : ∑ k ∈ S.filter (fun k => ¬ k < 2), TINT_PRO_00027_lebesgueOuter n (seq k) = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hge : ¬ k < 2 := (Finset.mem_filter.mp hk).2
                match k with
                | 0 | 1 => omega
                | m + 2 => exact (TINT_PRO_00027_lebesgueOuter n).empty
            rw [hz, add_zero]
          rw [hsum_eq]
          have hmono_sum : ∀ (A B : Finset ℕ), A ⊆ B →
              (∑ k ∈ A, TINT_PRO_00027_lebesgueOuter n (seq k)) ≤
                ∑ k ∈ B, TINT_PRO_00027_lebesgueOuter n (seq k) := by
            intro A B hAB
            rw [← Finset.sum_sdiff hAB, add_comm]
            exact le_add_right _ _
          refine le_trans (hmono_sum _ _ hsub01) ?_
          simp [seq]
        · exact le_nnSup ⟨{0, 1}, by simp [seq]⟩
      exact le_trans ((TINT_PRO_00027_lebesgueOuter n).mono hcov)
        (hser ▸ (TINT_PRO_00027_lebesgueOuter n).iUnion_le seq)
    rw [hGE0, hEF0, add_zero] at hle
    exact le_antisymm hle (zero_le _)
  have hSGF0 : TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' (G \ F)) = 0 := by
    rw [hborel (G \ F) hGF_bor, hGF0, mul_zero]
  have hSE_sdiff_sub : TINT_DEF_00032_matApply S '' E \ TINT_DEF_00032_matApply S '' F ⊆
      TINT_DEF_00032_matApply S '' (G \ F) := by
    rw [Set.image_sdiff hbij.1]
    exact Set.sdiff_subset_sdiff_left (Set.image_mono hEG)
  have hnull : TINT_PRO_00027_lebesgueOuter n
      (TINT_DEF_00032_matApply S '' E \ TINT_DEF_00032_matApply S '' F) = 0 :=
    le_antisymm (hSGF0 ▸ (TINT_PRO_00027_lebesgueOuter n).mono hSE_sdiff_sub) (zero_le _)
  have hdiff_meas : TINT_DEF_00032_matApply S '' E \ TINT_DEF_00032_matApply S '' F ∈
      (TINT_DEF_00022_lebesgueSigma n).sets :=
    (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 _ hnull
  have hSF_meas : TINT_DEF_00032_matApply S '' F ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    TINT_THM_00025_borel_subset_lebesgue n ((invertible_preserves_borel hS F).mp hF_bor)
  have hSE_eq : TINT_DEF_00032_matApply S '' E =
      TINT_DEF_00032_matApply S '' F ∪
        (TINT_DEF_00032_matApply S '' E \ TINT_DEF_00032_matApply S '' F) :=
    (Set.union_sdiff_cancel (Set.image_mono hFE)).symm
  have hSE_meas : TINT_DEF_00032_matApply S '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := by
    rw [hSE_eq]; exact (TINT_DEF_00022_lebesgueSigma n).union_mem hSF_meas hdiff_meas
  have hSE_val : TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' E) =
      TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' F) := by
    rw [hSE_eq, TINT_PRO_00026_union_disjoint (TINT_DEF_00022_lebesgueMeasure n) hSF_meas hdiff_meas
      (Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1)]
    change TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' F) +
        TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00032_matApply S '' E \ TINT_DEF_00032_matApply S '' F) = _
    rw [hnull, add_zero]
  have hE_val : TINT_DEF_00022_lebesgueMeasure n E = TINT_DEF_00022_lebesgueMeasure n F := by
    have hE_eq : E = F ∪ (E \ F) := (Set.union_sdiff_cancel hFE).symm
    have hF_meas := TINT_THM_00025_borel_subset_lebesgue n hF_bor
    have hEF_meas := (TINT_DEF_00022_lebesgueSigma n).sdiff_mem hE hF_meas
    conv_lhs => rw [hE_eq]
    rw [TINT_PRO_00026_union_disjoint (TINT_DEF_00022_lebesgueMeasure n) hF_meas hEF_meas
      (Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1)]
    change TINT_DEF_00022_lebesgueMeasure n F + TINT_PRO_00027_lebesgueOuter n (E \ F) = _
    rw [hEF0, add_zero]
  exact ⟨hSE_meas, by rw [hSE_val, hborel F hF_bor, ← hE_val]⟩

/-- Esquema común de unicidad `π`-`λ` sobre `ℬ(ℝⁿ)` usando las cajas abiertas como sistema `π`. -/
private lemma borel_measure_eq_of_openBox {n : ℕ}
    (μ₁ μ₂ : TINT_DEF_00020_Measure (TINT_DEF_00019_borelSigma n))
    (hagree : ∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      μ₁ (TINT_DEF_00018_openBox a b) = μ₂ (TINT_DEF_00018_openBox a b))
    (hfin : ∀ k : ℕ,
      μ₁ (TINT_DEF_00018_openBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1)) < posInf)
    (B : Set (Fin n → ℝ)) (hB : B ∈ (TINT_DEF_00019_borelSigma n).sets) :
    μ₁ B = μ₂ B := by
  let P : Set (Set (Fin n → ℝ)) := { R | R = ∅ ∨ R ∈ TINT_DEF_00018_openBoxes n }
  have hP_pi : TINT_DEF_00029_IsPiSystem P := by
    rintro R₁ R₂ (rfl | ⟨a₁, b₁, h₁, rfl⟩) (rfl | ⟨a₂, b₂, h₂, rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · by_cases hlt : ∀ i, max (a₁ i) (a₂ i) < min (b₁ i) (b₂ i)
      · right
        refine ⟨fun i => max (a₁ i) (a₂ i), fun i => min (b₁ i) (b₂ i), hlt, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, TINT_DEF_00018_openBox, Set.mem_setOf_eq, max_lt_iff, lt_min_iff]
        constructor
        · intro ⟨hx1, hx2⟩ i; exact ⟨⟨(hx1 i).1, (hx2 i).1⟩, ⟨(hx1 i).2, (hx2 i).2⟩⟩
        · intro hx; exact ⟨fun i => ⟨(hx i).1.1, (hx i).2.1⟩, fun i => ⟨(hx i).1.2, (hx i).2.2⟩⟩
      · left
        ext x
        simp only [Set.mem_inter_iff, TINT_DEF_00018_openBox, Set.mem_setOf_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx1 hx2
        apply hlt; intro i
        exact lt_min (lt_trans (max_lt (hx1 i).1 (hx2 i).1) (hx1 i).2)
          (lt_trans (max_lt (hx1 i).1 (hx2 i).1) (hx2 i).2)
  have hP_gen : TINT_DEF_00017_generateSigmaAlgebra P = TINT_DEF_00019_borelSigma n := by
    rw [← (TINT_PRO_00025_borel_generators_Rn n).2.1]
    exact (TINT_PRO_00024_generate_minimal P P (TINT_DEF_00018_openBoxes n)
      (TINT_DEF_00019_borelSigma n)).2.2.2.2
      (by
        rintro R (rfl | hR)
        · exact (TINT_DEF_00017_generateSigmaAlgebra (TINT_DEF_00018_openBoxes n)).empty_mem
        · exact fun _ hM => hM hR)
      (fun R hR _ hM => hM (Or.inr hR))
  let Q : ℕ → Set (Fin n → ℝ) :=
    fun k => TINT_DEF_00018_openBox (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1)
  have hQ_P : ∀ k, Q k ∈ P := fun k => Or.inr ⟨_, _, fun _ => by linarith, rfl⟩
  have hQ_mono : Monotone Q := monotone_nat_of_le_succ fun k x hx i => by
    have h := hx i; push_cast; constructor <;> linarith
  have hQ_cov : (⋃ k, Q k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, TINT_DEF_00018_openBox, Set.mem_setOf_eq]
    by_cases hn : n = 0
    · subst hn; exact ⟨0, fun i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let M := Finset.univ.sup' hne (fun i : Fin n => |x i|)
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨k, fun i => ?_⟩
      have hi : |x i| ≤ M := Finset.le_sup' (fun j : Fin n => |x j|) (Finset.mem_univ i)
      exact abs_lt.mp (by linarith)
  have hP_agree : ∀ R ∈ P, μ₁ R = μ₂ R := by
    rintro R (rfl | ⟨a, b, hab, rfl⟩)
    · rw [μ₁.empty, μ₂.empty]
    · exact hagree a b hab
  have hB' : B ∈ (TINT_DEF_00017_generateSigmaAlgebra P).sets := by rwa [hP_gen]
  let μ₁' : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P) := {
    toFun := μ₁.toFun
    empty := μ₁.empty
    iUnion_disjoint := fun f hf hdisj =>
      μ₁.iUnion_disjoint f (fun k => by rw [← hP_gen]; exact hf k) hdisj
  }
  let μ₂' : TINT_DEF_00020_Measure (TINT_DEF_00017_generateSigmaAlgebra P) := {
    toFun := μ₂.toFun
    empty := μ₂.empty
    iUnion_disjoint := fun f hf hdisj =>
      μ₂.iUnion_disjoint f (fun k => by rw [← hP_gen]; exact hf k) hdisj
  }
  exact TINT_COR_00010_uniqueness_pi_system hP_pi μ₁' μ₂' hP_agree Q hQ_P hQ_mono hQ_cov hfin B hB'

/-- Medida empujada `B ↦ λ_n(S(B))` sobre `ℬ(ℝⁿ)` para una matriz invertible `S`. -/
private noncomputable def pushBorelMeasure {n : ℕ} {S : TINT_DEF_00032_MatrixRn n}
    (hS : TINT_DEF_00032_IsInvertibleMat S) :
    TINT_DEF_00020_Measure (TINT_DEF_00019_borelSigma n) where
  toFun B := TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply S '' B)
  empty := by simp [(TINT_DEF_00022_lebesgueMeasure n).empty]
  iUnion_disjoint f hf hdisj := by
    have hbij := (TINT_LEM_00009_norm_and_continuity.2.2.2 S hS).1
    rw [Set.image_iUnion]
    exact (TINT_DEF_00022_lebesgueMeasure n).iUnion_disjoint
      (fun k => TINT_DEF_00032_matApply S '' f k)
      (fun k => TINT_THM_00025_borel_subset_lebesgue n ((invertible_preserves_borel hS (f k)).mp (hf k)))
      (fun {i j} hij => Set.disjoint_image_of_injective hbij.1 (hdisj hij))

/-- Medida reescalada `B ↦ c · λ_n(B)` sobre `ℬ(ℝⁿ)` (`c ≥ 0`). -/
private noncomputable def scaleBorelMeasure (n : ℕ) (c : ℝ) :
    TINT_DEF_00020_Measure (TINT_DEF_00019_borelSigma n) where
  toFun B := ofReal c * TINT_DEF_00022_lebesgueMeasure n B
  empty := by rw [(TINT_DEF_00022_lebesgueMeasure n).empty, mul_zero]
  iUnion_disjoint f hf hdisj := by
    rw [(TINT_DEF_00022_lebesgueMeasure n).iUnion_disjoint f
      (fun k => TINT_THM_00025_borel_subset_lebesgue n (hf k)) hdisj]
    exact (TINT_THM_00022_mul_const (ofReal c) _).symm

/-- Caso elemental 1: permutación `P_{pq}` sobre `ℬ(ℝⁿ)`. -/
private lemma permMat_borel_measure {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (B : Set (Fin n → ℝ)) (hB : B ∈ (TINT_DEF_00019_borelSigma n).sets) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat p q) '' B) =
      ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat p q)| *
        TINT_DEF_00022_lebesgueMeasure n B := by
  have hinv : TINT_DEF_00032_IsInvertibleMat (TINT_DEF_00032_permMat p q) :=
    ⟨TINT_DEF_00032_permMat p q, permMat_self_mul p q, permMat_self_mul p q⟩
  have hdet : |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat p q)| = 1 := by
    rw [(TINT_LEM_00009_row_and_elem_ops (TINT_DEF_00032_matId n)).2.2.1 hpq |>.2]
    norm_num
  have hbox_img : ∀ (a b : Fin n → ℝ),
      TINT_DEF_00032_matApply (TINT_DEF_00032_permMat p q) '' TINT_DEF_00018_openBox a b =
        TINT_DEF_00018_openBox (fun i => a (Equiv.swap p q i)) (fun i => b (Equiv.swap p q i)) := by
    intro a b
    ext y
    simp only [Set.mem_image, TINT_DEF_00018_openBox, Set.mem_setOf_eq, permMat_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact hx (Equiv.swap p q i)
    · intro hy
      refine ⟨fun i => y (Equiv.swap p q i), fun i => ?_, funext fun i => by simp⟩
      simpa using hy (Equiv.swap p q i)
  have hvol : ∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      TINT_DEF_00022_lebesgueMeasure n
          (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat p q) '' TINT_DEF_00018_openBox a b) =
        ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat p q)| *
          TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_openBox a b) := by
    intro a b hab
    rw [hbox_img, hdet]
    change TINT_PRO_00027_lebesgueOuter n _ = ofReal 1 * TINT_PRO_00027_lebesgueOuter n _
    rw [TINT_THM_00025_box_vol.2.1 _ _ (fun i => hab (Equiv.swap p q i)),
      TINT_THM_00025_box_vol.2.1 _ _ hab, ofReal_of_nonneg zero_le_one,
      show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul]
    congr 1
    exact Equiv.prod_comp (Equiv.swap p q) (fun i => b i - a i)
  refine borel_measure_eq_of_openBox (pushBorelMeasure hinv)
    (scaleBorelMeasure n |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat p q)|)
    hvol (fun k => ?_) B hB
  change TINT_DEF_00022_lebesgueMeasure n _ < posInf
  rw [hbox_img]
  change TINT_PRO_00027_lebesgueOuter n _ < posInf
  rw [TINT_THM_00025_box_vol.2.1 _ _ (fun _ => by linarith)]
  exact finite_lt_posInf _ _

/-- Caso elemental 2: escalado coordenado `D_p(c)` (`c ≠ 0`) sobre `ℬ(ℝⁿ)`. -/
private lemma scaleMat_borel_measure {n : ℕ} (p : Fin n) {c : ℝ} (hc : c ≠ 0)
    (B : Set (Fin n → ℝ)) (hB : B ∈ (TINT_DEF_00019_borelSigma n).sets) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply (TINT_DEF_00032_scaleMat p c) '' B) =
      ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_scaleMat p c)| *
        TINT_DEF_00022_lebesgueMeasure n B := by
  have hinv : TINT_DEF_00032_IsInvertibleMat (TINT_DEF_00032_scaleMat p c) := by
    refine ⟨TINT_DEF_00032_scaleMat p c⁻¹, scaleMat_inv_mul p hc, ?_⟩
    have h := scaleMat_inv_mul p (inv_ne_zero hc)
    rwa [inv_inv] at h
  have hdet : TINT_DEF_00032_leibnizDet (TINT_DEF_00032_scaleMat p c) = c :=
    ((TINT_LEM_00009_row_and_elem_ops (TINT_DEF_00032_matId n)).2.2.2.1 p c).2
  let a' : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ := fun a b i =>
    if i = p then (if 0 < c then c * a p else c * b p) else a i
  let b' : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ := fun a b i =>
    if i = p then (if 0 < c then c * b p else c * a p) else b i
  have hlt' : ∀ (a b : Fin n → ℝ), (∀ i, a i < b i) → ∀ i, a' a b i < b' a b i := by
    intro a b hab i
    dsimp only [a', b']
    split_ifs with hip hpos
    · exact mul_lt_mul_of_pos_left (hab p) hpos
    · exact mul_lt_mul_of_neg_left (hab p) (lt_of_le_of_ne (le_of_not_gt hpos) hc)
    · exact hab i
  have hbox_img : ∀ (a b : Fin n → ℝ),
      TINT_DEF_00032_matApply (TINT_DEF_00032_scaleMat p c) '' TINT_DEF_00018_openBox a b =
        TINT_DEF_00018_openBox (a' a b) (b' a b) := by
    intro a b
    ext y
    simp only [Set.mem_image, TINT_DEF_00018_openBox, Set.mem_setOf_eq, scaleMat_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      dsimp only [a', b']
      by_cases hip : i = p
      · subst hip
        simp only [ite_true]
        split_ifs with hpos
        · exact ⟨mul_lt_mul_of_pos_left (hx i).1 hpos, mul_lt_mul_of_pos_left (hx i).2 hpos⟩
        · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
          exact ⟨mul_lt_mul_of_neg_left (hx i).2 hneg, mul_lt_mul_of_neg_left (hx i).1 hneg⟩
      · simp only [if_neg hip, one_mul]; exact hx i
    · intro hy
      refine ⟨fun i => if i = p then c⁻¹ * y i else y i, fun i => ?_, funext fun i => ?_⟩
      · have hyi := hy i
        dsimp only [a', b'] at hyi
        by_cases hip : i = p
        · subst hip
          simp only [ite_true] at hyi ⊢
          split_ifs at hyi with hpos
          · have hinvp : 0 < c⁻¹ := inv_pos.mpr hpos
            have h1 := mul_lt_mul_of_pos_left hyi.1 hinvp
            have h2 := mul_lt_mul_of_pos_left hyi.2 hinvp
            rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h1 h2
            exact ⟨h1, h2⟩
          · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
            have hinvn : c⁻¹ < 0 := inv_lt_zero.mpr hneg
            have h1 := mul_lt_mul_of_neg_left hyi.1 hinvn
            have h2 := mul_lt_mul_of_neg_left hyi.2 hinvn
            rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h1 h2
            exact ⟨h2, h1⟩
        · simp only [if_neg hip] at hyi ⊢; exact hyi
      · by_cases hip : i = p
        · subst hip; simp [mul_inv_cancel_left₀ hc]
        · simp [hip]
  have hvol : ∀ (a b : Fin n → ℝ), (∀ i, a i < b i) →
      TINT_DEF_00022_lebesgueMeasure n
          (TINT_DEF_00032_matApply (TINT_DEF_00032_scaleMat p c) '' TINT_DEF_00018_openBox a b) =
        ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_scaleMat p c)| *
          TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_openBox a b) := by
    intro a b hab
    rw [hbox_img, hdet]
    change TINT_PRO_00027_lebesgueOuter n _ = ofReal |c| * TINT_PRO_00027_lebesgueOuter n _
    rw [TINT_THM_00025_box_vol.2.1 _ _ (hlt' a b hab),
      TINT_THM_00025_box_vol.2.1 _ _ hab]
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, (b i - a i) :=
      Finset.prod_nonneg fun i _ => le_of_lt (sub_pos.mpr (hab i))
    have hprod_eq : (∏ i : Fin n, (b' a b i - a' a b i)) =
        |c| * ∏ i : Fin n, (b i - a i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), ← mul_assoc]
      congr 1
      · dsimp only [a', b']
        simp only [ite_true]
        split_ifs with hpos
        · rw [abs_of_pos hpos]; ring
        · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hc)]; ring
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hip : i ≠ p := Finset.ne_of_mem_erase hi
        simp [a', b', hip]
    rw [hprod_eq, ofReal_of_nonneg (mul_nonneg (abs_nonneg c) hprod_nonneg),
      ofReal_of_nonneg (abs_nonneg c), ofReal_of_nonneg hprod_nonneg, finite_mul_finite]
  refine borel_measure_eq_of_openBox (pushBorelMeasure hinv)
    (scaleBorelMeasure n |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_scaleMat p c)|)
    hvol (fun k => ?_) B hB
  change TINT_DEF_00022_lebesgueMeasure n _ < posInf
  rw [hbox_img]
  change TINT_PRO_00027_lebesgueOuter n _ < posInf
  rw [TINT_THM_00025_box_vol.2.1 (a' (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1))
    (b' (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1))
    (hlt' (fun _ => -((k : ℝ) + 1)) (fun _ => (k : ℝ) + 1) (fun _ => by linarith))]
  exact finite_lt_posInf _ _

/-- Caso elemental 3a: cizalla canónica `E_{0, 1}(c)` en dimensión `1 + (m + 1)` vía Tonelli e
invariancia unidimensional por traslaciones (`TINT-PRO-00028`). -/
private lemma shear01_borel_measure {m : ℕ} (c : ℝ)
    (B : Set (Fin (1 + (m + 1)) → ℝ)) (hB : B ∈ (TINT_DEF_00019_borelSigma (1 + (m + 1))).sets) :
    let i0 : Fin (1 + (m + 1)) := ⟨0, by omega⟩
    let i1 : Fin (1 + (m + 1)) := ⟨1, by omega⟩
    TINT_DEF_00022_lebesgueMeasure (1 + (m + 1))
        (TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat i0 i1 c) '' B) =
      TINT_DEF_00022_lebesgueMeasure (1 + (m + 1)) B := by
  intro i0 i1
  let e := TINT_PRO_00036_prodEquiv 1 (m + 1)
  let S := TINT_DEF_00032_shearMat i0 i1 c
  have hS_inv : TINT_DEF_00032_IsInvertibleMat S := by
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    refine ⟨TINT_DEF_00032_shearMat i0 i1 (-c), shearMat_inv_mul hne c, ?_⟩
    have h := shearMat_inv_mul hne (-c)
    rwa [neg_neg] at h
  let E : Set ((Fin 1 → ℝ) × (Fin (m + 1) → ℝ)) := e ⁻¹' B
  let E' : Set ((Fin 1 → ℝ) × (Fin (m + 1) → ℝ)) := e ⁻¹' (TINT_DEF_00032_matApply S '' B)
  have hE_img : e '' E = B := Set.image_preimage_eq B e.surjective
  have hE'_img : e '' E' = TINT_DEF_00032_matApply S '' B := Set.image_preimage_eq _ e.surjective
  have hE_bor : E ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma 1)
      (TINT_DEF_00019_borelSigma (m + 1))).sets :=
    (TINT_PRO_00036_borel_product 1 (m + 1) E).mpr (by rwa [hE_img])
  have hE'_bor : E' ∈ (TINT_DEF_00031_productSigma (TINT_DEF_00019_borelSigma 1)
      (TINT_DEF_00019_borelSigma (m + 1))).sets :=
    (TINT_PRO_00036_borel_product 1 (m + 1) E').mpr
      (by rw [hE'_img]; exact (invertible_preserves_borel hS_inv B).mp hB)
  have hprodE := TINT_PRO_00036_borel_product_measure 1 (m + 1) E hE_bor
  have hprodE' := TINT_PRO_00036_borel_product_measure 1 (m + 1) E' hE'_bor
  rw [hE_img] at hprodE
  rw [hE'_img] at hprodE'
  rw [← hprodE', ← hprodE]
  have hspecE := (TINT_THM_00036_productMeasure_spec
    (TINT_PRO_00036_borelLebesgueMeasure 1) (TINT_PRO_00036_borelLebesgueMeasure (m + 1))
    (borelLebesgueMeasure_isSigmaFinite 1) (borelLebesgueMeasure_isSigmaFinite (m + 1))).1 E hE_bor
  have hspecE' := (TINT_THM_00036_productMeasure_spec
    (TINT_PRO_00036_borelLebesgueMeasure 1) (TINT_PRO_00036_borelLebesgueMeasure (m + 1))
    (borelLebesgueMeasure_isSigmaFinite 1) (borelLebesgueMeasure_isSigmaFinite (m + 1))).1 E' hE'_bor
  rw [hspecE', hspecE]
  have hsec_eq : ∀ y : Fin (m + 1) → ℝ,
      TINT_DEF_00031_sectionY E' y =
        TINT_PRO_00028_translateSet (TINT_DEF_00031_sectionY E y) (fun _ => c * y ⟨0, by omega⟩) := by
    intro y
    ext x
    simp only [TINT_DEF_00031_sectionY, E', E, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image,
      TINT_PRO_00028_translateSet]
    constructor
    · rintro ⟨z, hzB, hzEq⟩
      let x₀ : Fin 1 → ℝ := fun _ => z i0
      have hez : e (x₀, y) = z := by
        ext k
        dsimp only [e, TINT_PRO_00036_prodEquiv, Equiv.coe_fn_mk, x₀]
        by_cases hk : k.val < 1
        · rw [dif_pos hk]
          congr 1; exact Fin.ext (by dsimp [i0]; omega)
        · rw [dif_neg hk]
          have hzk := congrFun hzEq k
          rw [shearMat_apply] at hzk
          dsimp only at hzk
          have hki0 : k ≠ i0 := fun h => hk (by simp [i0, h])
          rw [if_neg hki0, add_zero] at hzk
          have hek : e (x, y) k = y ⟨k.val - 1, by omega⟩ := by
            dsimp only [e, TINT_PRO_00036_prodEquiv, Equiv.coe_fn_mk]
            rw [dif_neg hk]
          exact hek.symm.trans hzk.symm
      refine ⟨x₀, by rwa [hez], funext fun t => ?_⟩
      have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst ht0
      have hz0 := congrFun hzEq i0
      rw [shearMat_apply] at hz0
      dsimp only at hz0
      rw [if_pos rfl] at hz0
      have he0 : e (x, y) i0 = x ⟨0, by omega⟩ := by
        dsimp [e, TINT_PRO_00036_prodEquiv, i0]
      have hz1 : z i1 = y ⟨0, by omega⟩ := by
        have h := congrFun hez i1
        dsimp only [e, TINT_PRO_00036_prodEquiv, Equiv.coe_fn_mk, i1] at h
        simpa using h.symm
      rw [he0, hz1] at hz0
      exact hz0
    · rintro ⟨x₀, hx₀, rfl⟩
      refine ⟨e (x₀, y), hx₀, ?_⟩
      ext k
      rw [shearMat_apply]
      dsimp only [e, TINT_PRO_00036_prodEquiv, Equiv.coe_fn_mk]
      by_cases hk : k.val < 1
      · have hki0 : k = i0 := Fin.ext (by dsimp [i0]; omega)
        subst hki0
        simp [i0, i1]
      · have hki0 : k ≠ i0 := fun h => hk (by simp [i0, h])
        simp [hk, hki0]
  congr 1
  funext y
  rw [hsec_eq y]
  exact (TINT_PRO_00028_translation_invariance _ _).2.2

/-- Caso elemental 3b: cizalla arbitraria `E_{pq}(c)` (`p ≠ q`) por conjugación con permutaciones. -/
private lemma shearMat_lebesgue_measure {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c : ℝ)
    (E : Set (Fin n → ℝ)) (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat p q c) '' E ∈
      (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n
        (TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat p q c) '' E) =
      ofReal |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_shearMat p q c)| *
        TINT_DEF_00022_lebesgueMeasure n E := by
  have hn2 : 2 ≤ n := by
    by_contra h
    have hlt : n < 2 := Nat.lt_of_not_le h
    exact hpq (Fin.ext (by omega))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 1 + (m + 1) := ⟨n - 2, by omega⟩
  have hdet1 : |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_shearMat p q c)| = 1 := by
    rw [((TINT_LEM_00009_row_and_elem_ops (TINT_DEF_00032_matId _)).2.2.2.2 c hpq).2]
    norm_num
  have hS_inv : TINT_DEF_00032_IsInvertibleMat (TINT_DEF_00032_shearMat p q c) := by
    refine ⟨TINT_DEF_00032_shearMat p q (-c), shearMat_inv_mul hpq c, ?_⟩
    have h := shearMat_inv_mul hpq (-c)
    rwa [neg_neg] at h
  -- Conjugación explícita `E_{pq}(c) = P_π E_{01}(c) P_π⁻¹` mediante a lo sumo 2 transposiciones
  let i0 : Fin (1 + (m + 1)) := ⟨0, by omega⟩
  let i1 : Fin (1 + (m + 1)) := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin (1 + (m + 1))) := Equiv.swap i0 p
  let q' : Fin (1 + (m + 1)) := τ₁ q
  let τ₂ : Equiv.Perm (Fin (1 + (m + 1))) := Equiv.swap i1 q'
  have hq'0 : q' ≠ i0 := by
    intro h
    have : τ₁ q = τ₁ p := h.trans (Equiv.swap_apply_right i0 p).symm
    exact hpq (τ₁.injective this).symm
  have hP1_leb : ∀ F ∈ (TINT_DEF_00022_lebesgueSigma (1 + (m + 1))).sets,
      TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i0 p) '' F ∈
        (TINT_DEF_00022_lebesgueSigma (1 + (m + 1))).sets ∧
      TINT_DEF_00022_lebesgueMeasure (1 + (m + 1))
          (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i0 p) '' F) =
        TINT_DEF_00022_lebesgueMeasure (1 + (m + 1)) F := by
    intro F hF
    by_cases h0p : i0 = p
    · subst h0p
      have hId : TINT_DEF_00032_permMat i0 i0 = TINT_DEF_00032_matId _ := by
        ext i j; simp [TINT_DEF_00032_permMat, TINT_DEF_00032_matId, eq_comm]
      rw [hId]
      have himg : TINT_DEF_00032_matApply (TINT_DEF_00032_matId _) '' F = F := by
        ext x; simp [matApply_matId]
      rw [himg]; exact ⟨hF, rfl⟩
    · have h := lift_borel_to_lebesgue ⟨_, permMat_self_mul i0 p, permMat_self_mul i0 p⟩
        (permMat_borel_measure h0p) F hF
      have hd : |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat i0 p)| = 1 := by
        rw [((TINT_LEM_00009_row_and_elem_ops (TINT_DEF_00032_matId _)).2.2.1 h0p).2]; norm_num
      rw [hd, ofReal_of_nonneg zero_le_one,
        show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul] at h
      exact h
  have hP2_leb : ∀ F ∈ (TINT_DEF_00022_lebesgueSigma (1 + (m + 1))).sets,
      TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i1 q') '' F ∈
        (TINT_DEF_00022_lebesgueSigma (1 + (m + 1))).sets ∧
      TINT_DEF_00022_lebesgueMeasure (1 + (m + 1))
          (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i1 q') '' F) =
        TINT_DEF_00022_lebesgueMeasure (1 + (m + 1)) F := by
    intro F hF
    by_cases h1q : i1 = q'
    · rw [← h1q]
      have hId : TINT_DEF_00032_permMat i1 i1 = TINT_DEF_00032_matId _ := by
        ext i j; simp [TINT_DEF_00032_permMat, TINT_DEF_00032_matId, eq_comm]
      rw [hId]
      have himg : TINT_DEF_00032_matApply (TINT_DEF_00032_matId _) '' F = F := by
        ext x; simp [matApply_matId]
      rw [himg]; exact ⟨hF, rfl⟩
    · have h := lift_borel_to_lebesgue ⟨_, permMat_self_mul i1 q', permMat_self_mul i1 q'⟩
        (permMat_borel_measure h1q) F hF
      have hd : |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_permMat i1 q')| = 1 := by
        rw [((TINT_LEM_00009_row_and_elem_ops (TINT_DEF_00032_matId _)).2.2.1 h1q).2]; norm_num
      rw [hd, ofReal_of_nonneg zero_le_one,
        show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul] at h
      exact h
  have hE01_leb : ∀ F ∈ (TINT_DEF_00022_lebesgueSigma (1 + (m + 1))).sets,
      TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat i0 i1 c) '' F ∈
        (TINT_DEF_00022_lebesgueSigma (1 + (m + 1))).sets ∧
      TINT_DEF_00022_lebesgueMeasure (1 + (m + 1))
          (TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat i0 i1 c) '' F) =
        TINT_DEF_00022_lebesgueMeasure (1 + (m + 1)) F := by
    intro F hF
    have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hinv01 : TINT_DEF_00032_IsInvertibleMat (TINT_DEF_00032_shearMat i0 i1 c) := by
      refine ⟨TINT_DEF_00032_shearMat i0 i1 (-c), shearMat_inv_mul hne01 c, ?_⟩
      have h := shearMat_inv_mul hne01 (-c)
      rwa [neg_neg] at h
    have hd01 : |TINT_DEF_00032_leibnizDet (TINT_DEF_00032_shearMat i0 i1 c)| = 1 := by
      rw [((TINT_LEM_00009_row_and_elem_ops (TINT_DEF_00032_matId _)).2.2.2.2 c hne01).2]; norm_num
    have h := lift_borel_to_lebesgue hinv01 (fun B hB => by
      rw [hd01, ofReal_of_nonneg zero_le_one,
        show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul]
      exact shear01_borel_measure c B hB) F hF
    rw [hd01, ofReal_of_nonneg zero_le_one,
      show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul] at h
    exact h
  -- Comprobación algebraica de la conjugación:
  -- `P_{i0, p} * P_{i1, q'} * E_{i0, i1}(c) * P_{i1, q'} * P_{i0, p} = E_{p, q}(c)`
  have hconj : ∀ x : Fin (1 + (m + 1)) → ℝ,
      TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat p q c) x =
        TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i0 p)
          (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i1 q')
            (TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat i0 i1 c)
              (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i1 q')
                (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i0 p) x)))) := by
    intro x
    ext i
    simp only [permMat_apply, shearMat_apply]
    have hτ2_i0 : τ₂ i0 = i0 := by
      dsimp only [τ₂]
      exact Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)
        hq'0.symm
    have hcond : (τ₂ (τ₁ i) = i0) ↔ i = p := by
      constructor
      · intro h
        have h1 : τ₁ i = τ₂ i0 := by
          calc τ₁ i = τ₂ (τ₂ (τ₁ i)) := (Equiv.swap_apply_self _ _ _).symm
            _ = τ₂ i0 := by rw [h]
        rw [hτ2_i0] at h1
        calc i = τ₁ (τ₁ i) := (Equiv.swap_apply_self _ _ _).symm
          _ = τ₁ i0 := by rw [h1]
          _ = p := Equiv.swap_apply_left i0 p
      · intro hip
        rw [hip]
        have : τ₁ p = i0 := Equiv.swap_apply_right i0 p
        rw [this, hτ2_i0]
    have hq_val : τ₁ (τ₂ i1) = q := by
      have : τ₂ i1 = q' := Equiv.swap_apply_left i1 q'
      rw [this]
      exact Equiv.swap_apply_self i0 p q
    have hback : τ₁ (τ₂ (τ₂ (τ₁ i))) = i := by
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
    change x i + (if i = p then c * x q else 0) =
      x (τ₁ (τ₂ (τ₂ (τ₁ i)))) + if τ₂ (τ₁ i) = i0 then c * x (τ₁ (τ₂ i1)) else 0
    rw [hback, hq_val]
    by_cases hip : i = p
    · rw [if_pos hip, if_pos (hcond.mpr hip)]
    · rw [if_neg hip, if_neg (mt hcond.mp hip)]
  have himg_eq : TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat p q c) '' E =
      TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i0 p) ''
        (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i1 q') ''
          (TINT_DEF_00032_matApply (TINT_DEF_00032_shearMat i0 i1 c) ''
            (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i1 q') ''
              (TINT_DEF_00032_matApply (TINT_DEF_00032_permMat i0 p) '' E)))) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hconj x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hconj x⟩
  obtain ⟨h1m, h1v⟩ := hP1_leb E hE
  obtain ⟨h2m, h2v⟩ := hP2_leb _ h1m
  obtain ⟨h3m, h3v⟩ := hE01_leb _ h2m
  obtain ⟨h4m, h4v⟩ := hP2_leb _ h3m
  obtain ⟨h5m, h5v⟩ := hP1_leb _ h4m
  rw [himg_eq, hdet1, ofReal_of_nonneg zero_le_one,
    show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl, one_mul]
  exact ⟨h5m, h5v.trans (h4v.trans (h3v.trans (h2v.trans h1v)))⟩

/-- Fórmula de transformación para cualquier matriz elemental `F`. -/
private lemma elemMat_lebesgue_measure {n : ℕ} (F : TINT_LEM_00009_ElemMat n)
    (E : Set (Fin n → ℝ)) (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00032_matApply F.toMat '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply F.toMat '' E) =
      ofReal |TINT_DEF_00032_leibnizDet F.toMat| * TINT_DEF_00022_lebesgueMeasure n E := by
  cases F with
  | perm p q hpq =>
    exact lift_borel_to_lebesgue ⟨_, permMat_self_mul p q, permMat_self_mul p q⟩
      (permMat_borel_measure hpq) E hE
  | scale p c hc =>
    have hinv : TINT_DEF_00032_IsInvertibleMat (TINT_DEF_00032_scaleMat p c) := by
      refine ⟨TINT_DEF_00032_scaleMat p c⁻¹, scaleMat_inv_mul p hc, ?_⟩
      have h := scaleMat_inv_mul p (inv_ne_zero hc)
      rwa [inv_inv] at h
    exact lift_borel_to_lebesgue hinv (scaleMat_borel_measure p hc) E hE
  | shear p q hpq c =>
    exact shearMat_lebesgue_measure hpq c E hE

/-- Fórmula de transformación para un producto finito de matrices elementales. -/
private lemma elemListProd_lebesgue_measure {n : ℕ} (L : List (TINT_LEM_00009_ElemMat n))
    (E : Set (Fin n → ℝ)) (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00032_matApply (TINT_LEM_00009_elemListProd L) '' E ∈
      (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n
        (TINT_DEF_00032_matApply (TINT_LEM_00009_elemListProd L) '' E) =
      ofReal |TINT_DEF_00032_leibnizDet (TINT_LEM_00009_elemListProd L)| *
        TINT_DEF_00022_lebesgueMeasure n E := by
  induction L generalizing E with
  | nil =>
    have himg : TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) '' E = E := by
      ext x; simp [matApply_matId]
    refine ⟨by simpa [TINT_LEM_00009_elemListProd, himg] using hE, ?_⟩
    simp [TINT_LEM_00009_elemListProd, himg, leibnizDet_matId,
      show finite 1 zero_le_one = (1 : TINT_DEF_00015_NNExtReal) from rfl]
  | cons F Fs ih =>
    obtain ⟨hFs_m, hFs_v⟩ := ih E hE
    obtain ⟨hF_m, hF_v⟩ := elemMat_lebesgue_measure F _ hFs_m
    have himg : TINT_DEF_00032_matApply (TINT_LEM_00009_elemListProd (F :: Fs)) '' E =
        TINT_DEF_00032_matApply F.toMat ''
          (TINT_DEF_00032_matApply (TINT_LEM_00009_elemListProd Fs) '' E) := by
      rw [← Set.image_comp]
      congr 1; funext x; exact matApply_matMul F.toMat _ x
    rw [himg]
    refine ⟨hF_m, ?_⟩
    rw [hF_v, hFs_v, ← mul_assoc]
    congr 1
    simp only [TINT_LEM_00009_elemListProd]
    rw [elemMat_det_mul, abs_mul,
      ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (abs_nonneg _),
      ofReal_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), finite_mul_finite]

/-- `TINT-THM-00039` (Parte 1, `choice-use: AC_omega`): Para toda matriz `A ∈ M_n(ℝ)`
(invertible o singular) y todo `E ∈ ℒ(ℝⁿ)`, se cumple `A(E) ∈ ℒ(ℝⁿ)` y
`λ_n(A(E)) = |det A| · λ_n(E)`. -/
theorem TINT_THM_00039_linear_measure {n : ℕ} (A : TINT_DEF_00032_MatrixRn n)
    (E : Set (Fin n → ℝ)) (hE : E ∈ (TINT_DEF_00022_lebesgueSigma n).sets) :
    TINT_DEF_00032_matApply A '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply A '' E) =
      ofReal |TINT_DEF_00032_leibnizDet A| * TINT_DEF_00022_lebesgueMeasure n E := by
  obtain ⟨L, _, hEqId, hNeId⟩ := TINT_LEM_00009_gauss_reduction A
  by_cases hR : TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A = TINT_DEF_00032_matId n
  · obtain ⟨hA_eq, _, _⟩ := hEqId hR
    rw [hA_eq]
    exact elemListProd_lebesgue_measure _ E hE
  · obtain ⟨_, hlast_app, hdet0, _⟩ := hNeId hR
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hR (by ext i; exact Fin.elim0 i)
    -- Hiperplano coordenado `H = {z | z_{n-1} = 0}` de medida nula
    let last : Fin n := ⟨n - 1, by omega⟩
    let H : Set (Fin n → ℝ) := { z | z last = 0 }
    have hH_cov : H = ⋃ k : ℕ, TINT_DEF_00018_closedBox
        (fun i => if i = last then 0 else -((k : ℝ) + 1))
        (fun i => if i = last then 0 else (k : ℝ) + 1) := by
      ext z
      simp only [H, Set.mem_setOf_eq, Set.mem_iUnion, TINT_DEF_00018_closedBox]
      constructor
      · intro hz
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨last, Finset.mem_univ last⟩
        let M := Finset.univ.sup' hne (fun i : Fin n => |z i|)
        obtain ⟨k, hk⟩ := exists_nat_gt M
        refine ⟨k, fun i => ?_⟩
        by_cases hil : i = last
        · subst hil; simp [hz]
        · rw [if_neg hil, if_neg hil]
          have hi : |z i| ≤ M := Finset.le_sup' (fun j : Fin n => |z j|) (Finset.mem_univ i)
          exact abs_le.mp (by linarith)
      · rintro ⟨k, hk⟩
        have h := hk last
        simp only [ite_true] at h
        linarith
    have hH_box_null : ∀ k : ℕ, TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox
        (fun i => if i = last then 0 else -((k : ℝ) + 1))
        (fun i => if i = last then 0 else (k : ℝ) + 1)) = 0 := fun k => by
      rw [TINT_THM_00025_box_vol.1 _ _ (fun i => by split_ifs <;> linarith)]
      have hprod0 : (∏ i : Fin n,
          ((if i = last then (0 : ℝ) else (k : ℝ) + 1) -
           (if i = last then (0 : ℝ) else -((k : ℝ) + 1)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ last) (by simp)
      rw [hprod0, ofReal_of_nonneg (le_refl 0)]; rfl
    have hH_null : TINT_PRO_00027_lebesgueOuter n H = 0 := by
      rw [hH_cov]
      refine le_antisymm ?_ (zero_le _)
      calc TINT_PRO_00027_lebesgueOuter n (⋃ k, _)
          ≤ TINT_DEF_00016_extSeries (fun k => TINT_PRO_00027_lebesgueOuter n _) :=
            (TINT_PRO_00027_lebesgueOuter n).iUnion_le _
        _ = 0 := by
            have hz : (fun k : ℕ => TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_closedBox
                (fun i => if i = last then 0 else -((k : ℝ) + 1))
                (fun i => if i = last then 0 else (k : ℝ) + 1))) = fun _ => 0 :=
              funext hH_box_null
            rw [hz]; exact TINT_DEF_00016_extSeries_zero
    have hH_meas : H ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 H hH_null
    let Linv := L.reverse.map TINT_LEM_00009_ElemMat.inv
    obtain ⟨_, hEinv_H_val⟩ := elemListProd_lebesgue_measure Linv H hH_meas
    have hEinv_H_null : TINT_PRO_00027_lebesgueOuter n
        (TINT_DEF_00032_matApply (TINT_LEM_00009_elemListProd Linv) '' H) = 0 := by
      change TINT_DEF_00022_lebesgueMeasure n _ = 0
      rw [hEinv_H_val]
      change ofReal _ * TINT_PRO_00027_lebesgueOuter n H = 0
      rw [hH_null, mul_zero]
    have hAE_sub : TINT_DEF_00032_matApply A '' E ⊆
        TINT_DEF_00032_matApply (TINT_LEM_00009_elemListProd Linv) '' H := by
      rintro _ ⟨x, _, rfl⟩
      refine ⟨TINT_DEF_00032_matApply
        (TINT_DEF_00032_matMul (TINT_LEM_00009_elemListProd L) A) x, hlast_app hn x, ?_⟩
      rw [← matApply_matMul, ← matMul_assoc, (elemListProd_inv L).2, matId_matMul]
    have hAE_null : TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00032_matApply A '' E) = 0 :=
      le_antisymm (hEinv_H_null ▸ (TINT_PRO_00027_lebesgueOuter n).mono hAE_sub) (zero_le _)
    have hAE_meas : TINT_DEF_00032_matApply A '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
      (TINT_THM_00024_caratheodory (TINT_PRO_00027_lebesgueOuter n)).1 _ hAE_null
    refine ⟨hAE_meas, ?_⟩
    rw [hdet0, abs_zero, ofReal_of_nonneg (le_refl 0), ← zero_def, zero_mul]
    exact hAE_null

/-- Lema abstracto de cambio de variable por retroceso (`pullback`) para la integral no negativa:
si `Φ : X → Y` es sobreyectiva, preserva medibilidad por preimagen y escala la medida por una
constante `c`, entonces `∫ f dν = c · ∫ (f ∘ Φ) dμ` para toda `f` medible no negativa. -/
private lemma pullback_nnIntegral_of_surj {X Y : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} {N : TINT_DEF_00017_SigmaAlgebra Y}
    (μ : TINT_DEF_00020_Measure M) (ν : TINT_DEF_00020_Measure N)
    (Φ : X → Y) (hsurj : Function.Surjective Φ)
    (hpre_m : ∀ E ∈ N.sets, Φ ⁻¹' E ∈ M.sets)
    (c : TINT_DEF_00015_NNExtReal)
    (hpre_v : ∀ E ∈ N.sets, ν E = c * μ (Φ ⁻¹' E))
    (f : Y → TINT_DEF_00015_NNExtReal) (hf : TINT_DEF_00023_NNMeasurable N f) :
    TINT_DEF_00023_NNMeasurable M (fun x => f (Φ x)) ∧
    TINT_DEF_00026_nnIntegral ν f =
      c * TINT_DEF_00026_nnIntegral μ (fun x => f (Φ x)) := by
  have hfΦ : TINT_DEF_00023_NNMeasurable M (fun x => f (Φ x)) := fun a => hpre_m _ (hf a)
  have hsum_mul : ∀ (S : Finset ℝ) (k : TINT_DEF_00015_NNExtReal)
      (g : ℝ → TINT_DEF_00015_NNExtReal),
      k * ∑ j ∈ S, g j = ∑ j ∈ S, k * g j := fun S k g => by
    refine Finset.induction_on S (by simp) fun a t ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]
  have hsimple : ∀ s : TINT_DEF_00024_SimpleNNFun N,
      TINT_DEF_00026_nnIntegral ν s.toNNFun =
        c * TINT_DEF_00026_nnIntegral μ (fun x => s.toNNFun (Φ x)) := by
    intro s
    let sΦ : TINT_DEF_00024_SimpleNNFun M := {
      toFun := fun x => s.toFun (Φ x)
      nonneg := fun x => s.nonneg (Φ x)
      measurable := fun a => hpre_m _ (s.measurable a)
      finite_range := s.finite_range.subset (by rintro _ ⟨x, rfl⟩; exact ⟨Φ x, rfl⟩)
    }
    have hsΦ_fn : (fun x => s.toNNFun (Φ x)) = sΦ.toNNFun := funext fun _ => ext_finite rfl
    rw [TINT_PRO_00032_consistent_simple ν s, hsΦ_fn, TINT_PRO_00032_consistent_simple μ sΦ]
    unfold TINT_DEF_00025_simpleIntegral
    have hvals : sΦ.canonicalValues = s.canonicalValues := by
      ext r
      simp only [TINT_DEF_00024_SimpleNNFun.canonicalValues, Set.Finite.mem_toFinset, Set.mem_range]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨Φ x, hx⟩
      · rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, hy⟩
    rw [hvals, hsum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfib : sΦ.fiber r = Φ ⁻¹' s.fiber r := rfl
    rw [hfib, hpre_v (s.fiber r) (s.fiber_measurable r), ← mul_assoc, mul_comm (ofReal r), mul_assoc]
  have hsup_mul : ∀ (k : TINT_DEF_00015_NNExtReal) (g : ℕ → TINT_DEF_00015_NNExtReal),
      k * TINT_PRO_00023_nnSup (Set.range g) =
        TINT_PRO_00023_nnSup (Set.range (fun m => k * g m)) := fun k g => by
    refine le_antisymm ?_ ?_
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · cases k with
        | posInf =>
          by_cases h0 : ∀ m, g m = 0
          · have hsup0 : TINT_PRO_00023_nnSup (Set.range g) = 0 :=
              le_antisymm (nnSup_le (by rintro _ ⟨m, rfl⟩; simp [h0 m])) (zero_le _)
            rw [hsup0, mul_zero]; exact zero_le _
          · push Not at h0
            obtain ⟨m, hm⟩ := h0
            have hinf : posInf * g m = posInf := by
              cases hg : g m with
              | posInf => exact posInf_mul_posInf
              | finite r hr =>
                rw [posInf_mul_finite, if_neg]
                intro hr0; subst hr0; exact hm (hg.trans rfl)
            have hle : posInf ≤ TINT_PRO_00023_nnSup (Set.range (fun i => posInf * g i)) :=
              le_trans (le_of_eq hinf.symm) (le_nnSup (⟨m, rfl⟩ : posInf * g m ∈ Set.range (fun i => posInf * g i)))
            exact le_trans (le_posInf _) hle
        | finite r hr =>
          have hrpos : 0 < r := lt_of_le_of_ne hr (fun h => hk0 (ext_finite h.symm))
          have hinv_le : TINT_PRO_00023_nnSup (Set.range g) ≤
              finite r⁻¹ (inv_nonneg.mpr hr) *
                TINT_PRO_00023_nnSup (Set.range (fun m => finite r hr * g m)) := by
            refine nnSup_le ?_
            rintro _ ⟨m, rfl⟩
            have hprod1 : finite r⁻¹ (inv_nonneg.mpr hr) * finite r hr = 1 := by
              rw [finite_mul_finite]
              exact ext_finite (inv_mul_cancel₀ (ne_of_gt hrpos))
            calc g m = (finite r⁻¹ (inv_nonneg.mpr hr) * finite r hr) * g m := by
                  rw [hprod1, one_mul]
              _ = finite r⁻¹ (inv_nonneg.mpr hr) * (finite r hr * g m) := mul_assoc _ _ _
              _ ≤ finite r⁻¹ (inv_nonneg.mpr hr) *
                    TINT_PRO_00023_nnSup (Set.range (fun m => finite r hr * g m)) :=
                  mul_le_mul' (le_refl _) (le_nnSup ⟨m, rfl⟩)
          have hmul := mul_le_mul' (le_refl (finite r hr)) hinv_le
          have hprod2 : finite r hr * finite r⁻¹ (inv_nonneg.mpr hr) = 1 := by
            rw [finite_mul_finite]
            exact ext_finite (mul_inv_cancel₀ (ne_of_gt hrpos))
          rw [← mul_assoc, hprod2, one_mul] at hmul
          exact hmul
    · refine nnSup_le ?_
      rintro _ ⟨m, rfl⟩
      exact mul_le_mul' (le_refl k) (le_nnSup ⟨m, rfl⟩)
  let sn := TINT_THM_00028_dyadicApprox f hf
  have hs := TINT_THM_00028_simple_approximation f hf
  have hbl1 := (TINT_THM_00029_monotone_convergence ν
    (fun k => (sn k).toNNFun) (fun k => (sn k).toNNFun_measurable)
    (fun k y => finite_le_finite.mpr (hs.2.1 k y))).2
  have hbl2 := (TINT_THM_00029_monotone_convergence μ
    (fun k x => (sn k).toNNFun (Φ x))
    (fun k a => hpre_m _ ((sn k).toNNFun_measurable a))
    (fun k x => finite_le_finite.mpr (hs.2.1 k (Φ x)))).2
  have hseq1 : nnSeqSup (fun k => (sn k).toNNFun) = f := funext hs.2.2.2.1
  have hseq2 : nnSeqSup (fun k x => (sn k).toNNFun (Φ x)) = fun x => f (Φ x) :=
    funext fun x => hs.2.2.2.1 (Φ x)
  rw [hseq1] at hbl1
  rw [hseq2] at hbl2
  refine ⟨hfΦ, ?_⟩
  rw [hbl1, hbl2, hsup_mul]
  congr 1; ext v; simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hsimple (sn k)).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, hsimple (sn k)⟩

/-- `TINT-THM-00039` (Parte 2a, `choice-use: AC_omega`): Fórmula integral lineal para funciones
Lebesgue-medibles no negativas `f : ℝⁿ → [0, +∞]` cuando `det A ≠ 0`. -/
theorem TINT_THM_00039_linear_nnIntegral {n : ℕ} {A : TINT_DEF_00032_MatrixRn n}
    (hdet : TINT_DEF_00032_leibnizDet A ≠ 0)
    (f : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal)
    (hf : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) f) :
    TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
        (fun x => f (TINT_DEF_00032_matApply A x)) ∧
    TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) f =
      ofReal |TINT_DEF_00032_leibnizDet A| *
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n)
          (fun x => f (TINT_DEF_00032_matApply A x)) := by
  have hAinv : TINT_DEF_00032_IsInvertibleMat A :=
    (TINT_LEM_00009_det_mul_transpose_orth.2.2.1 A).mpr hdet
  obtain ⟨B, hAB, hBA⟩ := hAinv
  have hsurjA : Function.Surjective (TINT_DEF_00032_matApply A) :=
    (TINT_LEM_00009_norm_and_continuity.2.2.2 A ⟨B, hAB, hBA⟩).1.2
  have hpre_eq : ∀ E : Set (Fin n → ℝ),
      TINT_DEF_00032_matApply A ⁻¹' E = TINT_DEF_00032_matApply B '' E := by
    intro E; ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx; exact ⟨TINT_DEF_00032_matApply A x, hx, by rw [← matApply_matMul, hBA, matApply_matId]⟩
    · rintro ⟨y, hy, rfl⟩; rwa [← matApply_matMul, hAB, matApply_matId]
  have hpre_meas : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      TINT_DEF_00032_matApply A ⁻¹' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun E hE => by
    rw [hpre_eq E]; exact (TINT_THM_00039_linear_measure B E hE).1
  have hpre_val : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      TINT_DEF_00022_lebesgueMeasure n E =
        ofReal |TINT_DEF_00032_leibnizDet A| *
          TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00032_matApply A ⁻¹' E) := fun E hE => by
    have hE_img : TINT_DEF_00032_matApply A '' (TINT_DEF_00032_matApply A ⁻¹' E) = E :=
      Set.image_preimage_eq E hsurjA
    have h := (TINT_THM_00039_linear_measure A _ (hpre_meas E hE)).2
    rwa [hE_img] at h
  exact pullback_nnIntegral_of_surj (TINT_DEF_00022_lebesgueMeasure n)
    (TINT_DEF_00022_lebesgueMeasure n) (TINT_DEF_00032_matApply A) hsurjA
    hpre_meas (ofReal |TINT_DEF_00032_leibnizDet A|) hpre_val f hf

/-- `TINT-THM-00039` (Parte 2b, `choice-use: AC_omega`): Fórmula integral lineal en `ℒ¹(ℝⁿ, λ_n)`
cuando `det A ≠ 0`. -/
theorem TINT_THM_00039_linear_l1Integral {n : ℕ} {A : TINT_DEF_00032_MatrixRn n}
    (hdet : TINT_DEF_00032_leibnizDet A ≠ 0)
    (f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal)
    (hf : TINT_DEF_00023_LebesgueMeasurable f) :
    TINT_DEF_00023_LebesgueMeasurable (fun x => f (TINT_DEF_00032_matApply A x)) ∧
    (TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n) f ↔
      TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n)
        (fun x => f (TINT_DEF_00032_matApply A x))) ∧
    (TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n) f →
      TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n) f =
        |TINT_DEF_00032_leibnizDet A| *
          TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n)
            (fun x => f (TINT_DEF_00032_matApply A x))) := by
  have hAinv : TINT_DEF_00032_IsInvertibleMat A :=
    (TINT_LEM_00009_det_mul_transpose_orth.2.2.1 A).mpr hdet
  obtain ⟨B, hAB, hBA⟩ := hAinv
  have hpre_meas : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      TINT_DEF_00032_matApply A ⁻¹' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun E hE => by
    have hEq : TINT_DEF_00032_matApply A ⁻¹' E = TINT_DEF_00032_matApply B '' E := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx; exact ⟨TINT_DEF_00032_matApply A x, hx, by rw [← matApply_matMul, hBA, matApply_matId]⟩
      · rintro ⟨y, hy, rfl⟩; rwa [← matApply_matMul, hAB, matApply_matId]
    rw [hEq]; exact (TINT_THM_00039_linear_measure B E hE).1
  have hfA_meas : TINT_DEF_00023_LebesgueMeasurable (fun x => f (TINT_DEF_00032_matApply A x)) :=
    fun a => hpre_meas _ (hf a)
  have hpos_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun y => extPosPart (f y)) :=
    (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf hf).2.2.2.2.1
  have hneg_m : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n)
      (fun y => extNegPart (f y)) :=
    (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf hf).2.2.2.2.2.1
  have hpos_eq := (TINT_THM_00039_linear_nnIntegral hdet _ hpos_m).2
  have hneg_eq := (TINT_THM_00039_linear_nnIntegral hdet _ hneg_m).2
  have hdet_pos : 0 < |TINT_DEF_00032_leibnizDet A| := abs_pos.mpr hdet
  have hfin_iff : ∀ u : TINT_DEF_00015_NNExtReal,
      ofReal |TINT_DEF_00032_leibnizDet A| * u < posInf ↔ u < posInf := fun u => by
    cases u with
    | posInf =>
      rw [ofReal_of_nonneg (le_of_lt hdet_pos), finite_mul_posInf,
        if_neg (ne_of_gt hdet_pos)]
    | finite r hr =>
      rw [ofReal_of_nonneg (le_of_lt hdet_pos), finite_mul_finite]
      exact ⟨fun _ => finite_lt_posInf r hr, fun _ => finite_lt_posInf _ _⟩
  refine ⟨hfA_meas, ?_, ?_⟩
  · constructor
    · rintro ⟨_, hp, hn⟩
      rw [hpos_eq, hfin_iff] at hp
      rw [hneg_eq, hfin_iff] at hn
      exact ⟨hfA_meas, hp, hn⟩
    · rintro ⟨_, hp, hn⟩
      refine ⟨hf, ?_, ?_⟩
      · rw [hpos_eq, hfin_iff]; exact hp
      · rw [hneg_eq, hfin_iff]; exact hn
  · rintro ⟨_, hp, hn⟩
    unfold TINT_DEF_00028_l1Integral
    rw [hpos_eq] at hp ⊢
    rw [hneg_eq] at hn ⊢
    have hp' := (hfin_iff _).mp hp
    have hn' := (hfin_iff _).mp hn
    have htoReal : ∀ u : TINT_DEF_00015_NNExtReal, u < posInf →
        (ofReal |TINT_DEF_00032_leibnizDet A| * u).toReal =
          |TINT_DEF_00032_leibnizDet A| * u.toReal := fun u hu => by
      cases u with
      | posInf => exact False.elim (lt_irrefl _ hu)
      | finite r hr =>
        rw [ofReal_of_nonneg (le_of_lt hdet_pos), finite_mul_finite]; rfl
    rw [htoReal _ hp', htoReal _ hn']
    ring

/-! ### `TINT-COR-00012` (§7.5.4, `choice-use: AC_omega`): Invariancia bajo isometrías afines ortogonales -/

/-- Traslación de la integral de Lebesgue no negativa en `ℝⁿ` (`∫ f(y) dλ_n = ∫ f(z + v) dλ_n`). -/
private lemma translate_nnIntegral {n : ℕ} (v : Fin n → ℝ)
    (f : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal)
    (hf : TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) f) :
    TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (fun x => f (fun i => x i + v i)) ∧
    TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) f =
      TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun x => f (fun i => x i + v i)) := by
  have hsurj : Function.Surjective (fun x : Fin n → ℝ => fun i => x i + v i) :=
    fun y => ⟨fun i => y i - v i, funext fun i => by ring⟩
  have hpre_eq : ∀ E : Set (Fin n → ℝ),
      (fun x : Fin n → ℝ => fun i => x i + v i) ⁻¹' E =
        TINT_PRO_00028_translateSet E (fun i => -v i) := by
    intro E; ext x
    simp only [Set.mem_preimage, TINT_PRO_00028_translateSet, Set.mem_image]
    constructor
    · intro hx; exact ⟨fun i => x i + v i, hx, funext fun i => by ring⟩
    · rintro ⟨y, hy, rfl⟩; simpa [show (fun i => y i + -v i + v i) = y from funext fun i => by ring] using hy
  have hpre_meas : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      (fun x : Fin n → ℝ => fun i => x i + v i) ⁻¹' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets :=
    fun E hE => by
      rw [hpre_eq E]
      exact (TINT_PRO_00028_translation_invariance E (fun i => -v i)).2.1.mp hE
  have hpre_val : ∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      TINT_DEF_00022_lebesgueMeasure n E =
        1 * TINT_DEF_00022_lebesgueMeasure n ((fun x : Fin n → ℝ => fun i => x i + v i) ⁻¹' E) :=
    fun E _ => by
      rw [one_mul, hpre_eq E]
      exact (TINT_PRO_00028_translation_invariance E (fun i => -v i)).2.2.symm
  have hres := pullback_nnIntegral_of_surj (TINT_DEF_00022_lebesgueMeasure n)
    (TINT_DEF_00022_lebesgueMeasure n) (fun x : Fin n → ℝ => fun i => x i + v i)
    hsurj hpre_meas 1 hpre_val f hf
  rw [one_mul] at hres
  exact hres

/-- `TINT-COR-00012` (§7.5.4, `choice-use: AC_omega`): Invariancia de `ℒ(ℝⁿ)`, `λ_n`, la integral
no negativa y la integral `ℒ¹` bajo toda isometría afín ortogonal `S(x) = Qx + v` (`Q ∈ O(n)`). -/
theorem TINT_COR_00012_orthogonal_isometry_invariance {n : ℕ}
    (Q : TINT_DEF_00032_MatrixRn n) (hQ : TINT_DEF_00032_IsOrthogonalMat Q) (v : Fin n → ℝ) :
    let S : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => TINT_DEF_00032_matApply Q x i + v i
    (∀ E ∈ (TINT_DEF_00022_lebesgueSigma n).sets,
      S '' E ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
      TINT_DEF_00022_lebesgueMeasure n (S '' E) = TINT_DEF_00022_lebesgueMeasure n E) ∧
    (∀ f : (Fin n → ℝ) → TINT_DEF_00015_NNExtReal,
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) f →
      TINT_DEF_00023_NNMeasurable (TINT_DEF_00022_lebesgueSigma n) (fun x => f (S x)) ∧
      TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) f =
        TINT_DEF_00026_nnIntegral (TINT_DEF_00022_lebesgueMeasure n) (fun x => f (S x))) ∧
    (∀ f : (Fin n → ℝ) → TINT_DEF_00015_ExtReal,
      TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n) f →
      TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n) (fun x => f (S x)) ∧
      TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n) f =
        TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n) (fun x => f (S x))) := by
  intro S
  have hdetQ1 : |TINT_DEF_00032_leibnizDet Q| = 1 :=
    TINT_LEM_00009_det_mul_transpose_orth.2.2.2.2 Q hQ
  have hdetQne : TINT_DEF_00032_leibnizDet Q ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdetQ1; norm_num at hdetQ1
  have hof1 : ofReal |TINT_DEF_00032_leibnizDet Q| = 1 := by
    rw [hdetQ1, ofReal_of_nonneg zero_le_one]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    have hSE : S '' E = TINT_PRO_00028_translateSet (TINT_DEF_00032_matApply Q '' E) v := by
      ext y; simp [S, TINT_PRO_00028_translateSet]
    obtain ⟨hQm, hQv⟩ := TINT_THM_00039_linear_measure Q E hE
    rw [hof1, one_mul] at hQv
    have htr := TINT_PRO_00028_translation_invariance (TINT_DEF_00032_matApply Q '' E) v
    rw [hSE]
    exact ⟨htr.2.1.mp hQm, htr.2.2.trans hQv⟩
  · intro f hf
    obtain ⟨h1m, h1v⟩ := translate_nnIntegral v f hf
    obtain ⟨h2m, h2v⟩ := TINT_THM_00039_linear_nnIntegral hdetQne (fun z => f (fun i => z i + v i)) h1m
    rw [hof1, one_mul] at h2v
    exact ⟨h2m, h1v.trans h2v⟩
  · intro f hf
    have hpos := translate_nnIntegral v (fun y => extPosPart (f y))
      (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf.1 hf.1).2.2.2.2.1
    have hneg := translate_nnIntegral v (fun y => extNegPart (f y))
      (TINT_PRO_00030_algebra (TINT_DEF_00022_lebesgueSigma n) hf.1 hf.1).2.2.2.2.2.1
    have hfv_meas : TINT_DEF_00023_LebesgueMeasurable (fun z => f (fun i => z i + v i)) := fun a => by
      have hpre_eq : { z : Fin n → ℝ | TINT_DEF_00015_ExtReal.finite a < f (fun i => z i + v i) } =
            TINT_PRO_00028_translateSet { y | TINT_DEF_00015_ExtReal.finite a < f y } (fun i => -v i) := by
        ext z; simp only [Set.mem_setOf_eq, TINT_PRO_00028_translateSet, Set.mem_image]
        constructor
        · intro hz; exact ⟨fun i => z i + v i, hz, funext fun i => by ring⟩
        · rintro ⟨y, hy, rfl⟩
          simpa [show (fun i => y i + -v i + v i) = y from funext fun i => by ring] using hy
      rw [hpre_eq]
      exact (TINT_PRO_00028_translation_invariance _ (fun i => -v i)).2.1.mp (hf.1 a)
    have hfv_L1 : TINT_DEF_00028_L1Integrable (TINT_DEF_00022_lebesgueMeasure n)
        (fun z => f (fun i => z i + v i)) :=
      ⟨hfv_meas, hpos.2 ▸ hf.2.1, hneg.2 ▸ hf.2.2⟩
    have hlin := TINT_THM_00039_linear_l1Integral hdetQne (fun z => f (fun i => z i + v i)) hfv_meas
    refine ⟨hlin.2.1.mp hfv_L1, ?_⟩
    have hv_eq : TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n) f =
        TINT_DEF_00028_l1Integral (TINT_DEF_00022_lebesgueMeasure n)
          (fun z => f (fun i => z i + v i)) := by
      unfold TINT_DEF_00028_l1Integral
      rw [hpos.2, hneg.2]
    rw [hv_eq, hlin.2.2 hfv_L1, hdetQ1, one_mul]

end TratadoIntegracion.Chapter7.LinearLebesgue
