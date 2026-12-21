import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter7.LinearLebesgue

/-!
# Capítulo 9, Sección 9.2 — Bolas euclidianas, cubrimientos de Vitali y duplicación de `λ_n`

Certificación en nivel `lean-structural` de los seis resultados de §9.2 de `TINT-C09 v1.0.0`
(100 % libre de elección plena y de elección dependiente, sin importar el conjunto no medible del
Capítulo 5 ni atajos de la biblioteca estándar):

- `TINT-DEF-00039` (`choice-use: none`): Norma euclidiana, distancia, bolas abiertas/cerradas y
  dilatación concéntrica `c B(x, r) := B(x, c r)`.
- `TINT-PRO-00043` (`choice-use: none`): Axiomas de norma, equivalencia con la norma del máximo,
  apertura/Borel-medibilidad y base numerable racional `ℬ_n^ℚ`.
- `TINT-LEM-00012` (`choice-use: none`): Lema de cubrimiento finito de Vitali (`3r`).
- `TINT-THM-00049` (`choice-use: none`): Teorema de cubrimiento numerable de Vitali (`5r`) por
  capas diádicas y recursión determinista.
- `TINT-COR-00015` (`choice-use: AC_omega`): Versión para familias arbitrarias de bolas abiertas
  con radios acotados (`5r`).
- `TINT-PRO-00048` (`choice-use: AC_omega`): Volumen exacto `ω_n r^n`, duplicación y cota de
  volumen de Vitali (`3r`) para `λ_n`.
-/

namespace TratadoIntegracion.Chapter9.VitaliCovering

open Function
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter7.LinearLebesgue

/-! ### `TINT-DEF-00039` — Norma euclidiana, bolas euclidianas y dilataciones -/

/-- `TINT-DEF-00039`: Norma euclidiana `‖x‖₂ := √(∑ᵢ xᵢ²)` en `ℝⁿ`. -/
noncomputable def TINT_DEF_00039_euclidNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (x i) ^ 2)

/-- `TINT-DEF-00039`: Distancia euclidiana `d₂(x, y) := ‖x - y‖₂` en `ℝⁿ`. -/
noncomputable def TINT_DEF_00039_euclidDist {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  TINT_DEF_00039_euclidNorm (fun i => x i - y i)

/-- `TINT-DEF-00039`: Bola euclidiana abierta `B(x, r) := {y : ‖y - x‖₂ < r}`. -/
def TINT_DEF_00039_euclidBall {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  { y : Fin n → ℝ | TINT_DEF_00039_euclidDist y x < r }

/-- `TINT-DEF-00039`: Bola euclidiana cerrada `B̄(x, r) := {y : ‖y - x‖₂ ≤ r}`. -/
def TINT_DEF_00039_closedEuclidBall {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  { y : Fin n → ℝ | TINT_DEF_00039_euclidDist y x ≤ r }

/-- `TINT-DEF-00039`: Bola dilatada concéntrica `c B(x, r) := B(x, c r)`. -/
def TINT_DEF_00039_dilateBall {n : ℕ} (x : Fin n → ℝ) (r c : ℝ) : Set (Fin n → ℝ) :=
  TINT_DEF_00039_euclidBall x (c * r)

/-! ### `TINT-PRO-00043` — Equivalencia de normas, Borel-medibilidad y base numerable -/

private lemma sum_sq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ ∑ i : Fin n, (x i) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclidNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ TINT_DEF_00039_euclidNorm x :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {n : ℕ} (x : Fin n → ℝ) :
    (TINT_DEF_00039_euclidNorm x) ^ 2 = ∑ i : Fin n, (x i) ^ 2 :=
  Real.sq_sqrt (sum_sq_nonneg x)

lemma euclidDist_comm {n : ℕ} (x y : Fin n → ℝ) :
    TINT_DEF_00039_euclidDist x y = TINT_DEF_00039_euclidDist y x := by
  unfold TINT_DEF_00039_euclidDist TINT_DEF_00039_euclidNorm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma euclidDist_self {n : ℕ} (x : Fin n → ℝ) :
    TINT_DEF_00039_euclidDist x x = 0 := by
  simp [TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm]

/-- Desigualdad algebraica de Cauchy–Schwarz en `ℝⁿ` vía discriminante cuadrático. -/
private lemma real_cauchy_schwarz_sq {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, x i * y i) ^ 2 ≤ (∑ i : Fin n, (x i) ^ 2) * (∑ i : Fin n, (y i) ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ ∑ i : Fin n, (x i + t * y i) ^ 2 := fun t =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A := ∑ i : Fin n, (x i) ^ 2
  let B := ∑ i : Fin n, x i * y i
  let C := ∑ i : Fin n, (y i) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t => by
    have h := hq t
    have heq : ∑ i : Fin n, (x i + t * y i) ^ 2 = A + 2 * t * B + t ^ 2 * C := by
      simp only [A, B, C, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    linarith
  have hC0 : 0 ≤ C := sum_sq_nonneg y
  by_cases hCz : C = 0
  · have hy0 : ∀ i : Fin n, y i = 0 := fun i => by
      have hle : (y i) ^ 2 ≤ C := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      nlinarith
    simp [hy0]
  · have hCp : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCz)
    have hval := hquad (-B / C)
    have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp; ring
    rw [hsimp] at hval
    have : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg hval hC0
      rwa [div_mul_cancel₀ _ hCz] at this
    linarith

lemma euclidNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    TINT_DEF_00039_euclidNorm (fun i => x i + y i) ≤
      TINT_DEF_00039_euclidNorm x + TINT_DEF_00039_euclidNorm y := by
  have hcs_sq := real_cauchy_schwarz_sq x y
  have hcs : ∑ i : Fin n, x i * y i ≤
      TINT_DEF_00039_euclidNorm x * TINT_DEF_00039_euclidNorm y := by
    have hprod_sq : (TINT_DEF_00039_euclidNorm x * TINT_DEF_00039_euclidNorm y) ^ 2 =
        (∑ i : Fin n, (x i) ^ 2) * (∑ i : Fin n, (y i) ^ 2) := by
      rw [mul_pow, euclidNorm_sq, euclidNorm_sq]
    have hnn : 0 ≤ TINT_DEF_00039_euclidNorm x * TINT_DEF_00039_euclidNorm y :=
      mul_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y)
    nlinarith [sq_nonneg (∑ i : Fin n, x i * y i - TINT_DEF_00039_euclidNorm x * TINT_DEF_00039_euclidNorm y)]
  have hsq_le : ∑ i : Fin n, (x i + y i) ^ 2 ≤
      (TINT_DEF_00039_euclidNorm x + TINT_DEF_00039_euclidNorm y) ^ 2 := by
    have hexp : ∑ i : Fin n, (x i + y i) ^ 2 =
        ∑ i : Fin n, (x i) ^ 2 + 2 * (∑ i : Fin n, x i * y i) + ∑ i : Fin n, (y i) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hexp, add_sq, euclidNorm_sq, euclidNorm_sq]
    linarith
  have h := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (add_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y))] at h

lemma euclidDist_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    TINT_DEF_00039_euclidDist x z ≤
      TINT_DEF_00039_euclidDist x y + TINT_DEF_00039_euclidDist y z := by
  have hfun : (fun i => x i - z i) = (fun i => (x i - y i) + (y i - z i)) := by
    funext i; ring
  unfold TINT_DEF_00039_euclidDist; rw [hfun]
  exact euclidNorm_add_le (fun i => x i - y i) (fun i => y i - z i)

/-- `TINT-PRO-00043` (Parte 1): Axiomas de norma euclidiana y equivalencia con `‖·‖_∞`. -/
theorem TINT_PRO_00043_euclidNorm_axioms_and_equiv {n : ℕ} :
    (∀ x : Fin n → ℝ, 0 ≤ TINT_DEF_00039_euclidNorm x) ∧
    (∀ x : Fin n → ℝ, TINT_DEF_00039_euclidNorm x = 0 ↔ x = 0) ∧
    (∀ (lam : ℝ) (x : Fin n → ℝ),
      TINT_DEF_00039_euclidNorm (fun i => lam * x i) = |lam| * TINT_DEF_00039_euclidNorm x) ∧
    (∀ x y : Fin n → ℝ,
      TINT_DEF_00039_euclidNorm (fun i => x i + y i) ≤
        TINT_DEF_00039_euclidNorm x + TINT_DEF_00039_euclidNorm y) ∧
    (∀ x : Fin n → ℝ,
      TINT_DEF_00032_vecInfNorm x ≤ TINT_DEF_00039_euclidNorm x ∧
      TINT_DEF_00039_euclidNorm x ≤ Real.sqrt (n : ℝ) * TINT_DEF_00032_vecInfNorm x) ∧
    (∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      TINT_DEF_00018_openBox (fun i => x i - r / Real.sqrt (n : ℝ))
          (fun i => x i + r / Real.sqrt (n : ℝ)) ⊆ TINT_DEF_00039_euclidBall x r ∧
      TINT_DEF_00039_euclidBall x r ⊆
        TINT_DEF_00018_openBox (fun i => x i - r) (fun i => x i + r)) := by
  have hequiv : ∀ x : Fin n → ℝ,
      TINT_DEF_00032_vecInfNorm x ≤ TINT_DEF_00039_euclidNorm x ∧
      TINT_DEF_00039_euclidNorm x ≤ Real.sqrt (n : ℝ) * TINT_DEF_00032_vecInfNorm x := by
    intro x
    by_cases hn : n = 0
    · subst hn
      simp [TINT_DEF_00032_vecInfNorm, TINT_DEF_00039_euclidNorm]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n => |x i|)
      have hinf_eq : TINT_DEF_00032_vecInfNorm x = |x j| := by
        simp [TINT_DEF_00032_vecInfNorm, hne, hj]
      have hinf_nn : 0 ≤ TINT_DEF_00032_vecInfNorm x := by rw [hinf_eq]; exact abs_nonneg _
      constructor
      · have hle : (x j) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        have h := Real.sqrt_le_sqrt hle
        rw [Real.sqrt_sq_eq_abs] at h
        rwa [hinf_eq]
      · have hle : ∑ i : Fin n, (x i) ^ 2 ≤ (n : ℝ) * (TINT_DEF_00032_vecInfNorm x) ^ 2 := by
          calc ∑ i : Fin n, (x i) ^ 2
              ≤ ∑ _i : Fin n, (TINT_DEF_00032_vecInfNorm x) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi : |x i| ≤ TINT_DEF_00032_vecInfNorm x := by
                  simp only [TINT_DEF_00032_vecInfNorm, dif_pos hne]
                  exact Finset.le_sup' (fun k : Fin n => |x k|) (Finset.mem_univ i)
                have hsq : |x i| ^ 2 ≤ (TINT_DEF_00032_vecInfNorm x) ^ 2 :=
                  sq_le_sq.mpr (by rwa [abs_of_nonneg hinf_nn, abs_abs])
                rwa [sq_abs] at hsq
            _ = (n : ℝ) * (TINT_DEF_00032_vecInfNorm x) ^ 2 := by
                simp
        have h := Real.sqrt_le_sqrt hle
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hinf_nn] at h
        exact h
  refine ⟨euclidNorm_nonneg, ?_, ?_, euclidNorm_add_le, hequiv, ?_⟩
  · intro x; constructor
    · intro hx; funext i
      have hsq : ∑ j : Fin n, (x j) ^ 2 = 0 := by
        have := congrArg (· ^ 2) hx; simpa [euclidNorm_sq] using this
      have hle : (x i) ^ 2 ≤ 0 := hsq ▸ Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    · rintro rfl; simp [TINT_DEF_00039_euclidNorm]
  · intro lam x
    unfold TINT_DEF_00039_euclidNorm
    have heq : ∑ i : Fin n, (lam * x i) ^ 2 = lam ^ 2 * ∑ i : Fin n, (x i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs]
  · intro x r hr
    by_cases hn : n = 0
    · subst hn
      constructor
      · intro y _; simp [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm, hr]
      · intro y _ i; exact Fin.elim0 i
    · have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
      constructor
      · intro y hy
        show TINT_DEF_00039_euclidNorm (fun i => y i - x i) < r
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        have hinf : TINT_DEF_00032_vecInfNorm (fun i => y i - x i) < r / Real.sqrt (n : ℝ) := by
          simp only [TINT_DEF_00032_vecInfNorm, dif_pos hne]
          exact (Finset.sup'_lt_iff hne).mpr fun i _ => abs_lt.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
        calc TINT_DEF_00039_euclidNorm (fun i => y i - x i)
            ≤ Real.sqrt (n : ℝ) * TINT_DEF_00032_vecInfNorm (fun i => y i - x i) := (hequiv _).2
          _ < Real.sqrt (n : ℝ) * (r / Real.sqrt (n : ℝ)) := mul_lt_mul_of_pos_left hinf hsqn_pos
          _ = r := mul_div_cancel₀ r (ne_of_gt hsqn_pos)
      · intro y hy i
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        have hinf : TINT_DEF_00032_vecInfNorm (fun j => y j - x j) < r :=
          lt_of_le_of_lt (hequiv _).1 hy
        have hi : |y i - x i| < r := by
          simp only [TINT_DEF_00032_vecInfNorm, dif_pos hne] at hinf
          exact lt_of_le_of_lt (Finset.le_sup' (fun k : Fin n => |y k - x k|) (Finset.mem_univ i)) hinf
        have := abs_lt.mp hi
        exact ⟨by linarith, by linarith⟩

/-- `TINT-PRO-00043` (Parte 2): Apertura en `𝒯_n` y Borel-medibilidad de bolas abiertas y cerradas. -/
theorem TINT_PRO_00043_euclidBall_open_and_borel {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    TINT_DEF_00018_IsOpenN (TINT_DEF_00039_euclidBall x r) ∧
    TINT_DEF_00039_euclidBall x r ∈ (TINT_DEF_00019_borelSigma n).sets ∧
    TINT_DEF_00018_IsClosedN (TINT_DEF_00039_closedEuclidBall x r) ∧
    TINT_DEF_00039_closedEuclidBall x r ∈ (TINT_DEF_00019_borelSigma n).sets := by
  have heq := TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)
  have hopen : TINT_DEF_00018_IsOpenN (TINT_DEF_00039_euclidBall x r) := by
    intro y hy
    have hrem : 0 < r - TINT_DEF_00039_euclidDist y x := sub_pos.mpr hy
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun z _ => ?_⟩
      show TINT_DEF_00039_euclidDist z x < r
      have h0 : TINT_DEF_00039_euclidDist z x = 0 := by
        simp [TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm]
      have hy0 : TINT_DEF_00039_euclidDist y x = 0 := by
        simp [TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm]
      linarith
    · have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
      let δ := (r - TINT_DEF_00039_euclidDist y x) / Real.sqrt (n : ℝ)
      refine ⟨δ, div_pos hrem hsqn_pos, fun z hz => ?_⟩
      have hzy : TINT_DEF_00039_euclidDist z y < r - TINT_DEF_00039_euclidDist y x := by
        have hbox : z ∈ TINT_DEF_00018_openBox
            (fun i => y i - (r - TINT_DEF_00039_euclidDist y x) / Real.sqrt (n : ℝ))
            (fun i => y i + (r - TINT_DEF_00039_euclidDist y x) / Real.sqrt (n : ℝ)) :=
          fun i => ⟨by linarith [(abs_lt.mp (hz i)).1], by linarith [(abs_lt.mp (hz i)).2]⟩
        exact (heq.2.2.2.2.2 y (r - TINT_DEF_00039_euclidDist y x) hrem).1 hbox
      show TINT_DEF_00039_euclidDist z x < r
      linarith [euclidDist_triangle z y x]
  have hclosed : TINT_DEF_00018_IsClosedN (TINT_DEF_00039_closedEuclidBall x r) := by
    intro y hy
    have hrem : 0 < TINT_DEF_00039_euclidDist y x - r := sub_pos.mpr (lt_of_not_ge hy)
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun z _ => ?_⟩
      show z ∉ TINT_DEF_00039_closedEuclidBall x r
      intro hz
      have hz0 : TINT_DEF_00039_euclidDist z x = 0 := by
        simp [TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm]
      have hy0 : TINT_DEF_00039_euclidDist y x = 0 := by
        simp [TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm]
      have hzr : TINT_DEF_00039_euclidDist z x ≤ r := hz
      linarith
    · have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
      let δ := (TINT_DEF_00039_euclidDist y x - r) / Real.sqrt (n : ℝ)
      refine ⟨δ, div_pos hrem hsqn_pos, fun z hz hzB => ?_⟩
      have hzy : TINT_DEF_00039_euclidDist z y < TINT_DEF_00039_euclidDist y x - r := by
        have hbox : z ∈ TINT_DEF_00018_openBox
            (fun i => y i - (TINT_DEF_00039_euclidDist y x - r) / Real.sqrt (n : ℝ))
            (fun i => y i + (TINT_DEF_00039_euclidDist y x - r) / Real.sqrt (n : ℝ)) :=
          fun i => ⟨by linarith [(abs_lt.mp (hz i)).1], by linarith [(abs_lt.mp (hz i)).2]⟩
        exact (heq.2.2.2.2.2 y (TINT_DEF_00039_euclidDist y x - r) hrem).1 hbox
      rw [euclidDist_comm z y] at hzy
      linarith [euclidDist_triangle y z x, show TINT_DEF_00039_euclidDist z x ≤ r from hzB]
  exact ⟨hopen, TINT_DEF_00019_open_mem_borel hopen, hclosed, TINT_DEF_00019_closed_mem_borel hclosed⟩

/-- `TINT-PRO-00043` (Parte 3): Familia numerable de bolas racionales y base de `𝒯_n`. -/
def TINT_PRO_00043_ratBalls (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  { B | ∃ (q : Fin n → ℚ) (s : ℚ), 0 < s ∧
    B = TINT_DEF_00039_euclidBall (fun i => (q i : ℝ)) (s : ℝ) }

theorem TINT_PRO_00043_ratBall_countable_basis (n : ℕ) :
    (TINT_PRO_00043_ratBalls n).Countable ∧
    (∀ B ∈ TINT_PRO_00043_ratBalls n, TINT_DEF_00018_IsOpenN B) ∧
    (∀ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U →
      ∀ x ∈ U, ∃ B ∈ TINT_PRO_00043_ratBalls n, x ∈ B ∧ B ⊆ U) := by
  have hcount : (TINT_PRO_00043_ratBalls n).Countable := by
    let Φ : (Fin n → ℚ) × { s : ℚ // 0 < s } → Set (Fin n → ℝ) :=
      fun p => TINT_DEF_00039_euclidBall (fun i => (p.1 i : ℝ)) (p.2.1 : ℝ)
    have hsub : TINT_PRO_00043_ratBalls n ⊆ Set.range Φ := by
      rintro B ⟨q, s, hs, rfl⟩; exact ⟨(q, ⟨s, hs⟩), rfl⟩
    exact (Set.countable_range Φ).mono hsub
  have hopen : ∀ B ∈ TINT_PRO_00043_ratBalls n, TINT_DEF_00018_IsOpenN B := by
    rintro B ⟨q, s, _, rfl⟩
    exact (TINT_PRO_00043_euclidBall_open_and_borel (fun i => (q i : ℝ)) (s : ℝ)).1
  have hbasis : ∀ U : Set (Fin n → ℝ), TINT_DEF_00018_IsOpenN U →
      ∀ x ∈ U, ∃ B ∈ TINT_PRO_00043_ratBalls n, x ∈ B ∧ B ⊆ U := by
    intro U hU x hx
    obtain ⟨ρ, hρ, hρU⟩ := hU x hx
    obtain ⟨s, hs_pos, hs_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ρ / 2 by linarith)
    have hsr : 0 < (s : ℝ) := hs_pos
    by_cases hn : n = 0
    · subst hn
      refine ⟨TINT_DEF_00039_euclidBall (fun i => Fin.elim0 i) (s : ℝ),
        ⟨fun i => Fin.elim0 i, s, by exact_mod_cast hs_pos, rfl⟩, ?_, fun y _ => hρU (fun i => Fin.elim0 i)⟩
      show TINT_DEF_00039_euclidDist x (fun i => Fin.elim0 i) < (s : ℝ)
      simpa [TINT_DEF_00039_euclidDist, TINT_DEF_00039_euclidNorm] using hsr
    · have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
      have hcoord : ∀ i : Fin n, ∃ q : ℚ, |x i - (q : ℝ)| < (s : ℝ) / Real.sqrt (n : ℝ) := fun i => by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (show x i - (s : ℝ) / Real.sqrt (n : ℝ) < x i + (s : ℝ) / Real.sqrt (n : ℝ) by
            linarith [div_pos hsr hsqn_pos])
        exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hcoord
      have hxB : x ∈ TINT_DEF_00039_euclidBall (fun i => (q i : ℝ)) (s : ℝ) := by
        have hbox : x ∈ TINT_DEF_00018_openBox
            (fun i => (q i : ℝ) - (s : ℝ) / Real.sqrt (n : ℝ))
            (fun i => (q i : ℝ) + (s : ℝ) / Real.sqrt (n : ℝ)) :=
          fun i => ⟨by linarith [(abs_lt.mp (hq i)).1], by linarith [(abs_lt.mp (hq i)).2]⟩
        exact ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.2.2
          (fun i => (q i : ℝ)) (s : ℝ) hsr).1 hbox
      have hBU : TINT_DEF_00039_euclidBall (fun i => (q i : ℝ)) (s : ℝ) ⊆ U := fun y hy => by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        have hyx : TINT_DEF_00039_euclidDist y x < ρ := by
          have h1 : TINT_DEF_00039_euclidDist y (fun i => (q i : ℝ)) < (s : ℝ) := hy
          have h2 : TINT_DEF_00039_euclidDist (fun i => (q i : ℝ)) x < (s : ℝ) := by
            rw [euclidDist_comm]; exact hxB
          linarith [euclidDist_triangle y (fun i => (q i : ℝ)) x]
        refine hρU fun i => ?_
        have hinf := lt_of_le_of_lt ((TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.2.1 _).1 hyx
        simp only [TINT_DEF_00032_vecInfNorm, dif_pos hne] at hinf
        exact lt_of_le_of_lt (Finset.le_sup' (fun k : Fin n => |y k - x k|) (Finset.mem_univ i)) hinf
      exact ⟨_, ⟨q, s, by exact_mod_cast hs_pos, rfl⟩, hxB, hBU⟩
  exact ⟨hcount, hopen, hbasis⟩

/-! ### `TINT-LEM-00012` — Lema de cubrimiento finito de Vitali (`3r`, sin elección) -/

/-- `TINT-LEM-00012`: Selección voraz determinista en una familia finita de bolas abiertas:
extrae una subcolección disjunta dos a dos `I ⊆ Fin N` cuyas dilataciones concéntricas al triple
cubren toda la unión original. -/
theorem TINT_LEM_00012_vitali_finite_3r {n N : ℕ}
    (x : Fin N → Fin n → ℝ) (r : Fin N → ℝ) (hr : ∀ j : Fin N, 0 < r j) :
    ∃ I : Finset (Fin N),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (TINT_DEF_00039_euclidBall (x i) (r i))
                 (TINT_DEF_00039_euclidBall (x j) (r j))) ∧
      (⋃ j : Fin N, TINT_DEF_00039_euclidBall (x j) (r j)) ⊆
        ⋃ i ∈ I, TINT_DEF_00039_dilateBall (x i) (r i) 3 := by
  classical
  have step : ∀ (S : Finset (Fin N)),
      ∃ I : Finset (Fin N), I ⊆ S ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          Disjoint (TINT_DEF_00039_euclidBall (x i) (r i))
                   (TINT_DEF_00039_euclidBall (x j) (r j))) ∧
        (∀ j ∈ S, TINT_DEF_00039_euclidBall (x j) (r j) ⊆
          ⋃ i ∈ I, TINT_DEF_00039_dilateBall (x i) (r i) 3) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h m ih =>
      by_cases hS : S = ∅
      · subst hS; exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_mem_eq_sup' hne r
        have hrmax : ∀ j ∈ S, r j ≤ r i₀ := fun j hj => by
          rw [← hi₀max]; exact Finset.le_sup' r hj
        let S' : Finset (Fin N) :=
          S.filter fun j => Disjoint (TINT_DEF_00039_euclidBall (x j) (r j))
                                     (TINT_DEF_00039_euclidBall (x i₀) (r i₀))
        have hi₀_not_S' : i₀ ∉ S' := by
          simp only [S', Finset.mem_filter, not_and]
          intro _ hdisj
          have hmem : x i₀ ∈ TINT_DEF_00039_euclidBall (x i₀) (r i₀) := by
            show TINT_DEF_00039_euclidDist (x i₀) (x i₀) < r i₀
            rw [euclidDist_self]; exact hr i₀
          exact Set.disjoint_left.mp hdisj hmem hmem
        have hS'_sub : S' ⊂ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq => hi₀_not_S' (heq ▸ hi₀S)⟩
        have hS'_lt : S'.card < m := hcard ▸ Finset.card_lt_card hS'_sub
        obtain ⟨I', hI'sub, hI'disj, hI'cov⟩ := ih S'.card hS'_lt S' rfl
        refine ⟨insert i₀ I', Finset.insert_subset hi₀S (Finset.Subset.trans hI'sub (Finset.filter_subset _ S)),
          ?_, ?_⟩
        · intro i hi j hj hij
          simp only [Finset.mem_insert] at hi hj
          rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
          · exact (hij rfl).elim
          · exact ((Finset.mem_filter.mp (hI'sub hj')).2).symm
          · exact (Finset.mem_filter.mp (hI'sub hi')).2
          · exact hI'disj i hi' j hj' hij
        · intro j hj y hy
          by_cases hdisj : Disjoint (TINT_DEF_00039_euclidBall (x j) (r j))
                                    (TINT_DEF_00039_euclidBall (x i₀) (r i₀))
          · have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨hj, hdisj⟩
            have hmem := hI'cov j hjS' hy
            simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
            obtain ⟨i, hiI', hyi⟩ := hmem
            exact ⟨i, Finset.mem_insert_of_mem hiI', hyi⟩
          · obtain ⟨z, hzj, hzi₀⟩ := Set.not_disjoint_iff.mp hdisj
            simp only [Set.mem_iUnion, exists_prop]
            refine ⟨i₀, Finset.mem_insert_self i₀ I', ?_⟩
            show TINT_DEF_00039_euclidDist y (x i₀) < 3 * r i₀
            have h1 : TINT_DEF_00039_euclidDist y (x j) < r j := hy
            have h2 : TINT_DEF_00039_euclidDist (x j) z < r j := by rw [euclidDist_comm]; exact hzj
            have h3 : TINT_DEF_00039_euclidDist z (x i₀) < r i₀ := hzi₀
            have hrm : r j ≤ r i₀ := hrmax j hj
            linarith [euclidDist_triangle y (x j) (x i₀), euclidDist_triangle (x j) z (x i₀)]
  obtain ⟨I, _, hIdisj, hIcov⟩ := step Finset.univ
  refine ⟨I, hIdisj, fun y hy => ?_⟩
  simp only [Set.mem_iUnion] at hy
  obtain ⟨j, hj⟩ := hy
  exact hIcov j (Finset.mem_univ j) hj

/-! ### `TINT-THM-00049` — Cubrimiento numerable de Vitali (`5r`, sin elección) -/

/-- `TINT-THM-00049`: Toda familia indexada `(B(x_k, r_k))_{k ∈ ℕ}` de bolas abiertas en `ℝⁿ` con
radios uniformemente acotados `0 < r_k ≤ R` admite un subconjunto `J ⊆ ℕ` tal que `{B_j : j ∈ J}`
son disjuntas dos a dos y `⋃_k B_k ⊆ ⋃_{j ∈ J} 5 B_j`. -/
theorem TINT_THM_00049_vitali_countable_5r {n : ℕ}
    (x : ℕ → Fin n → ℝ) (r : ℕ → ℝ) (R : ℝ)
    (hr_pos : ∀ k : ℕ, 0 < r k) (hr_le : ∀ k : ℕ, r k ≤ R) :
    ∃ J : Set ℕ,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        Disjoint (TINT_DEF_00039_euclidBall (x i) (r i))
                 (TINT_DEF_00039_euclidBall (x j) (r j))) ∧
      (⋃ k : ℕ, TINT_DEF_00039_euclidBall (x k) (r k)) ⊆
        ⋃ j ∈ J, TINT_DEF_00039_dilateBall (x j) (r j) 5 := by
  classical
  have hR_pos : 0 < R := lt_of_lt_of_le (hr_pos 0) (hr_le 0)
  let B : ℕ → Set (Fin n → ℝ) := fun k => TINT_DEF_00039_euclidBall (x k) (r k)
  -- Capas diádicas `C m = { k | R / 2^(m+1) < r k ≤ R / 2^m }`
  let layer : ℕ → Set ℕ := fun m => { k : ℕ | R / (2 : ℝ) ^ (m + 1) < r k ∧ r k ≤ R / (2 : ℝ) ^ m }
  have hlayer_mem : ∀ k : ℕ, ∃ m : ℕ, k ∈ layer m := fun k => by
    have hex : ∃ m : ℕ, R / (2 : ℝ) ^ (m + 1) < r k := by
      obtain ⟨m, hm⟩ := exists_nat_gt (R / r k)
      refine ⟨m, ?_⟩
      have h2 : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
        have h : m < 2 ^ (m + 1) := lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
        exact_mod_cast h
      have h1 : R / r k < (2 : ℝ) ^ (m + 1) := lt_trans hm h2
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      exact (div_lt_iff₀ hpos).mpr (by
        have := (div_lt_iff₀ (hr_pos k)).mp h1; linarith)
    let m₀ := @Nat.find _ (Classical.decPred _) hex
    refine ⟨m₀, @Nat.find_spec _ (Classical.decPred _) hex, ?_⟩
    cases hm₀ : m₀ with
    | zero => simpa using hr_le k
    | succ m' =>
      have hnot := @Nat.find_min _ (Classical.decPred _) hex m' (by omega)
      exact le_of_not_gt hnot
  -- Paso recursivo dentro de una capa `m` dado el conjunto `U` ya elegido en capas `< m`
  let layerStep : Set ℕ → ℕ → (ℕ → Set ℕ × Set ℕ) := fun U m =>
    Nat.rec
      (∅, { k : ℕ | k ∈ layer m ∧ ∀ j ∈ U, Disjoint (B k) (B j) })
      (fun _ st =>
        if h : st.2.Nonempty then
          let k₀ := @Nat.find _ (Classical.decPred _) h
          (insert k₀ st.1, { k : ℕ | k ∈ st.2 ∧ Disjoint (B k) (B k₀) })
        else st)
  let seqU : ℕ → Set ℕ :=
    Nat.rec ∅ (fun m U => U ∪ ⋃ t : ℕ, (layerStep U m t).1)
  let Jm : ℕ → Set ℕ := fun m => ⋃ t : ℕ, (layerStep (seqU m) m t).1
  let J : Set ℕ := ⋃ m : ℕ, Jm m
  have hseqU_mono : Monotone seqU := monotone_nat_of_le_succ fun m => Set.subset_union_left
  have hJm_sub_layer : ∀ m, Jm m ⊆ layer m := fun m k hk => by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hk
    induction t with
    | zero => exact False.elim ht
    | succ t ih =>
      show k ∈ layer m
      dsimp only [layerStep] at ht
      split_ifs at ht with hne
      · rcases ht with rfl | ht'
        · have hmem : @Nat.find _ (Classical.decPred _) hne ∈ (layerStep (seqU m) m t).2 :=
            @Nat.find_spec _ (Classical.decPred _) hne
          have hA_sub : ∀ s, (layerStep (seqU m) m s).2 ⊆ layer m := fun s => by
            induction s with
            | zero => exact fun _ h => h.1
            | succ s ihs =>
              dsimp only [layerStep]; split_ifs with h'
              · exact fun _ h => ihs h.1
              · exact ihs
          exact hA_sub t hmem
        · exact ih ht'
      · exact ih ht
  have hA_sub_layer : ∀ m t, (layerStep (seqU m) m t).2 ⊆ layer m := fun m t => by
    induction t with
    | zero => exact fun _ h => h.1
    | succ t ih =>
      dsimp only [layerStep]; split_ifs with h'
      · exact fun _ h => ih h.1
      · exact ih
  have hA_disj_prev : ∀ m t, ∀ k ∈ (layerStep (seqU m) m t).2,
      ∀ j ∈ seqU m, Disjoint (B k) (B j) := fun m t => by
    induction t with
    | zero => exact fun _ h => h.2
    | succ t ih =>
      dsimp only [layerStep]; split_ifs with h'
      · exact fun k hk j hj => ih k hk.1 j hj
      · exact ih
  have hA_disj_J : ∀ m t, ∀ k ∈ (layerStep (seqU m) m t).2,
      ∀ j ∈ (layerStep (seqU m) m t).1, Disjoint (B k) (B j) := fun m t => by
    induction t with
    | zero => intro _ _ _ hj; exact False.elim hj
    | succ t ih =>
      dsimp only [layerStep]; split_ifs with h'
      · intro k hk j hj
        rcases hj with rfl | hj'
        · exact hk.2
        · exact ih k hk.1 j hj'
      · exact ih
  have hJ_self_disj_step : ∀ m t, ∀ i ∈ (layerStep (seqU m) m t).1,
      ∀ j ∈ (layerStep (seqU m) m t).1, i ≠ j → Disjoint (B i) (B j) := fun m t => by
    induction t with
    | zero => intro _ hi; exact False.elim hi
    | succ t ih =>
      dsimp only [layerStep]; split_ifs with h'
      · intro i hi j hj hij
        rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
        · exact (hij rfl).elim
        · exact hA_disj_J m t _ (@Nat.find_spec _ (Classical.decPred _) h') j hj'
        · exact (hA_disj_J m t _ (@Nat.find_spec _ (Classical.decPred _) h') i hi').symm
        · exact ih i hi' j hj' hij
      · exact ih
  have hstep1_mono : ∀ m, Monotone (fun t => (layerStep (seqU m) m t).1) := fun m =>
    monotone_nat_of_le_succ fun t => by
      dsimp only [layerStep]; split_ifs with h'
      · exact Set.subset_insert _ _
      · exact Set.Subset.refl _
  have hstep2_anti : ∀ m, Antitone (fun t => (layerStep (seqU m) m t).2) := fun m =>
    antitone_nat_of_succ_le fun t => by
      dsimp only [layerStep]; split_ifs with h'
      · exact fun _ h => h.1
      · exact Set.Subset.refl _
  have hseqU_eq_iUnion : ∀ m, seqU m = ⋃ s < m, Jm s := fun m => by
    induction m with
    | zero => simp [seqU]
    | succ m ih =>
      have hsucc : seqU (m + 1) = seqU m ∪ Jm m := rfl
      rw [hsucc, ih]
      ext k; constructor
      · rintro (hk | hk)
        · obtain ⟨s, hs, hks⟩ := Set.mem_iUnion₂.mp hk
          exact Set.mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, hks⟩
        · exact Set.mem_iUnion₂.mpr ⟨m, Nat.lt_succ_self m, hk⟩
      · intro hk
        obtain ⟨s, hs, hks⟩ := Set.mem_iUnion₂.mp hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, hlt, hks⟩)
        · exact Or.inr hks
  have hJ_disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j) := by
    intro i hi j hj hij
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hi
    obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hj
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · obtain ⟨t₂, ht₂⟩ := Set.mem_iUnion.mp hm₂
      have hmem_A : j ∈ (layerStep (seqU m₂) m₂ 0).2 := by
        -- Encontrar el paso exacto donde se insertó `j`
        have hex : ∃ s, j ∈ (layerStep (seqU m₂) m₂ s).1 := ⟨t₂, ht₂⟩
        let s₀ := @Nat.find _ (Classical.decPred _) hex
        have hs₀ : j ∈ (layerStep (seqU m₂) m₂ s₀).1 := @Nat.find_spec _ (Classical.decPred _) hex
        cases hs : s₀ with
        | zero => simp only [hs, layerStep] at hs₀; exact False.elim hs₀
        | succ s' =>
          have hnot := @Nat.find_min _ (Classical.decPred _) hex s' (by omega)
          simp only [hs, layerStep] at hs₀
          split_ifs at hs₀ with hne
          · rcases hs₀ with rfl | hprev
            · exact hstep2_anti m₂ (Nat.zero_le s') (@Nat.find_spec _ (Classical.decPred _) hne)
            · exact (hnot hprev).elim
          · exact (hnot hs₀).elim
      have hi_prev : i ∈ seqU m₂ := by
        rw [hseqU_eq_iUnion]; exact Set.mem_iUnion₂.mpr ⟨m₁, hlt, hm₁⟩
      exact (hA_disj_prev m₂ 0 j hmem_A i hi_prev).symm
    · obtain ⟨t₁, ht₁⟩ := Set.mem_iUnion.mp hm₁
      obtain ⟨t₂, ht₂⟩ := Set.mem_iUnion.mp hm₂
      exact hJ_self_disj_step m₁ (max t₁ t₂)
        i (hstep1_mono m₁ (le_max_left _ _) ht₁)
        j (hstep1_mono m₁ (le_max_right _ _) ht₂) hij
    · obtain ⟨t₁, ht₁⟩ := Set.mem_iUnion.mp hm₁
      have hmem_A : i ∈ (layerStep (seqU m₁) m₁ 0).2 := by
        have hex : ∃ s, i ∈ (layerStep (seqU m₁) m₁ s).1 := ⟨t₁, ht₁⟩
        let s₀ := @Nat.find _ (Classical.decPred _) hex
        have hs₀ : i ∈ (layerStep (seqU m₁) m₁ s₀).1 := @Nat.find_spec _ (Classical.decPred _) hex
        cases hs : s₀ with
        | zero => simp only [hs, layerStep] at hs₀; exact False.elim hs₀
        | succ s' =>
          have hnot := @Nat.find_min _ (Classical.decPred _) hex s' (by omega)
          simp only [hs, layerStep] at hs₀
          split_ifs at hs₀ with hne
          · rcases hs₀ with rfl | hprev
            · exact hstep2_anti m₁ (Nat.zero_le s') (@Nat.find_spec _ (Classical.decPred _) hne)
            · exact (hnot hprev).elim
          · exact (hnot hs₀).elim
      have hj_prev : j ∈ seqU m₁ := by
        rw [hseqU_eq_iUnion]; exact Set.mem_iUnion₂.mpr ⟨m₂, hgt, hm₂⟩
      exact hA_disj_prev m₁ 0 i hmem_A j hj_prev
  have hcov : (⋃ k : ℕ, B k) ⊆ ⋃ j ∈ J, TINT_DEF_00039_dilateBall (x j) (r j) 5 := by
    intro y hy
    obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hy
    obtain ⟨m, hkm⟩ := hlayer_mem k
    have htouch : ∃ j ∈ seqU (m + 1), ¬ Disjoint (B k) (B j) := by
      rcases Classical.em (∃ j ∈ seqU m, ¬ Disjoint (B k) (B j)) with ⟨j, hj, hnd⟩ | hprev
      · exact ⟨j, hseqU_mono (Nat.le_succ m) hj, hnd⟩
      · have hprev' : ∀ j ∈ seqU m, Disjoint (B k) (B j) := fun j hj =>
          of_not_not fun hnd => hprev ⟨j, hj, hnd⟩
        have hkA0 : k ∈ (layerStep (seqU m) m 0).2 := ⟨hkm, hprev'⟩
        have hnot_all : ¬ ∀ t, k ∈ (layerStep (seqU m) m t).2 := by
          intro hall
          let pick : ℕ → ℕ := fun t => @Nat.find _ (Classical.decPred _) ⟨k, hall t⟩
          have hpick_le : ∀ t, pick t ≤ k := fun t => Nat.find_min' ⟨k, hall t⟩ (hall t)
          have hpick_lt : ∀ t, pick t < pick (t + 1) := fun t => by
            have hne : (layerStep (seqU m) m t).2.Nonempty := ⟨k, hall t⟩
            have hp_not_succ : pick t ∉ (layerStep (seqU m) m (t + 1)).2 := by
              intro hm'
              dsimp only [layerStep] at hm'
              rw [dif_pos hne] at hm'
              have hself : x (pick t) ∈ B (pick t) := by
                show TINT_DEF_00039_euclidDist (x (pick t)) (x (pick t)) < r (pick t)
                rw [euclidDist_self]; exact hr_pos _
              exact Set.disjoint_left.mp hm'.2 hself hself
            have hne_s : (layerStep (seqU m) m (t + 1)).2.Nonempty := ⟨k, hall (t + 1)⟩
            have hlt_le : pick t ≤ pick (t + 1) :=
              Nat.find_min' hne (hstep2_anti m (Nat.le_succ t) (@Nat.find_spec _ (Classical.decPred _) hne_s))
            exact lt_of_le_of_ne hlt_le fun heq =>
              hp_not_succ (heq ▸ @Nat.find_spec _ (Classical.decPred _) hne_s)
          have hge_id : ∀ t, t ≤ pick t := fun t => by
            induction t with
            | zero => exact Nat.zero_le _
            | succ t ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hpick_lt t))
          have := lt_of_le_of_lt (hge_id (k + 1)) (Nat.lt_succ_of_le (hpick_le (k + 1)))
          omega
        push Not at hnot_all
        let t₀ := @Nat.find _ (Classical.decPred _) hnot_all
        have ht₀ : k ∉ (layerStep (seqU m) m t₀).2 := @Nat.find_spec _ (Classical.decPred _) hnot_all
        cases ht : t₀ with
        | zero => rw [ht] at ht₀; exact (ht₀ hkA0).elim
        | succ t' =>
          have hkt' : k ∈ (layerStep (seqU m) m t').2 :=
            of_not_not (@Nat.find_min _ (Classical.decPred _) hnot_all t' (by omega))
          have hne : (layerStep (seqU m) m t').2.Nonempty := ⟨k, hkt'⟩
          let j := @Nat.find _ (Classical.decPred _) hne
          have hnd : ¬ Disjoint (B k) (B j) := by
            intro hdisj; apply ht₀; rw [ht]
            dsimp only [layerStep]; rw [dif_pos hne]
            exact ⟨hkt', hdisj⟩
          have hj_Jm : j ∈ Jm m := Set.mem_iUnion.mpr ⟨t' + 1, by
            dsimp only [layerStep]; rw [dif_pos hne]; exact Or.inl rfl⟩
          exact ⟨j, Set.mem_union_right _ hj_Jm, hnd⟩
    obtain ⟨j, hjU, hnd⟩ := htouch
    have hjU' : j ∈ ⋃ s < m + 1, Jm s := hseqU_eq_iUnion (m + 1) ▸ hjU
    obtain ⟨s, hsm, hjs⟩ := Set.mem_iUnion₂.mp hjU'
    have hjJ : j ∈ J := Set.mem_iUnion.mpr ⟨s, hjs⟩
    have hj_layer : j ∈ layer s := hJm_sub_layer s hjs
    have hr_cmp : r k < 2 * r j := by
      have h1 : r k ≤ R / (2 : ℝ) ^ m := hkm.2
      have h2 : R / (2 : ℝ) ^ (s + 1) < r j := hj_layer.1
      have h2pos : R / (2 : ℝ) ^ m = 2 * (R / (2 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]; field_simp
      have hle2 : R / (2 : ℝ) ^ (m + 1) ≤ R / (2 : ℝ) ^ (s + 1) :=
        div_le_div_of_nonneg_left (le_of_lt hR_pos) (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.le_of_lt_succ hsm)))
      linarith
    obtain ⟨z, hzk, hzj⟩ := Set.not_disjoint_iff.mp hnd
    refine Set.mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩
    show TINT_DEF_00039_euclidDist y (x j) < 5 * r j
    have h1 : TINT_DEF_00039_euclidDist y (x k) < r k := hyk
    have h2 : TINT_DEF_00039_euclidDist (x k) z < r k := by rw [euclidDist_comm]; exact hzk
    have h3 : TINT_DEF_00039_euclidDist z (x j) < r j := hzj
    linarith [euclidDist_triangle y (x k) (x j), euclidDist_triangle (x k) z (x j)]
  exact ⟨J, hJ_disj, hcov⟩

/-! ### `TINT-COR-00015` — Versión para familias arbitrarias de radios acotados (`5r`, `AC_omega`) -/

/-- `TINT-COR-00015`: Toda familia no vacía arbitraria `ℱ` de bolas abiertas `(x, r)` en `ℝⁿ` con
radios uniformemente acotados `0 < r ≤ R` admite una subfamilia a lo sumo numerable disjunta dos
a dos cuyas dilataciones quíntuples cubren toda la unión. -/
theorem TINT_COR_00015_vitali_arbitrary_5r {n : ℕ}
    (ℱ : Set ((Fin n → ℝ) × ℝ)) (hne : ℱ.Nonempty) (R : ℝ)
    (hr_pos : ∀ p ∈ ℱ, 0 < p.2) (hr_le : ∀ p ∈ ℱ, p.2 ≤ R) :
    ∃ J : Set ℕ, ∃ sel : ℕ → (Fin n → ℝ) × ℝ,
      (∀ j ∈ J, sel j ∈ ℱ) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        Disjoint (TINT_DEF_00039_euclidBall (sel i).1 (sel i).2)
                 (TINT_DEF_00039_euclidBall (sel j).1 (sel j).2)) ∧
      (⋃ p ∈ ℱ, TINT_DEF_00039_euclidBall p.1 p.2) ⊆
        ⋃ j ∈ J, TINT_DEF_00039_dilateBall (sel j).1 (sel j).2 5 := by
  let U : Set (Fin n → ℝ) := ⋃ p ∈ ℱ, TINT_DEF_00039_euclidBall p.1 p.2
  have hrb := TINT_PRO_00043_ratBall_countable_basis n
  let Q₀ : Set (Set (Fin n → ℝ)) :=
    { Q ∈ TINT_PRO_00043_ratBalls n | ∃ p ∈ ℱ, Q ⊆ TINT_DEF_00039_euclidBall p.1 p.2 }
  have hQ₀_ne : Q₀.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hne
    have hp₀_mem : p₀.1 ∈ TINT_DEF_00039_euclidBall p₀.1 p₀.2 := by
      show TINT_DEF_00039_euclidDist p₀.1 p₀.1 < p₀.2
      rw [euclidDist_self]; exact hr_pos p₀ hp₀
    obtain ⟨Q, hQB, _, hQsub⟩ := hrb.2.2 _ (TINT_PRO_00043_euclidBall_open_and_borel p₀.1 p₀.2).1 p₀.1 hp₀_mem
    exact ⟨Q, hQB, p₀, hp₀, hQsub⟩
  have hQ₀_count : Q₀.Countable := hrb.1.mono fun _ h => h.1
  obtain ⟨enum, henum⟩ := hQ₀_count.exists_eq_range hQ₀_ne
  have hex_sel : ∀ k : ℕ, ∃ p ∈ ℱ, enum k ⊆ TINT_DEF_00039_euclidBall p.1 p.2 := fun k => by
    have hk : enum k ∈ Q₀ := henum ▸ ⟨k, rfl⟩
    exact hk.2
  choose sel hsel_mem hsel_sup using hex_sel
  obtain ⟨J, hJ_disj, hJ_cov⟩ := TINT_THM_00049_vitali_countable_5r
    (fun k => (sel k).1) (fun k => (sel k).2) R
    (fun k => hr_pos _ (hsel_mem k)) (fun k => hr_le _ (hsel_mem k))
  refine ⟨J, sel, fun j _ => hsel_mem j, hJ_disj, fun y hy => hJ_cov ?_⟩
  obtain ⟨p, hpℱ, hyp⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨Q, hQB, hyQ, hQp⟩ := hrb.2.2 _ (TINT_PRO_00043_euclidBall_open_and_borel p.1 p.2).1 y hyp
  have hQ_Q₀ : Q ∈ Q₀ := ⟨hQB, p, hpℱ, hQp⟩
  rw [henum] at hQ_Q₀
  obtain ⟨k, rfl⟩ := hQ_Q₀
  exact Set.mem_iUnion.mpr ⟨k, hsel_sup k hyQ⟩

/-! ### `TINT-PRO-00048` — Volumen exacto, duplicación y cota de Vitali (`AC_omega`) -/

/-- `TINT-PRO-00048`: Volumen `ω_n := λ_n(B(0, 1))` de la bola unitaria euclidiana en `ℝⁿ`. -/
noncomputable def TINT_PRO_00048_omegaN (n : ℕ) : ℝ :=
  (TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall (0 : Fin n → ℝ) 1)).toReal

private lemma openBox_measure_eq_vol {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00018_openBox a b) =
      ofReal (∏ i : Fin n, (b i - a i)) := by
  change TINT_PRO_00027_lebesgueOuter n (TINT_DEF_00018_openBox a b) = _
  exact (TINT_THM_00025_box_vol (n := n)).2.1 a b hab

private lemma scaleMat_det {n : ℕ} (c : ℝ) :
    TINT_DEF_00032_leibnizDet (fun i j : Fin n => if i = j then c else 0) = c ^ n := by
  unfold TINT_DEF_00032_leibnizDet
  rw [Finset.sum_eq_single (Equiv.refl (Fin n))]
  · have hinv : TINT_DEF_00032_permInversions (Equiv.refl (Fin n)) = 0 := by
      unfold TINT_DEF_00032_permInversions
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ h =>
        not_lt_of_ge (le_of_lt h.1) h.2)
    simp [TINT_DEF_00032_permSign, hinv]
  · intro σ _ hσ
    have hex : ∃ i : Fin n, σ i ≠ i := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨i, hi⟩ := hex
    have hprod0 : ∏ j : Fin n, (if j = σ j then c else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])
    simp [hprod0]
  · simp

private lemma id_isOrthogonal (n : ℕ) :
    TINT_DEF_00032_IsOrthogonalMat (TINT_DEF_00032_matId n) := by
  unfold TINT_DEF_00032_IsOrthogonalMat
  funext i j
  simp only [TINT_DEF_00032_matMul, TINT_DEF_00032_matTranspose, TINT_DEF_00032_matId]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki; simp [hki]
  · simp

private lemma finset_biUnion_mem {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X)
    {ι : Type*} (S : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ S, f i ∈ M.sets) :
    (⋃ i ∈ S, f i) ∈ M.sets := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using M.empty_mem
  | @insert a S ha ih =>
    rw [Finset.set_biUnion_insert]
    exact M.union_mem (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma nn_add_le_add_local {a b c d : TINT_DEF_00015_NNExtReal}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  cases a with
  | posInf =>
    cases b with
    | posInf => cases c <;> cases d <;> exact trivial
    | finite _ _ => exact False.elim h1
  | finite ra hra =>
    cases b with
    | posInf => cases c <;> cases d <;> exact trivial
    | finite rb hrb =>
      cases c with
      | posInf =>
        cases d with
        | posInf => exact trivial
        | finite _ _ => exact False.elim h2
      | finite rc hrc =>
        cases d with
        | posInf => exact trivial
        | finite rd hrd =>
          show ra + rc ≤ rb + rd
          exact _root_.add_le_add h1 h2

private lemma ofReal_mul_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal a * ofReal b = ofReal (a * b) := by
  rw [ofReal_of_nonneg ha, ofReal_of_nonneg hb, ofReal_of_nonneg (mul_nonneg ha hb)]
  rfl

private lemma measure_union_le {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M) {A B : Set X} (hA : A ∈ M.sets) (hB : B ∈ M.sets) :
    μ (A ∪ B) ≤ μ A + μ B := by
  have h1 : A ∪ B = A ∪ (B \ A) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ hxA hxBA => hxBA.2 hxA
  have hf : μ (A ∪ (B \ A)) = μ A + μ (B \ A) := by
    let s : ℕ → Set X := fun k => match k with | 0 => A | 1 => B \ A | _ + 2 => ∅
    have hsU : (⋃ k : ℕ, s k) = A ∪ (B \ A) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]; constructor
      · rintro ⟨k, hk⟩; match k with | 0 => exact Or.inl hk | 1 => exact Or.inr hk | _ + 2 => exact False.elim hk
      · rintro (h | h); exact ⟨0, h⟩; exact ⟨1, h⟩
    have hsM : ∀ k, s k ∈ M.sets := fun k => match k with
      | 0 => hA | 1 => M.sdiff_mem hB hA | _ + 2 => M.empty_mem
    have hsD : Pairwise fun i j => Disjoint (s i) (s j) := fun i j hij => by
      match i, j with
      | 0, 0 => exact (hij rfl).elim
      | 0, 1 => exact hdisj
      | 1, 0 => exact hdisj.symm
      | 1, 1 => exact (hij rfl).elim
      | _ + 2, _ => exact Set.empty_disjoint _
      | _, _ + 2 => exact Set.disjoint_empty _
    rw [← hsU, μ.iUnion_disjoint s hsM hsD]
    have hps_eq : ∀ N : ℕ, 1 ≤ N → TINT_DEF_00016_partialSum (fun k => μ (s k)) N = μ A + μ (B \ A) := by
      intro N hN
      have hsucc : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      obtain ⟨m, rfl⟩ := hsucc
      induction m with
      | zero => simp [TINT_DEF_00016_partialSum, Finset.sum_range_succ, s]
      | succ m ih =>
        unfold TINT_DEF_00016_partialSum at ih ⊢
        rw [Finset.sum_range_succ]
        have hz : μ (s (m + 2)) = 0 := μ.empty
        rw [hz, add_zero]
        exact ih (by omega)
    refine le_antisymm (nnSup_le ?_) ?_
    · rintro _ ⟨N, rfl⟩
      by_cases hN : N = 0
      · subst hN; simp [TINT_DEF_00016_partialSum, s]
        simpa [add_zero] using nn_add_le_add_local (le_refl (μ A)) (zero_le (μ (B \ A)))
      · rw [hps_eq N (by omega)]
    · rw [← hps_eq 1 le_rfl]; exact le_nnSup ⟨1, rfl⟩
  rw [h1, hf]
  exact nn_add_le_add_local le_rfl (TINT_PRO_00026_mono_and_sdiff μ (M.sdiff_mem hB hA) hB Set.sdiff_subset).2.1

/-- `TINT-PRO-00048` (Parte 1): Medibilidad de Lebesgue, cotas para `ω_n`, volumen exacto
`λ_n(B(x, r)) = ω_n r^n` y propiedad de duplicación `λ_n(B(x, c r)) = c^n λ_n(B(x, r))`. -/
theorem TINT_PRO_00048_ball_volume_and_doubling {n : ℕ} (hn : 1 ≤ n) :
    (∀ (x : Fin n → ℝ) (r : ℝ),
      TINT_DEF_00039_euclidBall x r ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
      TINT_DEF_00039_closedEuclidBall x r ∈ (TINT_DEF_00022_lebesgueSigma n).sets) ∧
    ((2 / Real.sqrt (n : ℝ)) ^ n ≤ TINT_PRO_00048_omegaN n ∧
      TINT_PRO_00048_omegaN n ≤ (2 : ℝ) ^ n ∧
      0 < TINT_PRO_00048_omegaN n) ∧
    (∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall x r) =
        ofReal (TINT_PRO_00048_omegaN n * r ^ n)) ∧
    (∀ (x : Fin n → ℝ) (r c : ℝ), 0 < r → 0 < c →
      TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_dilateBall x r c) =
        ofReal (c ^ n) * TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall x r)) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hmeas : ∀ (x : Fin n → ℝ) (r : ℝ),
      TINT_DEF_00039_euclidBall x r ∈ (TINT_DEF_00022_lebesgueSigma n).sets ∧
      TINT_DEF_00039_closedEuclidBall x r ∈ (TINT_DEF_00022_lebesgueSigma n).sets := fun x r => by
    have hb := TINT_PRO_00043_euclidBall_open_and_borel x r
    exact ⟨TINT_THM_00025_borel_subset_lebesgue n hb.2.1,
           TINT_THM_00025_borel_subset_lebesgue n hb.2.2.2⟩
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hincl := (TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.2.2.2 (0 : Fin n → ℝ) 1 zero_lt_one
  have hlo_box := openBox_measure_eq_vol
    (fun _ : Fin n => (0 : ℝ) - 1 / Real.sqrt (n : ℝ))
    (fun _ : Fin n => (0 : ℝ) + 1 / Real.sqrt (n : ℝ))
    (fun _ => by linarith [div_pos zero_lt_one hsqn_pos])
  have hhi_box := openBox_measure_eq_vol
    (fun _ : Fin n => (0 : ℝ) - 1)
    (fun _ : Fin n => (0 : ℝ) + 1)
    (fun _ => by linarith)
  have hlo_val : ∏ _i : Fin n, (((0 : ℝ) + 1 / Real.sqrt (n : ℝ)) - ((0 : ℝ) - 1 / Real.sqrt (n : ℝ))) =
      (2 / Real.sqrt (n : ℝ)) ^ n := by
    simp only [Finset.prod_const, Finset.card_fin]; congr 1; ring
  have hhi_val : ∏ _i : Fin n, (((0 : ℝ) + 1) - ((0 : ℝ) - 1)) = (2 : ℝ) ^ n := by
    simp only [Finset.prod_const, Finset.card_fin]; congr 1; ring
  have hlo_le : ofReal ((2 / Real.sqrt (n : ℝ)) ^ n) ≤ μ (TINT_DEF_00039_euclidBall 0 1) := by
    rw [← hlo_val, ← hlo_box]
    exact (TINT_PRO_00026_mono_and_sdiff μ
      (TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel
        ((TINT_THM_00023_open_basic n _ _ 0 1 ∅ ∅ ∅).2.2.2.2.2.1)))
      (hmeas 0 1).1 hincl.1).2.1
  have hhi_le : μ (TINT_DEF_00039_euclidBall 0 1) ≤ ofReal ((2 : ℝ) ^ n) := by
    rw [← hhi_val, ← hhi_box]
    exact (TINT_PRO_00026_mono_and_sdiff μ
      (hmeas 0 1).1
      (TINT_THM_00025_borel_subset_lebesgue n (TINT_DEF_00019_open_mem_borel
        ((TINT_THM_00023_open_basic n _ _ 0 1 ∅ ∅ ∅).2.2.2.2.2.1))) hincl.2).2.1
  have hfin_unit : μ (TINT_DEF_00039_euclidBall 0 1) < posInf :=
    lt_of_le_of_lt hhi_le (by rw [ofReal_of_nonneg (by positivity)]; trivial)
  have hω_eq : μ (TINT_DEF_00039_euclidBall 0 1) = ofReal (TINT_PRO_00048_omegaN n) := by
    obtain ⟨w, hw0, hweq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_unit
    have hweq' : TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall 0 1) = .finite w hw0 := hweq
    have hw_eq : TINT_PRO_00048_omegaN n = w := by unfold TINT_PRO_00048_omegaN; rw [hweq']; rfl
    rw [hw_eq, hweq, ofReal_of_nonneg hw0]
  have hω_bounds : (2 / Real.sqrt (n : ℝ)) ^ n ≤ TINT_PRO_00048_omegaN n ∧
      TINT_PRO_00048_omegaN n ≤ (2 : ℝ) ^ n ∧ 0 < TINT_PRO_00048_omegaN n := by
    have hω0 : 0 ≤ TINT_PRO_00048_omegaN n := by
      unfold TINT_PRO_00048_omegaN
      cases μ (TINT_DEF_00039_euclidBall 0 1) with
      | finite _ hr => exact hr
      | posInf => exact le_refl 0
    rw [hω_eq, ofReal_of_nonneg (by positivity), ofReal_of_nonneg hω0] at hlo_le
    rw [hω_eq, ofReal_of_nonneg hω0, ofReal_of_nonneg (by positivity)] at hhi_le
    exact ⟨hlo_le, hhi_le, lt_of_lt_of_le (by positivity) hlo_le⟩
  have hvol : ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      μ (TINT_DEF_00039_euclidBall x r) = ofReal (TINT_PRO_00048_omegaN n * r ^ n) := by
    intro x r hr
    let A : TINT_DEF_00032_MatrixRn n := fun i j => if i = j then r else 0
    have hscale_img : TINT_DEF_00032_matApply A '' TINT_DEF_00039_euclidBall 0 1 =
        TINT_DEF_00039_euclidBall 0 r := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        show TINT_DEF_00039_euclidNorm (fun i => TINT_DEF_00032_matApply A z i - 0) < r
        have hAz : (fun i => TINT_DEF_00032_matApply A z i - 0) = (fun i => r * z i) := by
          funext i; simp [TINT_DEF_00032_matApply, A]
        rw [hAz, (TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.1 r z, abs_of_pos hr]
        have hz' : TINT_DEF_00039_euclidNorm z < 1 := by
          simpa [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist] using hz
        nlinarith
      · intro hy
        refine ⟨fun i => r⁻¹ * y i, ?_, ?_⟩
        · show TINT_DEF_00039_euclidNorm (fun i => r⁻¹ * y i - 0) < 1
          have hsub : (fun i => r⁻¹ * y i - 0) = (fun i => r⁻¹ * y i) := by funext i; ring
          rw [hsub, (TINT_PRO_00043_euclidNorm_axioms_and_equiv (n := n)).2.2.1 r⁻¹ y,
              abs_of_pos (inv_pos.mpr hr)]
          have hy' : TINT_DEF_00039_euclidNorm y < r := by
            simpa [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist] using hy
          calc r⁻¹ * TINT_DEF_00039_euclidNorm y < r⁻¹ * r := mul_lt_mul_of_pos_left hy' (inv_pos.mpr hr)
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hr)
        · funext i; simp [TINT_DEF_00032_matApply, A, ne_of_gt hr]
    have htrans_img : (fun z i => TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) z i + x i) ''
        TINT_DEF_00039_euclidBall 0 r = TINT_DEF_00039_euclidBall x r := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        show TINT_DEF_00039_euclidNorm (fun i => (TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) z i + x i) - x i) < r
        have hsub : (fun i => (TINT_DEF_00032_matApply (TINT_DEF_00032_matId n) z i + x i) - x i) =
            (fun i => z i - 0) := by
          funext i; simp [TINT_DEF_00032_matApply, TINT_DEF_00032_matId]
        rw [hsub]; exact hz
      · intro hy
        refine ⟨fun i => y i - x i, ?_, ?_⟩
        · show TINT_DEF_00039_euclidNorm (fun i => (y i - x i) - 0) < r
          simpa [TINT_DEF_00039_euclidBall, TINT_DEF_00039_euclidDist] using hy
        · funext i; simp [TINT_DEF_00032_matApply, TINT_DEF_00032_matId]
    have ht := (TINT_COR_00012_orthogonal_isometry_invariance _ (id_isOrthogonal n) x).1 _ (hmeas 0 r).1
    have hs := (TINT_THM_00039_linear_measure A _ (hmeas 0 1).1).2
    rw [hscale_img, scaleMat_det r, abs_of_pos (pow_pos hr n), hω_eq] at hs
    rw [← htrans_img, ht.2, hs]
    rw [ofReal_mul_nn (pow_nonneg (le_of_lt hr) n) (le_of_lt hω_bounds.2.2)]
    exact congrArg ofReal (mul_comm (r ^ n) (TINT_PRO_00048_omegaN n))
  have hdup : ∀ (x : Fin n → ℝ) (r c : ℝ), 0 < r → 0 < c →
      μ (TINT_DEF_00039_dilateBall x r c) = ofReal (c ^ n) * μ (TINT_DEF_00039_euclidBall x r) := by
    intro x r c hr hc
    unfold TINT_DEF_00039_dilateBall
    rw [hvol x (c * r) (mul_pos hc hr), hvol x r hr]
    rw [ofReal_mul_nn (pow_nonneg (le_of_lt hc) n)
          (mul_nonneg (le_of_lt hω_bounds.2.2) (pow_nonneg (le_of_lt hr) n))]
    exact congrArg ofReal (by rw [mul_pow]; ring)
  exact ⟨hmeas, hω_bounds, hvol, hdup⟩

/-- `TINT-PRO-00048` (Parte 2): Cota de volumen de Vitali (`3r`) para `λ_n`. -/
theorem TINT_PRO_00048_vitali_finite_measure_bound {n N : ℕ} (hn : 1 ≤ n)
    (x : Fin N → Fin n → ℝ) (r : Fin N → ℝ) (hr : ∀ j : Fin N, 0 < r j) :
    ∃ I : Finset (Fin N),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (TINT_DEF_00039_euclidBall (x i) (r i))
                 (TINT_DEF_00039_euclidBall (x j) (r j))) ∧
      (⋃ j : Fin N, TINT_DEF_00039_euclidBall (x j) (r j)) ⊆
        (⋃ i ∈ I, TINT_DEF_00039_dilateBall (x i) (r i) 3) ∧
      TINT_DEF_00022_lebesgueMeasure n (⋃ j : Fin N, TINT_DEF_00039_euclidBall (x j) (r j)) ≤
        ofReal ((3 : ℝ) ^ n) *
          ∑ i ∈ I, TINT_DEF_00022_lebesgueMeasure n (TINT_DEF_00039_euclidBall (x i) (r i)) := by
  let μ := TINT_DEF_00022_lebesgueMeasure n
  have hb := TINT_PRO_00048_ball_volume_and_doubling hn
  obtain ⟨I, hIdisj, hIcov⟩ := TINT_LEM_00012_vitali_finite_3r x r hr
  refine ⟨I, hIdisj, hIcov, ?_⟩
  have hUm : (⋃ j : Fin N, TINT_DEF_00039_euclidBall (x j) (r j)) ∈
      (TINT_DEF_00022_lebesgueSigma n).sets := by
    have : (⋃ j : Fin N, TINT_DEF_00039_euclidBall (x j) (r j)) =
        ⋃ j ∈ (Finset.univ : Finset (Fin N)), TINT_DEF_00039_euclidBall (x j) (r j) := by simp
    rw [this]
    exact finset_biUnion_mem (TINT_DEF_00022_lebesgueSigma n) Finset.univ _ fun j _ => (hb.1 _ _).1
  have hCm : (⋃ i ∈ I, TINT_DEF_00039_dilateBall (x i) (r i) 3) ∈
      (TINT_DEF_00022_lebesgueSigma n).sets :=
    finset_biUnion_mem (TINT_DEF_00022_lebesgueSigma n) I _ fun i _ => (hb.1 _ _).1
  have hsubadd : ∀ S : Finset (Fin N),
      μ (⋃ i ∈ S, TINT_DEF_00039_dilateBall (x i) (r i) 3) ≤
        ∑ i ∈ S, μ (TINT_DEF_00039_dilateBall (x i) (r i) 3) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp [μ.empty]
    | @insert a S ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hSm : (⋃ i ∈ S, TINT_DEF_00039_dilateBall (x i) (r i) 3) ∈
          (TINT_DEF_00022_lebesgueSigma n).sets :=
        finset_biUnion_mem (TINT_DEF_00022_lebesgueSigma n) S _ fun i _ => (hb.1 _ _).1
      exact le_trans (measure_union_le μ (hb.1 _ _).1 hSm) (nn_add_le_add_local le_rfl ih)
  calc μ (⋃ j : Fin N, TINT_DEF_00039_euclidBall (x j) (r j))
      ≤ μ (⋃ i ∈ I, TINT_DEF_00039_dilateBall (x i) (r i) 3) :=
        (TINT_PRO_00026_mono_and_sdiff μ hUm hCm hIcov).2.1
    _ ≤ ∑ i ∈ I, μ (TINT_DEF_00039_dilateBall (x i) (r i) 3) := hsubadd I
    _ = ∑ i ∈ I, ofReal ((3 : ℝ) ^ n) * μ (TINT_DEF_00039_euclidBall (x i) (r i)) := by
        refine Finset.sum_congr rfl fun i _ => hb.2.2.2 (x i) (r i) 3 (hr i) (by norm_num)
    _ = ofReal ((3 : ℝ) ^ n) * ∑ i ∈ I, μ (TINT_DEF_00039_euclidBall (x i) (r i)) := by
        rw [Finset.mul_sum]

end TratadoIntegracion.Chapter9.VitaliCovering
