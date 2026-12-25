import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Capítulo 11, Sección 11.2 — Medidas con signo y descomposición de Hahn (1921)

Certificación en nivel `lean-structural` de los cuatro resultados de §11.2 de
`TINT-C11 v1.0.0` (100 % libre de elección plena y de elección dependiente,
y sin importar módulos de los Capítulos 9 o 10):

- `TINT-DEF-00047` (`choice-use: none`): Medidas con signo con valores en `(-∞, +∞]`,
  finitud, `σ`-finitud, conjuntos positivos, negativos y `ν`-nulos, y descomposición de Hahn.
- `TINT-PRO-00053` (`choice-use: none`): Aditividad finita, herencia de finitud,
  continuidad desde abajo y desde arriba, y estabilidad de conjuntos positivos, negativos y nulos.
- `TINT-LEM-00015` (`choice-use: AC_omega`, sin elección dependiente): Acotación inferior finita
  de toda medida con signo vía álgebra numerable generada con máscaras binarias y recursión
  determinista mediante `Nat.find`.
- `TINT-THM-00059` (`choice-use: AC_omega`, sin elección dependiente): Teorema de descomposición
  de Hahn (existencia por identidad modular y unicidad esencial).
-/

namespace TratadoIntegracion.Chapter11.SignedMeasuresHahn

open Function Filter
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory

/-! ### `TINT-DEF-00047` (§11.2.1): Medidas con signo y conceptos asociados -/

/-- `TINT-DEF-00047` (Parte 1): Medida con signo `ν : ℳ → (-∞, +∞]` con `σ`-aditividad
(MS2) libre de formas indeterminadas `∞ - ∞`. -/
structure TINT_DEF_00047_SignedMeasure {X : Type*} (M : TINT_DEF_00017_SigmaAlgebra X) where
  toFun : Set X → TINT_DEF_00015_ExtReal
  no_negInf : ∀ E ∈ M.sets, toFun E ≠ .negInf
  empty : toFun ∅ = .finite 0
  sigma_add :
    ∀ E : ℕ → Set X, (∀ n, E n ∈ M.sets) → Pairwise (Disjoint on E) →
      (∀ r : ℝ, toFun (⋃ n, E n) = .finite r →
        ∃ rn : ℕ → ℝ,
          (∀ n, toFun (E n) = .finite (rn n)) ∧
          Summable (fun n => |rn n|) ∧
          HasSum rn r) ∧
      (toFun (⋃ n, E n) = .posInf →
        (∃ n₀ : ℕ, toFun (E n₀) = .posInf) ∨
        (∃ rn : ℕ → ℝ,
          (∀ n, toFun (E n) = .finite (rn n)) ∧
          Summable (fun n => max (-rn n) 0) ∧
          ¬ Summable (fun n => max (rn n) 0)))

instance {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X} :
    CoeFun (TINT_DEF_00047_SignedMeasure M) (fun _ => Set X → TINT_DEF_00015_ExtReal) where
  coe ν := ν.toFun

/-- `TINT-DEF-00047` (Parte 2a): Medida con signo finita (`ν(E) ∈ ℝ` para todo `E ∈ ℳ`). -/
def TINT_DEF_00047_IsFiniteSigned {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) : Prop :=
  ∀ E ∈ M.sets, ∃ r : ℝ, ν E = .finite r

/-- `TINT-DEF-00047` (Parte 2b): Medida con signo `σ`-finita. -/
def TINT_DEF_00047_IsSigmaFiniteSigned {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) : Prop :=
  ∃ Xk : ℕ → Set X, (∀ k, Xk k ∈ M.sets) ∧ (⋃ k, Xk k) = Set.univ ∧
    ∀ k, ∃ r : ℝ, ν (Xk k) = .finite r

/-- `TINT-DEF-00047` (Parte 3a): Conjunto positivo hereditario para `ν`. -/
def TINT_DEF_00047_IsPositiveSet {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (A : Set X) : Prop :=
  A ∈ M.sets ∧ ∀ E ∈ M.sets, E ⊆ A → TINT_DEF_00015_ExtReal.finite 0 ≤ ν E

/-- `TINT-DEF-00047` (Parte 3b): Conjunto negativo hereditario para `ν`. -/
def TINT_DEF_00047_IsNegativeSet {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (A : Set X) : Prop :=
  A ∈ M.sets ∧ ∀ E ∈ M.sets, E ⊆ A → ν E ≤ TINT_DEF_00015_ExtReal.finite 0

/-- `TINT-DEF-00047` (Parte 3c): Conjunto `ν`-nulo hereditario. -/
def TINT_DEF_00047_IsSignedNullSet {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (A : Set X) : Prop :=
  A ∈ M.sets ∧ ∀ E ∈ M.sets, E ⊆ A → ν E = TINT_DEF_00015_ExtReal.finite 0

/-- `TINT-DEF-00047` (Parte 4): Descomposición de Hahn `(P, N)` de `X` para `ν`. -/
def TINT_DEF_00047_IsHahnDecomp {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) (P N : Set X) : Prop :=
  TINT_DEF_00047_IsPositiveSet ν P ∧
    TINT_DEF_00047_IsNegativeSet ν N ∧
    Disjoint P N ∧
    P ∪ N = Set.univ

/-! ### Lemas auxiliares sobre valores en `(-∞, +∞]` -/

lemma signed_eq_finite_or_posInf {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) {E : Set X} (hE : E ∈ M.sets) :
    (∃ r : ℝ, ν E = .finite r) ∨ ν E = .posInf := by
  have hne := ν.no_negInf E hE
  cases h : ν E with
  | negInf => exact False.elim (hne h)
  | finite r => exact Or.inl ⟨r, rfl⟩
  | posInf => exact Or.inr rfl

lemma not_summable_pos_tendsto_atTop {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hns : ¬ Summable a) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ => ha _) ?_
  intro b
  by_contra h
  push Not at h
  exact hns (summable_of_sum_range_le ha fun N => le_of_lt (h N))

private lemma hasSum_of_vanish {a : ℕ → ℝ} {m : ℕ} (hm : ∀ n, m ≤ n → a n = 0) :
    HasSum a (∑ n ∈ Finset.range m, a n) := by
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [Finset.mem_range, not_lt] at hn; exact hm n hn

/-! ### `TINT-PRO-00053` (§11.2.2): Propiedades estructurales de medidas con signo -/

/-- `TINT-PRO-00053` (Parte 1a): Aditividad finita para familias disjuntas `Fin m`. -/
lemma signed_fin_additivity {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) {m : ℕ} (E : Fin m → Set X)
    (hE : ∀ i, E i ∈ M.sets) (hdisj : Pairwise (Disjoint on E)) :
    ((∃ ri : Fin m → ℝ, (∀ i, ν (E i) = .finite (ri i)) ∧
        ν (⋃ i : Fin m, E i) = .finite (∑ i : Fin m, ri i)) ∨
     ((∃ i : Fin m, ν (E i) = .posInf) ∧ ν (⋃ i : Fin m, E i) = .posInf)) := by
  let f : ℕ → Set X := fun n => if h : n < m then E ⟨n, h⟩ else ∅
  have hf_mem : ∀ n, f n ∈ M.sets := fun n => by
    dsimp only [f]; split_ifs with h
    · exact hE ⟨n, h⟩
    · exact M.empty_mem
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    dsimp only [Function.onFun, f]
    split_ifs with hi hj hj
    · exact hdisj (fun h => hij (by simpa using congrArg Fin.val h))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hU : (⋃ i : Fin m, E i) = ⋃ n : ℕ, f n := by
    ext x; simp only [Set.mem_iUnion, f]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, by rw [dif_pos i.isLt]; exact hi⟩
    · rintro ⟨n, hn⟩
      by_cases h : n < m
      · rw [dif_pos h] at hn; exact ⟨⟨n, h⟩, hn⟩
      · rw [dif_neg h] at hn; exact False.elim hn
  have hU_mem : (⋃ n, f n) ∈ M.sets := M.iUnion_mem f hf_mem
  rcases signed_eq_finite_or_posInf ν hU_mem with ⟨r, hr⟩ | hinf
  · obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add f hf_mem hf_disj).1 r hr
    have hvan : ∀ n, m ≤ n → rn n = 0 := fun n hn => by
      have h0 : ν (f n) = .finite 0 := by dsimp only [f]; rw [dif_neg (by omega)]; exact ν.empty
      rw [hrn n] at h0; exact TINT_DEF_00015_ExtReal.finite.inj h0
    have hsum' := hasSum_of_vanish hvan
    have hreq : r = ∑ n ∈ Finset.range m, rn n := hsum.unique hsum'
    left
    refine ⟨fun i => rn i.val, fun i => ?_, ?_⟩
    · have := hrn i.val; dsimp only [f] at this; rw [dif_pos i.isLt] at this; exact this
    · rw [hU, hr, hreq, Fin.sum_univ_eq_sum_range]
  · rcases (ν.sigma_add f hf_mem hf_disj).2 hinf with ⟨n₀, hn₀⟩ | ⟨rn, hrn, _, hns⟩
    · have hlt : n₀ < m := by
        by_contra hge; push Not at hge
        have : ν (f n₀) = .finite 0 := by dsimp only [f]; rw [dif_neg (by omega)]; exact ν.empty
        rw [hn₀] at this; cases this
      right
      refine ⟨⟨⟨n₀, hlt⟩, ?_⟩, by rw [hU, hinf]⟩
      dsimp only [f] at hn₀; rw [dif_pos hlt] at hn₀; exact hn₀
    · exfalso
      apply hns
      refine summable_of_ne_finset_zero (s := Finset.range m) fun n hn => ?_
      have hge : m ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      have h0 : ν (f n) = .finite 0 := by dsimp only [f]; rw [dif_neg (by omega)]; exact ν.empty
      rw [hrn n] at h0
      have : rn n = 0 := TINT_DEF_00015_ExtReal.finite.inj h0
      simp [this]

/-- Aditividad binaria para conjuntos medibles disjuntos. -/
lemma signed_union_disjoint {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) {A B : Set X}
    (hA : A ∈ M.sets) (hB : B ∈ M.sets) (hdisj : Disjoint A B) :
    (∃ rA rB : ℝ, ν A = .finite rA ∧ ν B = .finite rB ∧ ν (A ∪ B) = .finite (rA + rB)) ∨
    ((ν A = .posInf ∨ ν B = .posInf) ∧ ν (A ∪ B) = .posInf) := by
  let E : Fin 2 → Set X := ![A, B]
  have hE : ∀ i : Fin 2, E i ∈ M.sets := by intro i; fin_cases i <;> assumption
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hij rfl)
  have hU : A ∪ B = ⋃ i : Fin 2, E i := by ext x; simp [E, Fin.exists_fin_two]
  rcases signed_fin_additivity ν E hE hd with ⟨ri, hri, hsum⟩ | ⟨⟨i, hi⟩, hinf⟩
  · left
    refine ⟨ri 0, ri 1, hri 0, hri 1, ?_⟩
    rw [hU, hsum, Fin.sum_univ_two]
  · right
    refine ⟨?_, by rw [hU, hinf]⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi

/-- Aditividad binaria cuando ambos conjuntos tienen medida finita. -/
lemma signed_union_disjoint_finite {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) {A B : Set X}
    (hA : A ∈ M.sets) (hB : B ∈ M.sets) (hdisj : Disjoint A B)
    {rA rB : ℝ} (hrA : ν A = .finite rA) (hrB : ν B = .finite rB) :
    ν (A ∪ B) = .finite (rA + rB) := by
  rcases signed_union_disjoint ν hA hB hdisj with ⟨a, b, ha, hb, hab⟩ | ⟨hinf, _⟩
  · rw [hrA] at ha; rw [hrB] at hb
    rw [hab, TINT_DEF_00015_ExtReal.finite.inj ha, TINT_DEF_00015_ExtReal.finite.inj hb]
  · rcases hinf with h | h <;> simp [hrA, hrB] at h

/-- `TINT-PRO-00053` (Parte 1): Aditividad finita, herencia de finitud y propagación de `+∞`. -/
theorem TINT_PRO_00053_fin_additivity_and_finite_heredity {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (ν : TINT_DEF_00047_SignedMeasure M) :
    (∀ {m : ℕ} (E : Fin m → Set X), (∀ i, E i ∈ M.sets) → Pairwise (Disjoint on E) →
      (∃ ri : Fin m → ℝ, (∀ i, ν (E i) = .finite (ri i)) ∧
        ν (⋃ i : Fin m, E i) = .finite (∑ i : Fin m, ri i)) ∨
      ((∃ i : Fin m, ν (E i) = .posInf) ∧ ν (⋃ i : Fin m, E i) = .posInf)) ∧
    (∀ {E F : Set X}, E ∈ M.sets → F ∈ M.sets → E ⊆ F →
      ∀ r : ℝ, ν F = .finite r →
        ∃ rE : ℝ, ν E = .finite rE ∧ ν (F \ E) = .finite (r - rE)) ∧
    (∀ {E F : Set X}, E ∈ M.sets → F ∈ M.sets → E ⊆ F →
      ν E = .posInf → ν F = .posInf) := by
  refine ⟨fun E hE hd => signed_fin_additivity ν E hE hd, ?_, ?_⟩
  · intro E F hE hF hEF r hr
    have hU : F = E ∪ (F \ E) := (Set.union_sdiff_cancel hEF).symm
    rcases signed_union_disjoint ν hE (M.sdiff_mem hF hE) disjoint_sdiff_self_right with
      ⟨rE, rD, hEeq, hDeq, hsum⟩ | ⟨_, hinf⟩
    · rw [← hU, hr] at hsum
      have heq : r = rE + rD := TINT_DEF_00015_ExtReal.finite.inj hsum
      refine ⟨rE, hEeq, ?_⟩
      rw [hDeq]; congr 1; linarith
    · rw [← hU, hr] at hinf; cases hinf
  · intro E F hE hF hEF hEinf
    have hU : F = E ∪ (F \ E) := (Set.union_sdiff_cancel hEF).symm
    rcases signed_union_disjoint ν hE (M.sdiff_mem hF hE) disjoint_sdiff_self_right with
      ⟨_, _, hEeq, _, _⟩ | ⟨_, hinf⟩
    · rw [hEinf] at hEeq; cases hEeq
    · rw [hU]; exact hinf

/-- `TINT-PRO-00053` (Parte 2): Continuidad desde abajo en `(-∞, +∞]` y desde arriba
bajo finitud de `ν (E 0)`. -/
theorem TINT_PRO_00053_continuity_below_and_above {X : Type*}
    {M : TINT_DEF_00017_SigmaAlgebra X} (ν : TINT_DEF_00047_SignedMeasure M) :
    (∀ (E : ℕ → Set X), (∀ n, E n ∈ M.sets) → Monotone E →
      (∃ r0 : ℕ, ν (E r0) = .posInf ∧ (∀ n ≥ r0, ν (E n) = .posInf) ∧
        ν (⋃ n, E n) = .posInf) ∨
      (∃ rn : ℕ → ℝ, (∀ n, ν (E n) = .finite (rn n)) ∧
        ((∃ r : ℝ, ν (⋃ n, E n) = .finite r ∧ Tendsto rn atTop (nhds r)) ∨
         (ν (⋃ n, E n) = .posInf ∧ Tendsto rn atTop atTop)))) ∧
    (∀ (E : ℕ → Set X), (∀ n, E n ∈ M.sets) → Antitone E →
      ∀ r0 : ℝ, ν (E 0) = .finite r0 →
        ∃ (rn : ℕ → ℝ) (r : ℝ),
          (∀ n, ν (E n) = .finite (rn n)) ∧
          ν (⋂ n, E n) = .finite r ∧
          Tendsto rn atTop (nhds r)) := by
  obtain ⟨_, hher, hprop⟩ := TINT_PRO_00053_fin_additivity_and_finite_heredity ν
  have hbelow : ∀ (E : ℕ → Set X), (∀ n, E n ∈ M.sets) → Monotone E →
      (∃ r0 : ℕ, ν (E r0) = .posInf ∧ (∀ n ≥ r0, ν (E n) = .posInf) ∧
        ν (⋃ n, E n) = .posInf) ∨
      (∃ rn : ℕ → ℝ, (∀ n, ν (E n) = .finite (rn n)) ∧
        ((∃ r : ℝ, ν (⋃ n, E n) = .finite r ∧ Tendsto rn atTop (nhds r)) ∨
         (ν (⋃ n, E n) = .posInf ∧ Tendsto rn atTop atTop))) := by
    intro E hE hmono
    by_cases hex : ∃ n₀, ν (E n₀) = .posInf
    · obtain ⟨n₀, hn₀⟩ := hex
      left
      refine ⟨n₀, hn₀, fun n hn => hprop (hE n₀) (hE n) (hmono hn) hn₀, ?_⟩
      exact hprop (hE n₀) (M.iUnion_mem E hE) (Set.subset_iUnion E n₀) hn₀
    · push Not at hex
      right
      have hfin : ∀ n, ∃ r : ℝ, ν (E n) = .finite r := fun n =>
        (signed_eq_finite_or_posInf ν (hE n)).resolve_right (hex n)
      choose rn hrn using hfin
      refine ⟨rn, hrn, ?_⟩
      let D : ℕ → Set X := disjointify E
      have hD_mem : ∀ n, D n ∈ M.sets := disjointify_mem hE
      have hD_disj : Pairwise (Disjoint on D) := disjointify_pairwise E
      have hUD : (⋃ n, D n) = ⋃ n, E n := iUnion_disjointify E
      have hD_fin : ∀ n, ∃ d : ℝ, ν (D n) = .finite d := fun n => by
        obtain ⟨d, hd, _⟩ := hher (hD_mem n) (hE n) (disjointify_subset E n) (rn n) (hrn n)
        exact ⟨d, hd⟩
      choose dn hdn using hD_fin
      have hpart : ∀ n, ∑ k ∈ Finset.range (n + 1), dn k = rn n := by
        intro n
        induction n with
        | zero =>
          simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
          have h0 : D 0 = E 0 := rfl
          have := hdn 0; rw [h0, hrn 0] at this
          exact (TINT_DEF_00015_ExtReal.finite.inj this).symm
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hU : E (n + 1) = E n ∪ D (n + 1) := by
            ext x; simp only [Set.mem_union, D, disjointify]
            constructor
            · intro hx; by_cases h : x ∈ E n
              · exact Or.inl h
              · exact Or.inr ⟨hx, by
                  intro hm; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
                  obtain ⟨hjl, hxj⟩ := Set.mem_iUnion.mp hj
                  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjl)
                  exact h (hmono hle hxj)⟩
            · rintro (h | ⟨h, _⟩)
              · exact hmono (Nat.le_succ n) h
              · exact h
          have hd_disj : Disjoint (E n) (D (n + 1)) := by
            rw [Set.disjoint_left]; intro x hxE hxD
            apply hxD.2
            exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hxE⟩
          have heq := signed_union_disjoint_finite ν (hE n) (hD_mem (n + 1)) hd_disj (hrn n) (hdn (n + 1))
          rw [← hU, hrn (n + 1)] at heq
          exact (TINT_DEF_00015_ExtReal.finite.inj heq).symm
      rcases signed_eq_finite_or_posInf ν (M.iUnion_mem E hE) with ⟨r, hr⟩ | hinf
      · left
        obtain ⟨dn', hdn', _, hsum⟩ := (ν.sigma_add D hD_mem hD_disj).1 r (by rw [hUD, hr])
        have hdeq : dn' = dn := funext fun k => by
          have := hdn' k; rw [hdn k] at this; exact (TINT_DEF_00015_ExtReal.finite.inj this).symm
        rw [hdeq] at hsum
        refine ⟨r, hr, ?_⟩
        have ht := hsum.tendsto_sum_nat
        have ht' : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), dn k) atTop (nhds r) :=
          ht.comp (tendsto_add_atTop_nat 1)
        exact ht'.congr hpart
      · right
        refine ⟨hinf, ?_⟩
        rcases (ν.sigma_add D hD_mem hD_disj).2 (by rw [hUD, hinf]) with ⟨n₀, hn₀⟩ | ⟨dn', hdn', hneg_s, hpos_ns⟩
        · rw [hdn n₀] at hn₀; cases hn₀
        · have hdeq : dn' = dn := funext fun k => by
            have := hdn' k; rw [hdn k] at this; exact (TINT_DEF_00015_ExtReal.finite.inj this).symm
          rw [hdeq] at hneg_s hpos_ns
          let Sneg : ℝ := ∑' k : ℕ, max (-dn k) 0
          have hpos_top : Tendsto (fun N => ∑ k ∈ Finset.range N, max (dn k) 0) atTop atTop :=
            not_summable_pos_tendsto_atTop (fun _ => le_max_right _ _) hpos_ns
          have hpos_top' : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), max (dn k) 0) atTop atTop :=
            hpos_top.comp (tendsto_add_atTop_nat 1)
          have hlb : ∀ n, (∑ k ∈ Finset.range (n + 1), max (dn k) 0) - Sneg ≤ rn n := by
            intro n
            have hdecomp : ∀ k, dn k = max (dn k) 0 - max (-dn k) 0 := fun k => by
              rcases le_or_gt 0 (dn k) with h | h
              · simp [max_eq_left h, max_eq_right (by linarith : -dn k ≤ 0)]
              · simp [max_eq_right (le_of_lt h), max_eq_left (by linarith : 0 ≤ -dn k)]
            have hsum_eq : rn n = (∑ k ∈ Finset.range (n + 1), max (dn k) 0) -
                ∑ k ∈ Finset.range (n + 1), max (-dn k) 0 := by
              rw [← hpart n, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => hdecomp k
            have hneg_le : ∑ k ∈ Finset.range (n + 1), max (-dn k) 0 ≤ Sneg :=
              hneg_s.sum_le_tsum (Finset.range (n + 1)) fun _ _ => le_max_right _ _
            linarith
          exact tendsto_atTop_mono hlb (hpos_top'.atTop_add tendsto_const_nhds)
  refine ⟨hbelow, ?_⟩
  intro E hE hanti r0 hr0
  have hfin : ∀ n, ∃ r : ℝ, ν (E n) = .finite r := fun n =>
    let ⟨r, hr, _⟩ := hher (hE n) (hE 0) (hanti (Nat.zero_le n)) r0 hr0
    ⟨r, hr⟩
  choose rn hrn using hfin
  have hI_mem : (⋂ n, E n) ∈ M.sets := M.iInter_mem E hE
  obtain ⟨r, hr, hdiff_I⟩ := hher hI_mem (hE 0) (Set.iInter_subset E 0) r0 hr0
  let F : ℕ → Set X := fun n => E 0 \ E n
  have hF_mem : ∀ n, F n ∈ M.sets := fun n => M.sdiff_mem (hE 0) (hE n)
  have hF_mono : Monotone F := fun m n hmn x hx => ⟨hx.1, fun hxn => hx.2 (hanti hmn hxn)⟩
  have hUF : (⋃ n, F n) = E 0 \ ⋂ n, E n := by
    ext x; simp [F, Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter]
  have hF_val : ∀ n, ν (F n) = .finite (r0 - rn n) := fun n => by
    obtain ⟨rE, hrE, hD⟩ := hher (hE n) (hE 0) (hanti (Nat.zero_le n)) r0 hr0
    rw [hrn n] at hrE
    rw [hD, TINT_DEF_00015_ExtReal.finite.inj hrE]
  refine ⟨rn, r, hrn, hr, ?_⟩
  rcases hbelow F hF_mem hF_mono with ⟨n₀, hn₀, _, _⟩ | ⟨fn, hfn, hlim⟩
  · rw [hF_val n₀] at hn₀; cases hn₀
  · have hfeq : fn = fun n => r0 - rn n := funext fun n => by
      have := hfn n; rw [hF_val n] at this; exact (TINT_DEF_00015_ExtReal.finite.inj this).symm
    rw [hfeq] at hlim
    rcases hlim with ⟨L, hL, ht⟩ | ⟨hinf, _⟩
    · rw [hUF, hdiff_I] at hL
      have hLeq : r0 - r = L := TINT_DEF_00015_ExtReal.finite.inj hL
      have hsub : Tendsto (fun n => r0 - (r0 - rn n)) atTop (nhds (r0 - L)) :=
        tendsto_const_nhds.sub ht
      have hfun : (fun n => r0 - (r0 - rn n)) = rn := funext fun n => by ring
      have hval : r0 - L = r := by linarith
      rwa [hfun, hval] at hsub
    · rw [hUF, hdiff_I] at hinf; cases hinf

/-- `TINT-PRO-00053` (Parte 3): Estabilidad de conjuntos positivos, negativos y `ν`-nulos. -/
theorem TINT_PRO_00053_pos_neg_null_stability {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) :
    (∀ {A B : Set X}, B ∈ M.sets → B ⊆ A →
      (TINT_DEF_00047_IsPositiveSet ν A → TINT_DEF_00047_IsPositiveSet ν B) ∧
      (TINT_DEF_00047_IsNegativeSet ν A → TINT_DEF_00047_IsNegativeSet ν B) ∧
      (TINT_DEF_00047_IsSignedNullSet ν A → TINT_DEF_00047_IsSignedNullSet ν B)) ∧
    (∀ (A : ℕ → Set X),
      ((∀ n, TINT_DEF_00047_IsPositiveSet ν (A n)) → TINT_DEF_00047_IsPositiveSet ν (⋃ n, A n)) ∧
      ((∀ n, TINT_DEF_00047_IsNegativeSet ν (A n)) → TINT_DEF_00047_IsNegativeSet ν (⋃ n, A n)) ∧
      ((∀ n, TINT_DEF_00047_IsSignedNullSet ν (A n)) → TINT_DEF_00047_IsSignedNullSet ν (⋃ n, A n))) ∧
    (∀ {N : Set X}, TINT_DEF_00047_IsNegativeSet ν N →
      ∃ r : ℝ, r ≤ 0 ∧ ν N = .finite r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hB hBA
    exact ⟨fun h => ⟨hB, fun E hE hEB => h.2 E hE (hEB.trans hBA)⟩,
           fun h => ⟨hB, fun E hE hEB => h.2 E hE (hEB.trans hBA)⟩,
           fun h => ⟨hB, fun E hE hEB => h.2 E hE (hEB.trans hBA)⟩⟩
  · intro A
    have hpos : (∀ n, TINT_DEF_00047_IsPositiveSet ν (A n)) →
        TINT_DEF_00047_IsPositiveSet ν (⋃ n, A n) := by
      intro hA
      have hAmem : ∀ n, A n ∈ M.sets := fun n => (hA n).1
      refine ⟨M.iUnion_mem A hAmem, fun E hE hEU => ?_⟩
      let D : ℕ → Set X := fun n => E ∩ disjointify A n
      have hD_mem : ∀ n, D n ∈ M.sets := fun n => M.inter_mem hE (disjointify_mem hAmem n)
      have hD_disj : Pairwise (Disjoint on D) := fun i j hij =>
        (disjointify_pairwise A hij).mono Set.inter_subset_right Set.inter_subset_right
      have hUD : (⋃ n, D n) = E := by
        rw [← Set.inter_iUnion, iUnion_disjointify, Set.inter_eq_left.mpr hEU]
      have hD_nn : ∀ n, TINT_DEF_00015_ExtReal.finite 0 ≤ ν (D n) := fun n =>
        (hA n).2 (D n) (hD_mem n) (Set.inter_subset_right.trans (disjointify_subset A n))
      rcases signed_eq_finite_or_posInf ν hE with ⟨r, hr⟩ | hinf
      · obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add D hD_mem hD_disj).1 r (by rw [hUD, hr])
        rw [hr]
        exact hsum.nonneg fun n => by
          have := hD_nn n; rw [hrn n] at this; exact this
      · rw [hinf]; trivial
    have hneg : (∀ n, TINT_DEF_00047_IsNegativeSet ν (A n)) →
        TINT_DEF_00047_IsNegativeSet ν (⋃ n, A n) := by
      intro hA
      have hAmem : ∀ n, A n ∈ M.sets := fun n => (hA n).1
      refine ⟨M.iUnion_mem A hAmem, fun E hE hEU => ?_⟩
      let D : ℕ → Set X := fun n => E ∩ disjointify A n
      have hD_mem : ∀ n, D n ∈ M.sets := fun n => M.inter_mem hE (disjointify_mem hAmem n)
      have hD_disj : Pairwise (Disjoint on D) := fun i j hij =>
        (disjointify_pairwise A hij).mono Set.inter_subset_right Set.inter_subset_right
      have hUD : (⋃ n, D n) = E := by
        rw [← Set.inter_iUnion, iUnion_disjointify, Set.inter_eq_left.mpr hEU]
      have hD_np : ∀ n, ν (D n) ≤ TINT_DEF_00015_ExtReal.finite 0 := fun n =>
        (hA n).2 (D n) (hD_mem n) (Set.inter_subset_right.trans (disjointify_subset A n))
      rcases signed_eq_finite_or_posInf ν hE with ⟨r, hr⟩ | hinf
      · obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add D hD_mem hD_disj).1 r (by rw [hUD, hr])
        rw [hr]
        have hle0 : ∀ n, rn n ≤ 0 := fun n => by
          have := hD_np n; rw [hrn n] at this; exact this
        have h0 : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
        show r ≤ 0
        exact hasSum_le hle0 hsum h0
      · exfalso
        rcases (ν.sigma_add D hD_mem hD_disj).2 (by rw [hUD, hinf]) with ⟨n₀, hn₀⟩ | ⟨rn, hrn, _, hns⟩
        · have := hD_np n₀; rw [hn₀] at this; exact this
        · apply hns
          refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
          have hle0 : rn n ≤ 0 := by have := hD_np n; rw [hrn n] at this; exact this
          exact max_eq_right hle0
    refine ⟨hpos, hneg, fun hA => ?_⟩
    have hp := hpos fun n => ⟨(hA n).1, fun E hE hEA => by rw [(hA n).2 E hE hEA]⟩
    have hn := hneg fun n => ⟨(hA n).1, fun E hE hEA => by rw [(hA n).2 E hE hEA]⟩
    refine ⟨hp.1, fun E hE hEU => ?_⟩
    exact le_antisymm (hn.2 E hE hEU) (hp.2 E hE hEU)
  · intro N hN
    have hle := hN.2 N hN.1 Set.Subset.rfl
    rcases signed_eq_finite_or_posInf ν hN.1 with ⟨r, hr⟩ | hinf
    · rw [hr] at hle; exact ⟨r, hle, hr⟩
    · rw [hinf] at hle; exact False.elim hle

/-! ### Álgebra numerable explícita vía máscaras binarias (sin elección dependiente) -/

private def atomOf {X : Type*} (A : ℕ → Set X) (N m : ℕ) : Set X :=
  ⋂ r : Fin N, if m.testBit r.val then A r.val else (A r.val)ᶜ

private def unionOfMask {X : Type*} (A : ℕ → Set X) (N mask : ℕ) : Set X :=
  ⋃ m ∈ (Finset.range (2 ^ N)).filter (fun m => mask.testBit m), atomOf A N m

private def InAlgN {X : Type*} (A : ℕ → Set X) (N : ℕ) (E : Set X) : Prop :=
  ∃ mask : ℕ, E = unionOfMask A N mask

private def InAlg {X : Type*} (A : ℕ → Set X) (E : Set X) : Prop :=
  ∃ N : ℕ, InAlgN A N E

private lemma atomOf_mem {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (A : ℕ → Set X) (hA : ∀ n, A n ∈ M.sets) (N m : ℕ) :
    atomOf A N m ∈ M.sets := by
  unfold atomOf
  have heq : (⋂ r : Fin N, if m.testBit r.val then A r.val else (A r.val)ᶜ) =
      ⋂ n : ℕ, if h : n < N then (if m.testBit n then A n else (A n)ᶜ) else Set.univ := by
    ext x; simp only [Set.mem_iInter]
    constructor
    · intro hx n; split_ifs with hn hbit
      · have := hx ⟨n, hn⟩; simpa [hbit] using this
      · have := hx ⟨n, hn⟩; simpa [hbit] using this
      · trivial
    · intro hx r; have := hx r.val; rw [dif_pos r.isLt] at this; exact this
  rw [heq]
  refine M.iInter_mem _ fun n => ?_
  split_ifs with h1 h2
  · exact hA n
  · exact M.compl_mem (hA n)
  · exact M.univ_mem

private lemma unionOfMask_mem {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (A : ℕ → Set X) (hA : ∀ n, A n ∈ M.sets) (N mask : ℕ) :
    unionOfMask A N mask ∈ M.sets := by
  unfold unionOfMask
  let F := (Finset.range (2 ^ N)).filter (fun m => mask.testBit m)
  have heq : (⋃ m ∈ F, atomOf A N m) = ⋃ m : ℕ, if m ∈ F then atomOf A N m else ∅ := by
    ext x; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm, hx⟩; exact ⟨m, by rw [if_pos hm]; exact hx⟩
    · rintro ⟨m, hx⟩; by_cases hm : m ∈ F
      · rw [if_pos hm] at hx; exact ⟨m, hm, hx⟩
      · rw [if_neg hm] at hx; exact False.elim hx
  rw [heq]
  refine M.iUnion_mem _ fun m => ?_
  split_ifs
  · exact atomOf_mem A hA N m
  · exact M.empty_mem

private noncomputable def bitOf {X : Type*} (A : ℕ → Set X) (x : X) (n : ℕ) : ℕ := by
  classical
  exact if x ∈ A n then 2 ^ n else 0

private noncomputable def codeOf {X : Type*} (A : ℕ → Set X) : ℕ → X → ℕ
  | 0, _ => 0
  | N + 1, x => codeOf A N x + bitOf A x N

private lemma codeOf_lt {X : Type*} (A : ℕ → Set X) (N : ℕ) (x : X) :
    codeOf A N x < 2 ^ N := by
  induction N with
  | zero => simp [codeOf]
  | succ N ih =>
    simp only [codeOf, bitOf, pow_succ]
    split_ifs <;> omega

private lemma testBit_codeOf {X : Type*} (A : ℕ → Set X) (N : ℕ) (x : X) (r : Fin N) :
    (codeOf A N x).testBit r.val = @decide (x ∈ A r.val) (Classical.propDecidable _) := by
  classical
  induction N with
  | zero => exact r.elim0
  | succ N ih =>
    have hlt := codeOf_lt A N x
    have hsum_eq : codeOf A (N + 1) x =
        2 ^ N * (if x ∈ A N then 1 else 0) + codeOf A N x := by
      simp only [codeOf, bitOf]
      split_ifs <;> ring
    rw [hsum_eq, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hr : r.val < N
    · rw [if_pos hr]; exact ih ⟨r.val, hr⟩
    · have hreq : r.val = N := by omega
      rw [if_neg hr, hreq, Nat.sub_self]
      by_cases hx : x ∈ A N <;> simp [hx]

private lemma testBit_eq_false_of_lt_two_pow {a i : ℕ} (h : a < 2 ^ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow h

private lemma testBit_sum_two_pow (s : Finset ℕ) (c : ℕ) :
    (∑ m ∈ s, 2 ^ m).testBit c = decide (c ∈ s) := by
  have hbit_add : ∀ a b : ℕ, (∀ k, (a.testBit k && b.testBit k) = false) →
      ∀ k, (a + b).testBit k = (a.testBit k || b.testBit k) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b hdisj k
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hmod := hdisj 0
        have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by omega)
        have htail : ∀ j, ((a / 2).testBit j && (b / 2).testBit j) = false := fun j => by
          have := hdisj (j + 1)
          rwa [Nat.testBit_succ, Nat.testBit_succ] at this
        have hcarry : a % 2 + b % 2 < 2 := by
          rw [Nat.testBit_zero, Nat.testBit_zero] at hmod
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
        cases k with
        | zero =>
          simp only [Nat.testBit_zero]
          have : (a + b) % 2 = a % 2 + b % 2 := by omega
          rw [this]
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
          rw [hdiv]
          exact iha (a / 2) hlt (b / 2) htail k
  induction s using Finset.induction generalizing c with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : ∀ k, ((2 ^ a).testBit k && (∑ m ∈ s, 2 ^ m).testBit k) = false := by
      intro k
      rw [Nat.testBit_two_pow, ih k]
      by_cases hk : a = k
      · subst hk; simp [ha]
      · simp [hk]
    rw [hbit_add _ _ hdisj c, Nat.testBit_two_pow, ih c]
    by_cases hca : a = c
    · subst hca; simp
    · simp [hca, Ne.symm hca]

private lemma mem_atomOf_iff {X : Type*} (A : ℕ → Set X) (N m : ℕ) (hm : m < 2 ^ N) (x : X) :
    x ∈ atomOf A N m ↔ codeOf A N x = m := by
  classical
  constructor
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < N
    · rw [testBit_codeOf A N x ⟨i, hi⟩]
      have hri := Set.mem_iInter.mp hx ⟨i, hi⟩
      by_cases hb : m.testBit i = true
      · rw [if_pos hb] at hri; simp [hb, hri]
      · rw [if_neg hb] at hri
        have hbf : m.testBit i = false := Bool.eq_false_iff.mpr hb
        have hnot : x ∉ A i := hri
        simp [hbf, hnot]
    · have h1 : (codeOf A N x).testBit i = false :=
        testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le (codeOf_lt A N x) (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : m.testBit i = false :=
        testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  · intro heq
    refine Set.mem_iInter.mpr fun r => ?_
    have hb := testBit_codeOf A N x r
    rw [heq] at hb
    by_cases hx : x ∈ A r.val
    · have : m.testBit r.val = true := by simpa [hx] using hb
      rw [if_pos this]; exact hx
    · have : m.testBit r.val = false := by simpa [hx] using hb
      rw [if_neg (by simp [this])]; exact hx

private lemma mem_unionOfMask_iff {X : Type*} (A : ℕ → Set X) (N mask : ℕ) (x : X) :
    x ∈ unionOfMask A N mask ↔ mask.testBit (codeOf A N x) = true := by
  unfold unionOfMask
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨m, ⟨hm, hbit⟩, hx⟩
    rw [(mem_atomOf_iff A N m hm x).mp hx]; exact hbit
  · intro hbit
    exact ⟨codeOf A N x, ⟨codeOf_lt A N x, hbit⟩, (mem_atomOf_iff A N _ (codeOf_lt A N x) x).mpr rfl⟩

private lemma inAlgN_mono {X : Type*} (A : ℕ → Set X) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    {E : Set X} (hE : InAlgN A N₁ E) : InAlgN A N₂ E := by
  obtain ⟨mask, rfl⟩ := hE
  let mask' : ℕ := ∑ m ∈ (Finset.range (2 ^ N₂)).filter (fun m => mask.testBit (m % 2 ^ N₁)), 2 ^ m
  refine ⟨mask', ?_⟩
  ext x
  rw [mem_unionOfMask_iff, mem_unionOfMask_iff]
  have hmod : codeOf A N₂ x % 2 ^ N₁ = codeOf A N₁ x := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < N₁
    · rw [Nat.testBit_mod_two_pow]; simp only [hi, decide_true, Bool.true_and]
      rw [testBit_codeOf A N₂ x ⟨i, lt_of_lt_of_le hi hN⟩, testBit_codeOf A N₁ x ⟨i, hi⟩]
    · rw [Nat.testBit_mod_two_pow]; simp only [hi, decide_false, Bool.false_and]
      exact (testBit_eq_false_of_lt_two_pow
        (lt_of_lt_of_le (codeOf_lt A N₁ x) (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  dsimp only [mask']
  rw [testBit_sum_two_pow]
  simp only [Finset.mem_filter, Finset.mem_range, codeOf_lt A N₂ x, true_and, hmod, decide_eq_true_eq]

private lemma inAlg_mem {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (A : ℕ → Set X) (hA : ∀ n, A n ∈ M.sets) {E : Set X} (hE : InAlg A E) : E ∈ M.sets := by
  obtain ⟨N, mask, rfl⟩ := hE
  exact unionOfMask_mem A hA N mask

private lemma inAlg_univ {X : Type*} (A : ℕ → Set X) : InAlg A Set.univ := by
  refine ⟨0, 1, ?_⟩
  ext x
  rw [mem_unionOfMask_iff]
  have : codeOf A 0 x = 0 := rfl
  simp [this]

private lemma inAlg_of_seq {X : Type*} (A : ℕ → Set X) (n : ℕ) : InAlg A (A n) := by
  let mask := ∑ m ∈ (Finset.range (2 ^ (n + 1))).filter (fun m => m.testBit n), 2 ^ m
  refine ⟨n + 1, mask, ?_⟩
  ext x
  rw [mem_unionOfMask_iff]
  dsimp only [mask]
  rw [testBit_sum_two_pow]
  simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_range, codeOf_lt A (n + 1) x, true_and]
  rw [testBit_codeOf A (n + 1) x ⟨n, Nat.lt_succ_self n⟩]
  classical
  by_cases hx : x ∈ A n <;> simp [hx]

private lemma inAlg_inter {X : Type*} (A : ℕ → Set X) {E₁ E₂ : Set X}
    (h1 : InAlg A E₁) (h2 : InAlg A E₂) : InAlg A (E₁ ∩ E₂) := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  obtain ⟨m1, rfl⟩ := inAlgN_mono A (le_max_left N1 N2) h1
  obtain ⟨m2, rfl⟩ := inAlgN_mono A (le_max_right N1 N2) h2
  refine ⟨max N1 N2, m1 &&& m2, ?_⟩
  ext x
  simp [Set.mem_inter_iff, mem_unionOfMask_iff, Nat.testBit_and]

private lemma inAlg_union {X : Type*} (A : ℕ → Set X) {E₁ E₂ : Set X}
    (h1 : InAlg A E₁) (h2 : InAlg A E₂) : InAlg A (E₁ ∪ E₂) := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  obtain ⟨m1, rfl⟩ := inAlgN_mono A (le_max_left N1 N2) h1
  obtain ⟨m2, rfl⟩ := inAlgN_mono A (le_max_right N1 N2) h2
  refine ⟨max N1 N2, m1 ||| m2, ?_⟩
  ext x
  simp [Set.mem_union, mem_unionOfMask_iff, Nat.testBit_or]

private lemma inAlg_sdiff {X : Type*} (A : ℕ → Set X) {E₁ E₂ : Set X}
    (h1 : InAlg A E₁) (h2 : InAlg A E₂) : InAlg A (E₁ \ E₂) := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  obtain ⟨m1, rfl⟩ := inAlgN_mono A (le_max_left N1 N2) h1
  obtain ⟨m2, rfl⟩ := inAlgN_mono A (le_max_right N1 N2) h2
  refine ⟨max N1 N2, m1 &&& (m2 ^^^ (2 ^ (2 ^ (max N1 N2)) - 1)), ?_⟩
  ext x
  simp only [Set.mem_sdiff, mem_unionOfMask_iff, Nat.testBit_and, Nat.testBit_xor]
  have hc : codeOf A (max N1 N2) x < 2 ^ (max N1 N2) := codeOf_lt A (max N1 N2) x
  have hones : (2 ^ (2 ^ (max N1 N2)) - 1).testBit (codeOf A (max N1 N2) x) = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hc
  rw [hones]
  cases m1.testBit (codeOf A (max N1 N2) x) <;> cases m2.testBit (codeOf A (max N1 N2) x) <;> simp

private noncomputable def enumAlg {X : Type*} (A : ℕ → Set X) (j : ℕ) : Set X :=
  let p := TratadoIntegracion.Chapter5.ExtendedReals.TINT_THM_00022_cantorEquiv.symm j
  unionOfMask A p.1 p.2

private lemma enumAlg_inAlg {X : Type*} (A : ℕ → Set X) (j : ℕ) : InAlg A (enumAlg A j) :=
  ⟨_, _, rfl⟩

private lemma exists_enumAlg_eq {X : Type*} (A : ℕ → Set X) {E : Set X} (hE : InAlg A E) :
    ∃ j : ℕ, enumAlg A j = E := by
  obtain ⟨N, mask, rfl⟩ := hE
  refine ⟨TratadoIntegracion.Chapter5.ExtendedReals.TINT_THM_00022_cantorEquiv (N, mask), ?_⟩
  simp [enumAlg]

/-! ### `TINT-LEM-00015` (§11.2.3): Acotación inferior finita sin elección dependiente -/

/-- `TINT-LEM-00015`: Toda medida con signo `ν : ℳ → (-∞, +∞]` está acotada inferiormente
por un número real `m ≤ 0`. Prueba determinista sobre el álgebra numerable generada por una
sucesión `(A_n)` con `ν(A_n) ≤ -(n+1)` (cero elección dependiente). -/
theorem TINT_LEM_00015_signedMeasure_bddBelow {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) :
    ∃ m : ℝ, m ≤ 0 ∧ ∀ E ∈ M.sets, TINT_DEF_00015_ExtReal.finite m ≤ ν E := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ A ∈ M.sets, ν A ≤ .finite (-(n + 1 : ℝ)) := by
    intro n
    have hn : -(n + 1 : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨A, hA, hlt⟩ := h (-(n + 1 : ℝ)) hn
    exact ⟨A, hA, le_of_lt hlt⟩
  choose A hA_mem hA_le using hex
  let E : ℕ → Set X := enumAlg A
  have hE_alg : ∀ j, InAlg A (E j) := enumAlg_inAlg A
  have hE_mem : ∀ j, E j ∈ M.sets := fun j => inAlg_mem A hA_mem (hE_alg j)
  let UnbddBelow : Set X → Prop := fun B =>
    ∀ t : ℝ, ∃ C : Set X, InAlg A C ∧ C ⊆ B ∧ ν C ≤ .finite t
  have hX_unbdd : UnbddBelow Set.univ := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    refine ⟨A n, inAlg_of_seq A n, Set.subset_univ _, le_trans (hA_le n) ?_⟩
    show -(n + 1 : ℝ) ≤ t; linarith
  have hsplit : ∀ {B F : Set X}, InAlg A B → InAlg A F → F ⊆ B → UnbddBelow B →
      UnbddBelow F ∨ UnbddBelow (B \ F) := by
    intro B F hB hF hFB hBunb
    by_contra hc
    have hnot1 : ¬ UnbddBelow F := fun hf => hc (Or.inl hf)
    have hnot2 : ¬ UnbddBelow (B \ F) := fun hbf => hc (Or.inr hbf)
    dsimp only [UnbddBelow] at hnot1 hnot2
    push Not at hnot1 hnot2
    obtain ⟨t1, ht1⟩ := hnot1
    obtain ⟨t2, ht2⟩ := hnot2
    obtain ⟨C, hC_alg, hCB, hCle⟩ := hBunb (t1 + t2)
    have hC1_alg : InAlg A (C ∩ F) := inAlg_inter A hC_alg hF
    have hC2_alg : InAlg A (C ∩ (B \ F)) := inAlg_inter A hC_alg (inAlg_sdiff A hB hF)
    have hC1_sub : C ∩ F ⊆ F := Set.inter_subset_right
    have hC2_sub : C ∩ (B \ F) ⊆ B \ F := Set.inter_subset_right
    have hC1_gt := ht1 (C ∩ F) hC1_alg hC1_sub
    have hC2_gt := ht2 (C ∩ (B \ F)) hC2_alg hC2_sub
    have hU : C = (C ∩ F) ∪ (C ∩ (B \ F)) := by
      ext x; constructor
      · intro hx; by_cases hxf : x ∈ F
        · exact Or.inl ⟨hx, hxf⟩
        · exact Or.inr ⟨hx, hCB hx, hxf⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (C ∩ F) (C ∩ (B \ F)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2.2 hx1.2
    rcases signed_union_disjoint ν (inAlg_mem A hA_mem hC1_alg)
        (inAlg_mem A hA_mem hC2_alg) hdisj with
      ⟨r1, r2, hr1, hr2, hsum⟩ | ⟨_, hinf⟩
    · rw [← hU] at hsum
      have hle' : r1 + r2 ≤ t1 + t2 := by rw [hsum] at hCle; exact hCle
      have h1 : t1 < r1 := by rw [hr1] at hC1_gt; exact hC1_gt
      have h2 : t2 < r2 := by rw [hr2] at hC2_gt; exact hC2_gt
      linarith
    · rw [hU] at hCle; rw [hinf] at hCle; exact hCle
  -- Umbral real t(B) = -1 si ν(B) = +∞, y min(-1, r - 1) si ν(B) = finite r
  let thresh : Set X → ℝ := fun B =>
    match ν B with
    | .finite r => min (-1) (r - 1)
    | _ => -1
  have hthresh_le : ∀ B, thresh B ≤ -1 := fun B => by
    dsimp only [thresh]; cases ν B <;> simp
  have hthresh_fin : ∀ {B r}, ν B = .finite r → thresh B ≤ r - 1 := fun {B r} hr => by
    dsimp only [thresh]; rw [hr]; exact min_le_right _ _
  -- Estado recursivo determinista sin elección: (B, P, Q) con invariantes
  let State := { t : Set X × Set X × Set X // InAlg A t.1 ∧ UnbddBelow t.1 ∧ InAlg A t.2.1 ∧ InAlg A t.2.2 }
  classical
  let step : State → State := fun s =>
    let B := s.val.1
    have hBunb : UnbddBelow B := s.property.2.1
    have hex_j : ∃ j : ℕ, E j ⊆ B ∧ ν (E j) ≤ .finite (thresh B) := by
      obtain ⟨C, hC_alg, hCB, hCle⟩ := hBunb (thresh B)
      obtain ⟨j, hj⟩ := exists_enumAlg_eq A hC_alg
      exact ⟨j, by dsimp only [E]; rw [hj]; exact hCB, by dsimp only [E]; rw [hj]; exact hCle⟩
    let j := Nat.find hex_j
    let Ej := E j
    have hEj_alg : InAlg A Ej := hE_alg j
    have hEj_sub : Ej ⊆ B := (Nat.find_spec hex_j).1
    if hEj_unb : UnbddBelow Ej then
      ⟨(Ej, ∅, B \ Ej), hEj_alg, hEj_unb, ⟨0, 0, by ext x; simp [mem_unionOfMask_iff]⟩,
        inAlg_sdiff A s.property.1 hEj_alg⟩
    else
      ⟨(B \ Ej, Ej, ∅), inAlg_sdiff A s.property.1 hEj_alg,
        (hsplit s.property.1 hEj_alg hEj_sub hBunb).resolve_left hEj_unb,
        hEj_alg, ⟨0, 0, by ext x; simp [mem_unionOfMask_iff]⟩⟩
  let s0 : State := ⟨(Set.univ, ∅, ∅), inAlg_univ A, hX_unbdd,
    ⟨0, 0, by ext x; simp [mem_unionOfMask_iff]⟩,
    ⟨0, 0, by ext x; simp [mem_unionOfMask_iff]⟩⟩
  let seq : ℕ → State := Nat.rec s0 fun _ s => step s
  let Bseq : ℕ → Set X := fun k => (seq k).val.1
  let Pseq : ℕ → Set X := fun k => (seq (k + 1)).val.2.1
  let Qseq : ℕ → Set X := fun k => (seq (k + 1)).val.2.2
  have hB_mem : ∀ k, Bseq k ∈ M.sets := fun k => inAlg_mem A hA_mem (seq k).property.1
  have hP_mem : ∀ k, Pseq k ∈ M.sets := fun k => inAlg_mem A hA_mem (seq (k + 1)).property.2.2.1
  have hQ_mem : ∀ k, Qseq k ∈ M.sets := fun k => inAlg_mem A hA_mem (seq (k + 1)).property.2.2.2
  have hstep_prop : ∀ k,
      ∃ j : ℕ, E j ⊆ Bseq k ∧ ν (E j) ≤ .finite (thresh (Bseq k)) ∧
        ((UnbddBelow (E j) ∧ Bseq (k + 1) = E j ∧ Pseq k = ∅ ∧ Qseq k = Bseq k \ E j) ∨
         (¬ UnbddBelow (E j) ∧ Bseq (k + 1) = Bseq k \ E j ∧ Pseq k = E j ∧ Qseq k = ∅)) := by
    intro k
    have hex_j : ∃ j : ℕ, E j ⊆ Bseq k ∧ ν (E j) ≤ .finite (thresh (Bseq k)) := by
      obtain ⟨C, hC_alg, hCB, hCle⟩ := (seq k).property.2.1 (thresh (Bseq k))
      obtain ⟨j, hj⟩ := exists_enumAlg_eq A hC_alg
      exact ⟨j, by dsimp only [E]; rw [hj]; exact hCB, by dsimp only [E]; rw [hj]; exact hCle⟩
    let j := Nat.find hex_j
    refine ⟨j, (Nat.find_spec hex_j).1, (Nat.find_spec hex_j).2, ?_⟩
    by_cases hju : UnbddBelow (E j)
    · left
      have heq : seq (k + 1) = step (seq k) := rfl
      simp only [step] at heq
      rw [dif_pos hju] at heq
      exact ⟨hju, congrArg (fun s : State => s.val.1) heq,
             congrArg (fun s : State => s.val.2.1) heq,
             congrArg (fun s : State => s.val.2.2) heq⟩
    · right
      have heq : seq (k + 1) = step (seq k) := rfl
      simp only [step] at heq
      rw [dif_neg hju] at heq
      exact ⟨hju, congrArg (fun s : State => s.val.1) heq,
             congrArg (fun s : State => s.val.2.1) heq,
             congrArg (fun s : State => s.val.2.2) heq⟩
  have hB_anti : Antitone Bseq := by
    refine antitone_nat_of_succ_le fun k => ?_
    obtain ⟨j, hj_sub, _, hc⟩ := hstep_prop k
    rcases hc with ⟨_, hB1, _, _⟩ | ⟨_, hB1, _, _⟩
    · rw [hB1]; exact hj_sub
    · rw [hB1]; exact Set.sdiff_subset
  have hP_sub : ∀ k, Pseq k ⊆ Bseq k \ Bseq (k + 1) := by
    intro k; obtain ⟨j, hj_sub, _, hc⟩ := hstep_prop k
    rcases hc with ⟨_, _, hP1, _⟩ | ⟨_, hB1, hP1, _⟩
    · rw [hP1]; exact Set.empty_subset _
    · rw [hP1, hB1]; intro x hx; exact ⟨hj_sub hx, fun h => h.2 hx⟩
  have hQ_sub : ∀ k, Qseq k ⊆ Bseq k \ Bseq (k + 1) := by
    intro k; obtain ⟨j, hj_sub, _, hc⟩ := hstep_prop k
    rcases hc with ⟨_, hB1, _, hQ1⟩ | ⟨_, _, _, hQ1⟩
    · rw [hQ1, hB1]
    · rw [hQ1]; exact Set.empty_subset _
  have hdisj_diff : Pairwise (Disjoint on fun k => Bseq k \ Bseq (k + 1)) := by
    intro i j hij
    change Disjoint (Bseq i \ Bseq (i + 1)) (Bseq j \ Bseq (j + 1))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Set.disjoint_left]; intro x hxi hxj; exact hxi.2 (hB_anti (Nat.succ_le_of_lt hlt) hxj.1)
    · rw [Set.disjoint_left]; intro x hxi hxj; exact hxj.2 (hB_anti (Nat.succ_le_of_lt hgt) hxi.1)
  have hP_disj : Pairwise (Disjoint on Pseq) := fun i j hij =>
    (hdisj_diff hij).mono (hP_sub i) (hP_sub j)
  have hQ_disj : Pairwise (Disjoint on Qseq) := fun i j hij =>
    (hdisj_diff hij).mono (hQ_sub i) (hQ_sub j)
  obtain ⟨_, hher, _⟩ := TINT_PRO_00053_fin_additivity_and_finite_heredity ν
  let I : Set ℕ := {k : ℕ | Pseq k ≠ ∅}
  by_cases hI_inf : I.Infinite
  · -- Alternativa 1: I infinito => enumeración estrictamente creciente (k_r) con ν(P_{k_r}) ≤ -1
    letI : DecidablePred (· ∈ I) := Classical.decPred _
    have hnext : ∀ prev : ℕ, ∃ n : ℕ, n ∈ I ∧ prev < n := fun prev => hI_inf.exists_gt prev
    let pick : ℕ → ℕ := fun prev => Nat.find (hnext prev)
    have hpick : ∀ prev : ℕ, pick prev ∈ I ∧ prev < pick prev := fun prev => Nat.find_spec (hnext prev)
    let kr : ℕ → ℕ := Nat.rec (Nat.find hI_inf.nonempty) fun _ prev => pick prev
    have hkr_mem : ∀ r, kr r ∈ I := by
      intro r; cases r with
      | zero => exact Nat.find_spec hI_inf.nonempty
      | succ r => exact (hpick (kr r)).1
    have hkr_mono : StrictMono kr := strictMono_nat_of_lt_succ fun r => (hpick (kr r)).2
    have hkr_inj : Injective kr := hkr_mono.injective
    let Pk : ℕ → Set X := fun r => Pseq (kr r)
    have hPk_mem : ∀ r, Pk r ∈ M.sets := fun r => hP_mem (kr r)
    have hPk_disj : Pairwise (Disjoint on Pk) := fun r1 r2 h => hP_disj (fun heq => h (hkr_inj heq))
    have hPk_le : ∀ r, ν (Pk r) ≤ .finite (-1) := by
      intro r
      obtain ⟨j, _, hj_le, hc⟩ := hstep_prop (kr r)
      rcases hc with ⟨_, _, hP1, _⟩ | ⟨_, _, hP1, _⟩
      · exact False.elim (hkr_mem r hP1)
      · dsimp only [Pk]; rw [hP1]
        exact le_trans hj_le (hthresh_le (Bseq (kr r)))
    have hU_mem : (⋃ r, Pk r) ∈ M.sets := M.iUnion_mem Pk hPk_mem
    rcases signed_eq_finite_or_posInf ν hU_mem with ⟨rval, hrval⟩ | hinf
    · obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add Pk hPk_mem hPk_disj).1 rval hrval
      have htend : Tendsto rn atTop (nhds 0) := hsum.summable.tendsto_atTop_zero
      have hge1 : ∀ r, 1 ≤ |rn r| := fun r => by
        have := hPk_le r; rw [hrn r] at this
        have hr1 : rn r ≤ -1 := this
        rw [abs_of_neg (by linarith)]; linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
      have := hN N le_rfl; rw [Real.dist_eq, sub_zero] at this
      linarith [hge1 N]
    · rcases (ν.sigma_add Pk hPk_mem hPk_disj).2 hinf with ⟨r0, hr0⟩ | ⟨rn, hrn, _, hns⟩
      · have := hPk_le r0; rw [hr0] at this; exact this
      · apply hns
        refine summable_of_ne_finset_zero (s := ∅) fun r _ => ?_
        have hle1 : rn r ≤ -1 := by have := hPk_le r; rw [hrn r] at this; exact this
        exact max_eq_right (by linarith : rn r ≤ 0)
  · -- Alternativa 2: I finito => existe k₀ tal que para todo k ≥ k₀ se produce el Caso A
    have hI_fin : I.Finite := Set.not_infinite.mp hI_inf
    obtain ⟨k₀, hk₀⟩ := hI_fin.bddAbove
    let K0 : ℕ := k₀ + 1
    have hcaseA_from : ∀ k ≥ K0, ∃ j, E j ⊆ Bseq k ∧ ν (E j) ≤ .finite (thresh (Bseq k)) ∧
        Bseq (k + 1) = E j ∧ Qseq k = Bseq k \ Bseq (k + 1) := by
      intro k hk
      obtain ⟨j, hjs, hjl, hc⟩ := hstep_prop k
      rcases hc with ⟨_, hB1, _, hQ1⟩ | ⟨hnotunb, _, hP1, _⟩
      · exact ⟨j, hjs, hjl, hB1, by rw [hQ1, hB1]⟩
      · exfalso
        by_cases hne : Pseq k = ∅
        · have hE0 : E j = ∅ := by rw [← hP1, hne]
          have h0 : ν (E j) = .finite 0 := by rw [hE0]; exact ν.empty
          rw [h0] at hjl
          have : (0 : ℝ) ≤ -1 := le_trans hjl (hthresh_le (Bseq k))
          linarith
        · have := hk₀ hne; omega
    obtain ⟨j0, _, hj0_le, hB1_eq, _⟩ := hcaseA_from K0 le_rfl
    have hB_K1_fin : ∃ r0 : ℝ, ν (Bseq (K0 + 1)) = .finite r0 := by
      rw [hB1_eq]
      rcases signed_eq_finite_or_posInf ν (hE_mem j0) with ⟨r, hr⟩ | hinf
      · exact ⟨r, hr⟩
      · rw [hinf] at hj0_le; exact False.elim hj0_le
    obtain ⟨r0, hr0⟩ := hB_K1_fin
    have hB_fin_ge : ∀ k ≥ K0 + 1, ∃ rk : ℝ, ν (Bseq k) = .finite rk := fun k hk =>
      let ⟨rk, hrk, _⟩ := hher (hB_mem k) (hB_mem (K0 + 1)) (hB_anti hk) r0 hr0
      ⟨rk, hrk⟩
    have hQ_ge1 : ∀ t : ℕ, ∃ q : ℝ, 1 ≤ q ∧ ν (Qseq (K0 + 1 + t)) = .finite q := by
      intro t
      let k := K0 + 1 + t
      obtain ⟨j, hjs, hjl, hB1, hQeq⟩ := hcaseA_from k (by omega)
      obtain ⟨rk, hrk⟩ := hB_fin_ge k (by omega)
      obtain ⟨rj, hrj, hdiff⟩ := hher (hE_mem j) (hB_mem k) hjs rk hrk
      rw [hrj] at hjl
      have hrj_le : rj ≤ rk - 1 := le_trans hjl (hthresh_fin hrk)
      refine ⟨rk - rj, by linarith, ?_⟩
      rw [hQeq, hB1]; exact hdiff
    -- Descomposición disjunta de B_{K0+1}
    let Dfam : ℕ → Set X := fun n =>
      match n with
      | 0 => ⋂ k : ℕ, Bseq (K0 + 1 + k)
      | t + 1 => Qseq (K0 + 1 + t)
    have hDfam_mem : ∀ n, Dfam n ∈ M.sets := by
      intro n; cases n with
      | zero => exact M.iInter_mem _ fun k => hB_mem (K0 + 1 + k)
      | succ t => exact hQ_mem (K0 + 1 + t)
    have hDfam_disj : Pairwise (Disjoint on Dfam) := by
      intro i j hij
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ t =>
          change Disjoint (Dfam 0) (Dfam (t + 1))
          rw [Set.disjoint_left]; intro x hxI hxQ
          exact (hQ_sub (K0 + 1 + t) hxQ).2 (Set.mem_iInter.mp hxI (t + 1))
      | succ s =>
        cases j with
        | zero =>
          change Disjoint (Dfam (s + 1)) (Dfam 0)
          rw [Set.disjoint_left]; intro x hxQ hxI
          exact (hQ_sub (K0 + 1 + s) hxQ).2 (Set.mem_iInter.mp hxI (s + 1))
        | succ t =>
          exact hQ_disj (by intro h; exact hij (by omega))
    have hUDfam : (⋃ n, Dfam n) = Bseq (K0 + 1) := by
      ext x; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩; cases n with
        | zero => exact Set.mem_iInter.mp hn 0
        | succ t => exact hB_anti (by omega : K0 + 1 ≤ K0 + 1 + t) (hQ_sub (K0 + 1 + t) hn).1
      · intro hx0
        by_cases hall : ∀ k : ℕ, x ∈ Bseq (K0 + 1 + k)
        · exact ⟨0, Set.mem_iInter.mpr hall⟩
        · push Not at hall
          let t := Nat.find hall
          have hspec : x ∉ Bseq (K0 + 1 + t) := Nat.find_spec hall
          have ht_pos : 0 < t := by
            by_contra h0; have : t = 0 := by omega
            rw [this, add_zero] at hspec; exact hspec hx0
          have hprev : x ∈ Bseq (K0 + 1 + (t - 1)) := by
            by_contra hp; exact Nat.find_min hall (by omega : t - 1 < t) hp
          obtain ⟨_, _, _, _, hQeq⟩ := hcaseA_from (K0 + 1 + (t - 1)) (by omega)
          refine ⟨(t - 1) + 1, ?_⟩
          dsimp only [Dfam]; rw [hQeq]
          exact ⟨hprev, by rwa [show K0 + 1 + (t - 1) + 1 = K0 + 1 + t by omega]⟩
    obtain ⟨rn, hrn, _, hsum⟩ := (ν.sigma_add Dfam hDfam_mem hDfam_disj).1 r0 (by rw [hUDfam, hr0])
    have htend := hsum.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    obtain ⟨q, hq1, hqeq⟩ := hQ_ge1 N
    have heq_rn : rn (N + 1) = q := by
      have := hrn (N + 1); dsimp only [Dfam] at this; rw [hqeq] at this
      exact (TINT_DEF_00015_ExtReal.finite.inj this).symm
    have := hN (N + 1) (by omega); rw [Real.dist_eq, sub_zero, heq_rn, abs_of_pos (by linarith)] at this
    linarith

/-! ### `TINT-THM-00059` (§11.2.4): Teorema de descomposición de Hahn (1921) -/

/-- `TINT-THM-00059`: Existencia y unicidad esencial de la descomposición de Hahn `(P, N)`
para toda medida con signo `ν : ℳ → (-∞, +∞]` (100 % libre de elección dependiente). -/
theorem TINT_THM_00059_hahn_decomposition {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (ν : TINT_DEF_00047_SignedMeasure M) :
    (∃ P N : Set X, TINT_DEF_00047_IsHahnDecomp ν P N) ∧
    (∀ P N P' N' : Set X,
      TINT_DEF_00047_IsHahnDecomp ν P N →
      TINT_DEF_00047_IsHahnDecomp ν P' N' →
      TINT_DEF_00047_IsSignedNullSet ν (symmDiff P P') ∧
      symmDiff P P' = symmDiff N N' ∧
      ∀ E ∈ M.sets, ν (E ∩ P) = ν (E ∩ P') ∧ ν (E ∩ N) = ν (E ∩ N')) := by
  obtain ⟨_, hher, hprop⟩ := TINT_PRO_00053_fin_additivity_and_finite_heredity ν
  have hbelow := (TINT_PRO_00053_continuity_below_and_above ν).1
  have habove := (TINT_PRO_00053_continuity_below_and_above ν).2
  have hstab := TINT_PRO_00053_pos_neg_null_stability ν
  constructor
  · -- Parte (1): Existencia usando el ínfimo finito m del Lema 11.2.3
    obtain ⟨m0, _, hm0⟩ := TINT_LEM_00015_signedMeasure_bddBelow ν
    let vals : Set ℝ := {r : ℝ | ∃ E ∈ M.sets, ν E = .finite r}
    have hvals_ne : vals.Nonempty := ⟨0, ∅, M.empty_mem, ν.empty⟩
    have hvals_bdd : BddBelow vals := ⟨m0, fun r ⟨E, hE, hr⟩ => by
      have := hm0 E hE; rw [hr] at this; exact this⟩
    let m : ℝ := sInf vals
    have hm_le : ∀ E ∈ M.sets, TINT_DEF_00015_ExtReal.finite m ≤ ν E := by
      intro E hE
      rcases signed_eq_finite_or_posInf ν hE with ⟨r, hr⟩ | hinf
      · rw [hr]; exact csInf_le hvals_bdd ⟨E, hE, hr⟩
      · rw [hinf]; trivial
    have hex_A : ∀ n : ℕ, ∃ A ∈ M.sets, ∃ r : ℝ, ν A = .finite r ∧ r ≤ m + (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      obtain ⟨r, ⟨A, hA, hr⟩, hlt⟩ := exists_lt_of_csInf_lt hvals_ne (by linarith : m < m + (1 / 2 : ℝ) ^ (n + 1))
      exact ⟨A, hA, r, hr, le_of_lt hlt⟩
    choose A hA_mem rA hrA hrA_le using hex_A
    let U : ℕ → ℕ → Set X := fun n d => ⋃ k ∈ Finset.range (d + 1), A (n + k)
    have hU_mem : ∀ n d, U n d ∈ M.sets := by
      intro n d
      induction d with
      | zero => simpa [U] using hA_mem n
      | succ d ih =>
        have : U n (d + 1) = U n d ∪ A (n + (d + 1)) := by
          ext x; simp [U, Finset.mem_range, le_iff_lt_or_eq, or_comm]
        rw [this]; exact M.union_mem ih (hA_mem (n + (d + 1)))
    have hU_bound : ∀ n d, ∃ r : ℝ, ν (U n d) = .finite r ∧
        m ≤ r ∧ r ≤ m + ∑ k ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ (n + k + 1) := by
      intro n d
      induction d with
      | zero =>
        refine ⟨rA n, ?_, ?_, ?_⟩
        · simpa [U] using hrA n
        · have := hm_le (A n) (hA_mem n); rw [hrA n] at this; exact this
        · simpa using hrA_le n
      | succ d ih =>
        obtain ⟨ru, hru, hru_ge, hru_le⟩ := ih
        have hU_eq : U n (d + 1) = U n d ∪ A (n + (d + 1)) := by
          ext x; simp [U, Finset.mem_range, le_iff_lt_or_eq, or_comm]
        let Iset := U n d ∩ A (n + (d + 1))
        let Dset := A (n + (d + 1)) \ U n d
        have hI_mem : Iset ∈ M.sets := M.inter_mem (hU_mem n d) (hA_mem (n + (d + 1)))
        have hD_mem : Dset ∈ M.sets := M.sdiff_mem (hA_mem (n + (d + 1))) (hU_mem n d)
        obtain ⟨rI, hrI, hrD⟩ := hher hI_mem (hA_mem (n + (d + 1))) Set.inter_subset_right
          (rA (n + (d + 1))) (hrA (n + (d + 1)))
        have hD_eq : A (n + (d + 1)) \ Iset = Dset := by
          ext x; simp [Iset, Dset]
        rw [hD_eq] at hrD
        have hU_disj : U n (d + 1) = U n d ∪ Dset := by
          rw [hU_eq]; ext x; simp [Dset]
        have hdisj : Disjoint (U n d) Dset := disjoint_sdiff_self_right
        have hval := signed_union_disjoint_finite ν (hU_mem n d) hD_mem hdisj hru hrD
        rw [← hU_disj] at hval
        have hrI_ge : m ≤ rI := by
          have := hm_le Iset hI_mem; rw [hrI] at this; exact this
        have hnew_ge : m ≤ ru + (rA (n + (d + 1)) - rI) := by
          have := hm_le (U n (d + 1)) (hU_mem n (d + 1)); rw [hval] at this; exact this
        refine ⟨ru + (rA (n + (d + 1)) - rI), hval, hnew_ge, ?_⟩
        rw [Finset.sum_range_succ]
        have hAd := hrA_le (n + (d + 1))
        linarith
    let B : ℕ → Set X := fun n => ⋃ d : ℕ, U n d
    have hB_mem : ∀ n, B n ∈ M.sets := fun n => M.iUnion_mem (U n) (hU_mem n)
    have hB_bound : ∀ n, ∃ r : ℝ, ν (B n) = .finite r ∧ m ≤ r ∧ r ≤ m + (1 / 2 : ℝ) ^ n := by
      intro n
      have hU_mono : Monotone (U n) := fun d1 d2 hd x hx => by
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hd)), hxk⟩
      have hsum_le : ∀ d, ∑ k ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ (n + k + 1) ≤ (1 / 2 : ℝ) ^ n := by
        intro d
        have hfactor : ∀ k, (1 / 2 : ℝ) ^ (n + k + 1) = (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := fun k => by
          rw [show n + k + 1 = n + 1 + k by omega, pow_add, pow_add, pow_one]; ring
        have hgeom : ∑ k ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
          have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
          have htsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          have hle := hg.sum_le_tsum (Finset.range (d + 1)) fun _ _ => by positivity
          linarith
        calc ∑ k ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ (n + k + 1)
            = ∑ k ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
              Finset.sum_congr rfl fun k _ => hfactor k
          _ = (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * ∑ k ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ k) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * 2) := by
              gcongr
          _ = (1 / 2 : ℝ) ^ n := by ring
      rcases hbelow (U n) (hU_mem n) hU_mono with ⟨d0, hd0, _, _⟩ | ⟨rn, hrn, hlim⟩
      · obtain ⟨r, hr, _, _⟩ := hU_bound n d0; rw [hr] at hd0; cases hd0
      · have hrn_le : ∀ d, rn d ≤ m + (1 / 2 : ℝ) ^ n := fun d => by
          obtain ⟨r, hr, _, hle⟩ := hU_bound n d
          rw [hrn d] at hr
          have := TINT_DEF_00015_ExtReal.finite.inj hr
          linarith [hsum_le d]
        rcases hlim with ⟨rB, hrB, ht⟩ | ⟨_, htop⟩
        · have hge : m ≤ rB := by have := hm_le (B n) (hB_mem n); rw [hrB] at this; exact this
          have hle : rB ≤ m + (1 / 2 : ℝ) ^ n := le_of_tendsto ht (Eventually.of_forall hrn_le)
          exact ⟨rB, hrB, hge, hle⟩
        · exfalso
          obtain ⟨d, hd⟩ := (tendsto_atTop.mp htop) (m + (1 / 2 : ℝ) ^ n + 1) |>.exists
          linarith [hrn_le d]
    have hB_anti : Antitone B := by
      refine antitone_nat_of_succ_le fun n x hx => ?_
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hd
      refine Set.mem_iUnion.mpr ⟨k + 1 + (n + 1 - n), Set.mem_iUnion₂.mpr ⟨k + 1, ?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (by omega)
      · rwa [show n + (k + 1) = n + 1 + k by omega]
    obtain ⟨rB0, hrB0, _, _⟩ := hB_bound 0
    let N : Set X := ⋂ n, B n
    have hN_mem : N ∈ M.sets := M.iInter_mem B hB_mem
    obtain ⟨rn, rN, hrn, hrN, hlim⟩ := habove B hB_mem hB_anti rB0 hrB0
    have hm_rN : rN = m := by
      have hge : m ≤ rN := by have := hm_le N hN_mem; rw [hrN] at this; exact this
      have hle_seq : ∀ n, rn n ≤ m + (1 / 2 : ℝ) ^ n := fun n => by
        obtain ⟨r, hr, _, hle⟩ := hB_bound n; rw [hrn n] at hr
        rw [TINT_DEF_00015_ExtReal.finite.inj hr]; exact hle
      have hpow0 : Tendsto (fun n : ℕ => m + (1 / 2 : ℝ) ^ n) atTop (nhds (m + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hle : rN ≤ m := by
        have := le_of_tendsto_of_tendsto hlim hpow0 (Eventually.of_forall hle_seq)
        linarith
      linarith
    rw [hm_rN] at hrN
    let P : Set X := Nᶜ
    have hP_mem : P ∈ M.sets := M.compl_mem hN_mem
    refine ⟨P, N, ?_, ?_, disjoint_compl_left, Set.compl_union_self N⟩
    · refine ⟨hP_mem, fun E hE hEP => ?_⟩
      have hdisj : Disjoint N E :=
        Set.disjoint_left.mpr fun x hxN hxE => hEP hxE hxN
      rcases signed_union_disjoint ν hN_mem hE hdisj with
        ⟨r1, r2, hr1, hr2, hsum⟩ | ⟨hinf, _⟩
      · rw [hrN] at hr1
        have h1 : r1 = m := (TINT_DEF_00015_ExtReal.finite.inj hr1).symm
        have hge := hm_le (N ∪ E) (M.union_mem hN_mem hE)
        rw [hsum] at hge
        have : m ≤ r1 + r2 := hge
        rw [hr2]; show (0 : ℝ) ≤ r2; linarith
      · rcases hinf with h | h
        · rw [hrN] at h; cases h
        · rw [h]; trivial
    · refine ⟨hN_mem, fun E hE hEN => ?_⟩
      obtain ⟨rE, hrE, hrD⟩ := hher hE hN_mem hEN m hrN
      have hge := hm_le (N \ E) (M.sdiff_mem hN_mem hE)
      rw [hrD] at hge
      have : m ≤ m - rE := hge
      rw [hrE]; show rE ≤ 0; linarith
  · -- Parte (2): Unicidad esencial
    intro P N P' N' hPN hPN'
    have hP_sub : TINT_DEF_00047_IsSignedNullSet ν (P ∩ N') := by
      refine ⟨M.inter_mem hPN.1.1 hPN'.2.1.1, fun E hE hES => ?_⟩
      have h1 := hPN.1.2 E hE (hES.trans Set.inter_subset_left)
      have h2 := hPN'.2.1.2 E hE (hES.trans Set.inter_subset_right)
      exact le_antisymm h2 h1
    have hP'_sub : TINT_DEF_00047_IsSignedNullSet ν (P' ∩ N) := by
      refine ⟨M.inter_mem hPN'.1.1 hPN.2.1.1, fun E hE hES => ?_⟩
      have h1 := hPN'.1.2 E hE (hES.trans Set.inter_subset_left)
      have h2 := hPN.2.1.2 E hE (hES.trans Set.inter_subset_right)
      exact le_antisymm h2 h1
    have hP_eq_compl : P = Nᶜ := by
      ext x; constructor
      · intro hx hxN; exact Set.disjoint_left.mp hPN.2.2.1 hx hxN
      · intro hx; have := Set.eq_univ_iff_forall.mp hPN.2.2.2 x
        exact this.resolve_right hx
    have hP'_eq_compl : P' = N'ᶜ := by
      ext x; constructor
      · intro hx hxN; exact Set.disjoint_left.mp hPN'.2.2.1 hx hxN
      · intro hx; have := Set.eq_univ_iff_forall.mp hPN'.2.2.2 x
        exact this.resolve_right hx
    have hsym_eq : symmDiff P P' = (P ∩ N') ∪ (P' ∩ N) := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_inter_iff]
      rw [hP_eq_compl, hP'_eq_compl]; simp [Set.mem_compl_iff]
    have hsym_PN : symmDiff P P' = symmDiff N N' := by
      ext x; simp only [Set.mem_symmDiff]
      rw [hP_eq_compl, hP'_eq_compl]; simp [Set.mem_compl_iff]; tauto
    have hsym_null : TINT_DEF_00047_IsSignedNullSet ν (symmDiff P P') := by
      rw [hsym_eq]
      have hU := (hstab.2.1 (fun n => if n = 0 then P ∩ N' else P' ∩ N)).2.2
        fun n => by split_ifs <;> assumption
      have heq : (⋃ n : ℕ, if n = 0 then P ∩ N' else P' ∩ N) = (P ∩ N') ∪ (P' ∩ N) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨n, hn⟩; by_cases h : n = 0
          · rw [if_pos h] at hn; exact Or.inl hn
          · rw [if_neg h] at hn; exact Or.inr hn
        · rintro (h | h)
          · exact ⟨0, by simp [h]⟩
          · exact ⟨1, by simp [h]⟩
      rwa [heq] at hU
    refine ⟨hsym_null, hsym_PN, fun E hE => ?_⟩
    have heq_part : ∀ (A B C : Set X), A ∈ M.sets → B ∈ M.sets → C ∈ M.sets →
        TINT_DEF_00047_IsSignedNullSet ν B → TINT_DEF_00047_IsSignedNullSet ν C →
        Disjoint A B → Disjoint A C → ν (A ∪ B) = ν (A ∪ C) := by
      intro A B C hA hB hC hBn hCn hAB hAC
      have hB0 : ν B = .finite 0 := hBn.2 B hB Set.Subset.rfl
      have hC0 : ν C = .finite 0 := hCn.2 C hC Set.Subset.rfl
      rcases signed_eq_finite_or_posInf ν hA with ⟨rA, hrA⟩ | hinf
      · rw [signed_union_disjoint_finite ν hA hB hAB hrA hB0,
            signed_union_disjoint_finite ν hA hC hAC hrA hC0]
      · have h1 := hprop hA (M.union_mem hA hB) Set.subset_union_left hinf
        have h2 := hprop hA (M.union_mem hA hC) Set.subset_union_left hinf
        rw [h1, h2]
    constructor
    · have h1 : E ∩ P = (E ∩ P ∩ P') ∪ (E ∩ (P ∩ N')) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]; rw [hP'_eq_compl]; simp; tauto
      have h2 : E ∩ P' = (E ∩ P ∩ P') ∪ (E ∩ (P' ∩ N)) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]; rw [hP_eq_compl]; simp; tauto
      rw [h1, h2]
      exact heq_part (E ∩ P ∩ P') (E ∩ (P ∩ N')) (E ∩ (P' ∩ N))
        (M.inter_mem (M.inter_mem hE hPN.1.1) hPN'.1.1)
        (M.inter_mem hE hP_sub.1) (M.inter_mem hE hP'_sub.1)
        ((hstab.1 (M.inter_mem hE hP_sub.1) Set.inter_subset_right).2.2 hP_sub)
        ((hstab.1 (M.inter_mem hE hP'_sub.1) Set.inter_subset_right).2.2 hP'_sub)
        (Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hPN'.2.2.1 h1.2 h2.2.2)
        (Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hPN.2.2.1 h1.1.2 h2.2.2)
    · have h1 : E ∩ N = (E ∩ N ∩ N') ∪ (E ∩ (P' ∩ N)) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]; rw [hP'_eq_compl]; simp; tauto
      have h2 : E ∩ N' = (E ∩ N ∩ N') ∪ (E ∩ (P ∩ N')) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union]; rw [hP_eq_compl]; simp; tauto
      rw [h1, h2]
      exact heq_part (E ∩ N ∩ N') (E ∩ (P' ∩ N)) (E ∩ (P ∩ N'))
        (M.inter_mem (M.inter_mem hE hPN.2.1.1) hPN'.2.1.1)
        (M.inter_mem hE hP'_sub.1) (M.inter_mem hE hP_sub.1)
        ((hstab.1 (M.inter_mem hE hP'_sub.1) Set.inter_subset_right).2.2 hP'_sub)
        ((hstab.1 (M.inter_mem hE hP_sub.1) Set.inter_subset_right).2.2 hP_sub)
        (Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hPN'.2.2.1 h2.2.1 h1.2)
        (Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hPN.2.2.1 h2.2.1 h1.1.2)

end TratadoIntegracion.Chapter11.SignedMeasuresHahn
