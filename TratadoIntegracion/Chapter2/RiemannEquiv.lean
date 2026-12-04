import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux

/-!
# Capítulo 2 (§§2.3.6–2.3.7) — Equivalencia entre Darboux y sumas etiquetadas de Riemann

Certificación formal de nivel `lean-structural` sobre `ℝ` para los dos resultados
de enlace entre las teorías de Darboux (1875) y Riemann (1854) en el
*Tratado de integración* (`TINT-C02 v1.0.0`):

- `TINT-LEM-00004` (`Lema 2.3.6`): aproximación de las sumas inferior y superior
  de Darboux por sumas etiquetadas de Riemann, y estimación de Darboux por malla
  pequeña (`S(f, P) ≤ S(f, Q) + 2 K (m - 1) δ` y `s(f, P) ≥ s(f, Q) - 2 K (m - 1) δ`);
- `TINT-THM-00007` (`Teorema 2.3.7`): equivalencia completa entre integrabilidad
  de Darboux (`f ∈ ℛ([a, b])` con `∫_a^b f = I`) y convergencia de todas las sumas
  etiquetadas `R(f, P, ξ) → I` cuando `‖P‖ → 0` (incluyendo acotación automática).
-/

namespace TratadoIntegracion.Chapter2.RiemannEquiv

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux

/-! ## Lemas auxiliares locales -/

private lemma bdd_of_abs_le {a b K : ℝ} {f : ℝ → ℝ}
    (hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K) :
    ∀ x ∈ Set.Icc a b, -K ≤ f x ∧ f x ≤ K := fun x hx => abs_le.mp (hK x hx)

private lemma image_sub_nonempty {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    (f '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
  ⟨f (P.leftPt k), P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩

private lemma image_sub_bddBelow {a b K : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K)
    (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    BddBelow (f '' Set.Icc (P.leftPt k) (P.rightPt k)) := by
  refine ⟨-K, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (abs_le.mp (hK x (P.subinterval_subset_Icc k hx))).1

private lemma image_sub_bddAbove {a b K : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K)
    (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) :
    BddAbove (f '' Set.Icc (P.leftPt k) (P.rightPt k)) := by
  refine ⟨K, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (abs_le.mp (hK x (P.subinterval_subset_Icc k hx))).2

/-! ## `TINT-LEM-00004` — Lema 2.3.6: Aproximación por etiquetas y estabilidad por malla pequeña -/

/-- `TINT-LEM-00004` Parte (1) — Aproximación finita de `s(f, P)` y `S(f, P)` mediante
sumas etiquetadas `R(f, P, ξ⁻)` y `R(f, P, ξ⁺)`. -/
theorem TINT_LEM_00004_tag_approx
    {a b K : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K)
    (P : TINT_DEF_00003_Partition a b hab) {η : ℝ} (hη : 0 < η) :
    (∃ ξm : TINT_DEF_00003_Tag P,
      TINT_DEF_00004_lowerSum f P ≤ TINT_DEF_00003_riemannSum f P ξm ∧
      TINT_DEF_00003_riemannSum f P ξm < TINT_DEF_00004_lowerSum f P + η) ∧
    (∃ ξp : TINT_DEF_00003_Tag P,
      TINT_DEF_00004_upperSum f P - η < TINT_DEF_00003_riemannSum f P ξp ∧
      TINT_DEF_00003_riemannSum f P ξp ≤ TINT_DEF_00004_upperSum f P) := by
  have hbd := bdd_of_abs_le hK
  have hPn_pos : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast P.n_pos
  have hne_univ : (Finset.univ : Finset (Fin P.n)).Nonempty :=
    ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩
  constructor
  · -- Existencia de ξ⁻
    have hex : ∀ k : Fin P.n, ∃ t : ℝ,
        (P.leftPt k ≤ t ∧ t ≤ P.rightPt k) ∧
        f t < TINT_DEF_00004_subInf f P k + η / ((P.n : ℝ) * P.width k) := by
      intro k
      have hεk : 0 < η / ((P.n : ℝ) * P.width k) := div_pos hη (mul_pos hPn_pos (P.width_pos k))
      have hlt : TINT_DEF_00004_subInf f P k <
          TINT_DEF_00004_subInf f P k + η / ((P.n : ℝ) * P.width k) := by linarith
      obtain ⟨_, ⟨t, ht, rfl⟩, hft⟩ := exists_lt_of_csInf_lt (image_sub_nonempty f P k) hlt
      exact ⟨t, ht, hft⟩
    choose t ht_mem ht_lt using hex
    let ξm : TINT_DEF_00003_Tag P := ⟨t, ht_mem⟩
    refine ⟨ξm, (TINT_PRO_00009_darboux_bounds hbd P ξm).2.1, ?_⟩
    have hterm : ∀ k : Fin P.n,
        f (ξm.ξ k) * P.width k < TINT_DEF_00004_subInf f P k * P.width k + η / (P.n : ℝ) := by
      intro k
      have hmul := mul_lt_mul_of_pos_right (ht_lt k) (P.width_pos k)
      have hcan : (TINT_DEF_00004_subInf f P k + η / ((P.n : ℝ) * P.width k)) * P.width k =
          TINT_DEF_00004_subInf f P k * P.width k + η / (P.n : ℝ) := by
        have hw : P.width k ≠ 0 := ne_of_gt (P.width_pos k)
        field_simp [hw, ne_of_gt hPn_pos]
      rw [hcan] at hmul
      exact hmul
    have hsum := Finset.sum_lt_sum_of_nonempty hne_univ (fun k _ => hterm k)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
    have hcan : (P.n : ℝ) * (η / (P.n : ℝ)) = η := by field_simp [ne_of_gt hPn_pos]
    rw [hcan] at hsum
    exact hsum
  · -- Existencia de ξ⁺
    have hex : ∀ k : Fin P.n, ∃ t : ℝ,
        (P.leftPt k ≤ t ∧ t ≤ P.rightPt k) ∧
        TINT_DEF_00004_subSup f P k - η / ((P.n : ℝ) * P.width k) < f t := by
      intro k
      have hεk : 0 < η / ((P.n : ℝ) * P.width k) := div_pos hη (mul_pos hPn_pos (P.width_pos k))
      have hlt : TINT_DEF_00004_subSup f P k - η / ((P.n : ℝ) * P.width k) <
          TINT_DEF_00004_subSup f P k := by linarith
      obtain ⟨_, ⟨t, ht, rfl⟩, hft⟩ := exists_lt_of_lt_csSup (image_sub_nonempty f P k) hlt
      exact ⟨t, ht, hft⟩
    choose t ht_mem ht_gt using hex
    let ξp : TINT_DEF_00003_Tag P := ⟨t, ht_mem⟩
    refine ⟨ξp, ?_, (TINT_PRO_00009_darboux_bounds hbd P ξp).2.2.1⟩
    have hterm : ∀ k : Fin P.n,
        TINT_DEF_00004_subSup f P k * P.width k - η / (P.n : ℝ) < f (ξp.ξ k) * P.width k := by
      intro k
      have hmul := mul_lt_mul_of_pos_right (ht_gt k) (P.width_pos k)
      have hcan : (TINT_DEF_00004_subSup f P k - η / ((P.n : ℝ) * P.width k)) * P.width k =
          TINT_DEF_00004_subSup f P k * P.width k - η / (P.n : ℝ) := by
        have hw : P.width k ≠ 0 := ne_of_gt (P.width_pos k)
        field_simp [hw, ne_of_gt hPn_pos]
      rw [hcan] at hmul
      exact hmul
    have hsum := Finset.sum_lt_sum_of_nonempty hne_univ (fun k _ => hterm k)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
    have hcan : (P.n : ℝ) * (η / (P.n : ℝ)) = η := by field_simp [ne_of_gt hPn_pos]
    rw [hcan] at hsum
    exact hsum

/-- `TINT-LEM-00004` Parte (2) — Estimación de Darboux por malla pequeña:
si `|f| ≤ K` en `[a, b]` (`K ≥ 0`), `Q` es una partición fija con `m = Q.n` subintervalos
y `‖P‖ < δ` (`δ > 0`), entonces
`S(f, P) ≤ S(f, Q) + 2 K (m - 1) δ` y `s(f, Q) - 2 K (m - 1) δ ≤ s(f, P)`. -/
theorem TINT_LEM_00004_small_mesh_stability
    {a b K : ℝ} {hab : a < b} {f : ℝ → ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K)
    (Q P : TINT_DEF_00003_Partition a b hab) {δ : ℝ} (hδ : 0 < δ) (hP : P.mesh < δ) :
    TINT_DEF_00004_upperSum f P ≤ TINT_DEF_00004_upperSum f Q + 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ ∧
    TINT_DEF_00004_lowerSum f Q - 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ ≤ TINT_DEF_00004_lowerSum f P := by
  classical
  have hbd := bdd_of_abs_le hK
  let Pstar := TINT_LEM_00003_commonRefinement P Q
  have hRefP : P.Refines Pstar := Finset.subset_union_left
  have hRefQ : Q.Refines Pstar := Finset.subset_union_right
  have hmonoQ := TINT_PRO_00009_refinement_mono hbd hRefQ
  -- Subintervalos de P que contienen algún nodo de Q en su interior abierto
  let B : Finset (Fin P.n) :=
    Finset.univ.filter (fun k => ∃ y ∈ Q.nodes, P.leftPt k < y ∧ y < P.rightPt k)
  -- Acotar |B| ≤ Q.n - 1 mediante inyección en los nodos interiores de Q
  have hB_card : B.card ≤ Q.n - 1 := by
    let Qint : Finset ℝ := (Q.nodes.erase a).erase b
    have hQint_card : Qint.card = Q.n - 1 := by
      have hb_mem : b ∈ Q.nodes.erase a :=
        Finset.mem_erase.mpr ⟨ne_of_gt hab, Q.right_mem⟩
      have h1 : Qint.card = (Q.nodes.erase a).card - 1 := Finset.card_erase_of_mem hb_mem
      have h2 : (Q.nodes.erase a).card = Q.nodes.card - 1 := Finset.card_erase_of_mem Q.left_mem
      have hcard := Q.card_eq
      omega
    have hex_y : ∀ k : Fin P.n, k ∈ B → ∃ y ∈ Qint, P.leftPt k < y ∧ y < P.rightPt k := by
      intro k hk
      obtain ⟨y, hyQ, h1, h2⟩ := (Finset.mem_filter.mp hk).2
      have hL : a ≤ P.leftPt k := (P.subset_Icc _ (P.pts_mem k.castSucc)).1
      have hR : P.rightPt k ≤ b := (P.subset_Icc _ (P.pts_mem k.succ)).2
      have hy_int : y ∈ Qint :=
        Finset.mem_erase.mpr ⟨by linarith, Finset.mem_erase.mpr ⟨by linarith, hyQ⟩⟩
      exact ⟨y, hy_int, h1, h2⟩
    let φ : Fin P.n → ℝ := fun k => if hk : k ∈ B then (hex_y k hk).choose else a
    have hφ_maps : ∀ k ∈ B, φ k ∈ Qint := by
      intro k hk
      dsimp only [φ]
      rw [dif_pos hk]
      exact (hex_y k hk).choose_spec.1
    have hφ_inj : Set.InjOn φ (B : Set (Fin P.n)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁' : k₁ ∈ B := hk₁
      have hk₂' : k₂ ∈ B := hk₂
      dsimp only [φ] at heq
      rw [dif_pos hk₁', dif_pos hk₂'] at heq
      have hs₁ := (hex_y k₁ hk₁').choose_spec.2
      have hs₂ := (hex_y k₂ hk₂').choose_spec.2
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
    rw [← hQint_card]
    exact Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  -- Para todo k ∉ B, cada subintervalo de P* en la fibra de k coincide exactamente con [x_{k-1}, x_k]
  have hnotB_eq : ∀ k : Fin P.n, k ∉ B →
      ∀ j : Fin Pstar.n, TINT_LEM_00003_coverIdx hRefP j = k →
        Pstar.leftPt j = P.leftPt k ∧ Pstar.rightPt j = P.rightPt k := by
    intro k hk j hj
    have hspec := TINT_LEM_00003_coverIdx_spec hRefP j
    rw [hj] at hspec
    have hnoPstar : ∀ y ∈ Pstar.nodes, ¬ (P.leftPt k < y ∧ y < P.rightPt k) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hPmem | hQmem
      · exact P.no_node_strictly_between k hPmem
      · intro hbtwn
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hQmem, hbtwn⟩)
    have hL : Pstar.leftPt j = P.leftPt k := by
      rcases eq_or_lt_of_le hspec.1 with h | hlt
      · exact h.symm
      · exfalso
        exact hnoPstar (Pstar.leftPt j) (Pstar.pts_mem j.castSucc)
          ⟨hlt, lt_of_lt_of_le (Pstar.leftPt_lt_rightPt j) hspec.2⟩
    have hR : Pstar.rightPt j = P.rightPt k := by
      rcases eq_or_lt_of_le hspec.2 with h | hlt
      · exact h
      · exfalso
        exact hnoPstar (Pstar.rightPt j) (Pstar.pts_mem j.succ)
          ⟨lt_of_le_of_lt hspec.1 (Pstar.leftPt_lt_rightPt j), hlt⟩
    exact ⟨hL, hR⟩
  -- Suma de anchuras de la fibra de k en P* es P.width k
  have hfiber_width : ∀ k : Fin P.n,
      (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k), Pstar.width j) =
        P.width k := by
    intro k
    have hreg := TINT_LEM_00003_sum_regroup hRefP (fun i : Fin P.n => if i = k then (1 : ℝ) else 0)
    have hlhs : (∑ i : Fin P.n, (if i = k then (1 : ℝ) else 0) * P.width i) = P.width k := by
      simp
    rw [hlhs] at hreg
    rw [hreg]
    have hfilter : (∑ j : Fin Pstar.n,
        (if TINT_LEM_00003_coverIdx hRefP j = k then (1 : ℝ) else 0) * Pstar.width j) =
        ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k), Pstar.width j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> ring
    exact hfilter.symm
  -- Cotas de extremos locales entre -K y K
  have hsubInf_ge : ∀ (R : TINT_DEF_00003_Partition a b hab) (i : Fin R.n),
      -K ≤ TINT_DEF_00004_subInf f R i := by
    intro R i
    refine le_csInf (image_sub_nonempty f R i) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hbd x (R.subinterval_subset_Icc i hx)).1
  have hsubSup_le : ∀ (R : TINT_DEF_00003_Partition a b hab) (i : Fin R.n),
      TINT_DEF_00004_subSup f R i ≤ K := by
    intro R i
    refine csSup_le (image_sub_nonempty f R i) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hbd x (R.subinterval_subset_Icc i hx)).2
  have hsubInf_le_subSup : ∀ (R : TINT_DEF_00003_Partition a b hab) (i : Fin R.n),
      TINT_DEF_00004_subInf f R i ≤ TINT_DEF_00004_subSup f R i := by
    intro R i
    have h1 : TINT_DEF_00004_subInf f R i ≤ f (R.leftPt i) :=
      csInf_le (image_sub_bddBelow hK R i) ⟨R.leftPt i, ⟨le_rfl, le_of_lt (R.leftPt_lt_rightPt i)⟩, rfl⟩
    have h2 : f (R.leftPt i) ≤ TINT_DEF_00004_subSup f R i :=
      le_csSup (image_sub_bddAbove hK R i) ⟨R.leftPt i, ⟨le_rfl, le_of_lt (R.leftPt_lt_rightPt i)⟩, rfl⟩
    exact le_trans h1 h2
  -- Parte superior: S(f, P) - S(f, P*) ≤ 2 K (Q.n - 1) δ
  have hdiff_up : TINT_DEF_00004_upperSum f P - TINT_DEF_00004_upperSum f Pstar ≤
      2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ := by
    unfold TINT_DEF_00004_upperSum
    rw [TINT_LEM_00003_sum_regroup hRefP (fun k => TINT_DEF_00004_subSup f P k),
        ← Finset.sum_sub_distrib,
        ← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRefP)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfiber_le : ∀ k : Fin P.n,
        (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
            (TINT_DEF_00004_subSup f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j -
              TINT_DEF_00004_subSup f Pstar j * Pstar.width j)) ≤
          if k ∈ B then 2 * K * δ else 0 := by
      intro k
      by_cases hk : k ∈ B
      · rw [if_pos hk]
        calc
          (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
              (TINT_DEF_00004_subSup f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j -
                TINT_DEF_00004_subSup f Pstar j * Pstar.width j))
            ≤ ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
                (2 * K) * Pstar.width j := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hjk : TINT_LEM_00003_coverIdx hRefP j = k := (Finset.mem_filter.mp hj).2
              rw [hjk]
              have h1 := hsubSup_le P k
              have h2 := le_trans (hsubInf_ge Pstar j) (hsubInf_le_subSup Pstar j)
              have hw := le_of_lt (Pstar.width_pos j)
              nlinarith
          _ = (2 * K) * ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
                Pstar.width j := by rw [← Finset.mul_sum]
          _ = (2 * K) * P.width k := by rw [hfiber_width k]
          _ ≤ 2 * K * δ := by
              have hw : P.width k ≤ δ := le_of_lt (lt_of_le_of_lt (P.width_le_mesh k) hP)
              nlinarith
      · rw [if_neg hk]
        have hzero : ∀ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
            TINT_DEF_00004_subSup f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j -
              TINT_DEF_00004_subSup f Pstar j * Pstar.width j = 0 := by
          intro j hj
          have hjk : TINT_LEM_00003_coverIdx hRefP j = k := (Finset.mem_filter.mp hj).2
          have heq := hnotB_eq k hk j hjk
          rw [hjk]
          have hsup_eq : TINT_DEF_00004_subSup f Pstar j = TINT_DEF_00004_subSup f P k := by
            unfold TINT_DEF_00004_subSup
            rw [heq.1, heq.2]
          rw [hsup_eq, sub_self]
        rw [Finset.sum_eq_zero hzero]
    calc
      (∑ k : Fin P.n, ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
          (TINT_DEF_00004_subSup f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j -
            TINT_DEF_00004_subSup f Pstar j * Pstar.width j))
        ≤ ∑ k : Fin P.n, (if k ∈ B then 2 * K * δ else 0) :=
          Finset.sum_le_sum (fun k _ => hfiber_le k)
      _ = (B.card : ℝ) * (2 * K * δ) := by
          have hfiltB : Finset.univ.filter (fun k : Fin P.n => k ∈ B) = B := by ext k; simp
          rw [← Finset.sum_filter, hfiltB, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q.n - 1 : ℕ) : ℝ) * (2 * K * δ) := by
          have hcast : (B.card : ℝ) ≤ ((Q.n - 1 : ℕ) : ℝ) := by exact_mod_cast hB_card
          exact mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ := by ring
  -- Parte inferior: s(f, P*) - s(f, P) ≤ 2 K (Q.n - 1) δ
  have hdiff_lo : TINT_DEF_00004_lowerSum f Pstar - TINT_DEF_00004_lowerSum f P ≤
      2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ := by
    unfold TINT_DEF_00004_lowerSum
    rw [TINT_LEM_00003_sum_regroup hRefP (fun k => TINT_DEF_00004_subInf f P k),
        ← Finset.sum_sub_distrib,
        ← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRefP)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfiber_le : ∀ k : Fin P.n,
        (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
            (TINT_DEF_00004_subInf f Pstar j * Pstar.width j -
              TINT_DEF_00004_subInf f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j)) ≤
          if k ∈ B then 2 * K * δ else 0 := by
      intro k
      by_cases hk : k ∈ B
      · rw [if_pos hk]
        calc
          (∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
              (TINT_DEF_00004_subInf f Pstar j * Pstar.width j -
                TINT_DEF_00004_subInf f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j))
            ≤ ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
                (2 * K) * Pstar.width j := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hjk : TINT_LEM_00003_coverIdx hRefP j = k := (Finset.mem_filter.mp hj).2
              rw [hjk]
              have h1 := le_trans (hsubInf_le_subSup Pstar j) (hsubSup_le Pstar j)
              have h2 := hsubInf_ge P k
              have hw := le_of_lt (Pstar.width_pos j)
              nlinarith
          _ = (2 * K) * ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
                Pstar.width j := by rw [← Finset.mul_sum]
          _ = (2 * K) * P.width k := by rw [hfiber_width k]
          _ ≤ 2 * K * δ := by
              have hw : P.width k ≤ δ := le_of_lt (lt_of_le_of_lt (P.width_le_mesh k) hP)
              nlinarith
      · rw [if_neg hk]
        have hzero : ∀ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
            TINT_DEF_00004_subInf f Pstar j * Pstar.width j -
              TINT_DEF_00004_subInf f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j = 0 := by
          intro j hj
          have hjk : TINT_LEM_00003_coverIdx hRefP j = k := (Finset.mem_filter.mp hj).2
          have heq := hnotB_eq k hk j hjk
          rw [hjk]
          have hinf_eq : TINT_DEF_00004_subInf f Pstar j = TINT_DEF_00004_subInf f P k := by
            unfold TINT_DEF_00004_subInf
            rw [heq.1, heq.2]
          rw [hinf_eq, sub_self]
        rw [Finset.sum_eq_zero hzero]
    calc
      (∑ k : Fin P.n, ∑ j ∈ Finset.univ.filter (fun j => TINT_LEM_00003_coverIdx hRefP j = k),
          (TINT_DEF_00004_subInf f Pstar j * Pstar.width j -
            TINT_DEF_00004_subInf f P (TINT_LEM_00003_coverIdx hRefP j) * Pstar.width j))
        ≤ ∑ k : Fin P.n, (if k ∈ B then 2 * K * δ else 0) :=
          Finset.sum_le_sum (fun k _ => hfiber_le k)
      _ = (B.card : ℝ) * (2 * K * δ) := by
          have hfiltB : Finset.univ.filter (fun k : Fin P.n => k ∈ B) = B := by ext k; simp
          rw [← Finset.sum_filter, hfiltB, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q.n - 1 : ℕ) : ℝ) * (2 * K * δ) := by
          have hcast : (B.card : ℝ) ≤ ((Q.n - 1 : ℕ) : ℝ) := by exact_mod_cast hB_card
          exact mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ := by ring
  constructor <;> linarith [hmonoQ.1, hmonoQ.2.2]

/-! ## `TINT-THM-00007` — Teorema 2.3.7: Equivalencia entre Darboux y sumas etiquetadas de Riemann -/

/-- `TINT-THM-00007` (Teorema 2.3.7 — Equivalencia entre Darboux y sumas etiquetadas de Riemann):
para cualquier función `f : ℝ → ℝ` y cualquier `I : ℝ`, `f ∈ ℛ([a, b])` con `∫_a^b f = I`
equivale a la convergencia de todas las sumas etiquetadas `R(f, P, ξ)` hacia `I` cuando `‖P‖ → 0`. -/
theorem TINT_THM_00007_darboux_iff_riemann
    {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (I : ℝ) :
    (f ∈ TINT_NOT_00002_RiemannSet hab ∧ TINT_NOT_00002_integral hab f = I) ↔
      ∀ ε > 0, ∃ δ > 0,
        ∀ (P : TINT_DEF_00003_Partition a b hab) (ξ : TINT_DEF_00003_Tag P),
          P.mesh < δ → |TINT_DEF_00003_riemannSum f P ξ - I| < ε := by
  constructor
  · -- (1) → (2)
    rintro ⟨hf, hI⟩ ε hε
    obtain ⟨m, M, hbd⟩ := hf.1
    let K : ℝ := max |m| |M|
    have hK0 : 0 ≤ K := le_trans (abs_nonneg m) (le_max_left _ _)
    have hK : ∀ x ∈ Set.Icc a b, |f x| ≤ K := by
      intro x hx
      have hfx := hbd x hx
      rw [abs_le]
      constructor
      · have h1 : -|m| ≤ m := neg_abs_le m
        have h2 : |m| ≤ K := le_max_left _ _
        linarith
      · have h1 : M ≤ |M| := le_abs_self M
        have h2 : |M| ≤ K := le_max_right _ _
        linarith
    obtain ⟨Q, hQ⟩ := (TINT_THM_00006_darboux_criterion hab hbd).mp hf (ε / 2) (half_pos hε)
    have hord := TINT_DEF_00005_lower_le_upper hab hbd
    have hsQ_le_I : TINT_DEF_00004_lowerSum f Q ≤ I := by
      rw [← hI]; exact hord.1 Q
    have hI_le_SQ : I ≤ TINT_DEF_00004_upperSum f Q := by
      rw [← hI, TINT_NOT_00002_integral_eq_upper hf]; exact hord.2.1 Q
    let δ : ℝ := ε / (4 * K * ((Q.n - 1 : ℕ) : ℝ) + 1)
    have hden_pos : 0 < 4 * K * ((Q.n - 1 : ℕ) : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos hε hden_pos
    have herr_lt : 2 * K * ((Q.n - 1 : ℕ) : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have h1 : 2 * K * ((Q.n - 1 : ℕ) : ℝ) * (ε / (4 * K * ((Q.n - 1 : ℕ) : ℝ) + 1)) =
          (2 * K * ((Q.n - 1 : ℕ) : ℝ) * ε) / (4 * K * ((Q.n - 1 : ℕ) : ℝ) + 1) := by ring
      rw [h1, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    refine ⟨δ, hδ, fun P ξ hP => ?_⟩
    have hstab := TINT_LEM_00004_small_mesh_stability hK0 hK Q P hδ hP
    have hbounds := TINT_PRO_00009_darboux_bounds hbd P ξ
    rw [abs_lt]
    constructor <;> linarith [hQ, hsQ_le_I, hI_le_SQ, herr_lt, hstab.1, hstab.2,
      hbounds.2.1, hbounds.2.2.1]
  · -- (2) → (1)
    intro hRiem
    -- Paso 1: Acotación automática de f en [a, b]
    have hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ K := by
      obtain ⟨δ₁, hδ₁, h1⟩ := hRiem 1 zero_lt_one
      obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt hab hδ₁
      let E := TINT_LEM_00003_equidistant hab n hn
      have hEw := (TINT_LEM_00003_equidistant_mesh hab n hn).2.1
      have hμ_pos : 0 < (b - a) / (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
        exact div_pos (sub_pos.mpr hab) hn_pos
      let ξ0 := TINT_DEF_00003_leftTag E
      let C0 : ℝ := ∑ k : Fin E.n, |f (ξ0.ξ k)| * E.width k
      have hC0_nonneg : 0 ≤ C0 :=
        Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (le_of_lt (E.width_pos k)))
      refine ⟨(2 + C0) / ((b - a) / (n : ℝ)), by positivity, fun t ht => ?_⟩
      -- Hallar un subintervalo j de E que contenga a t
      let S : Finset (Fin E.n) := Finset.univ.filter (fun k => t ≤ E.rightPt k)
      have hS_ne : S.Nonempty := by
        let klast : Fin E.n := ⟨E.n - 1, by have := E.n_pos; omega⟩
        refine ⟨klast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hkl : klast.succ = Fin.last E.n := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_last, klast]
          have := E.n_pos; omega
        change t ≤ E.pts klast.succ
        rw [hkl, E.pts_last]
        exact ht.2
      let j : Fin E.n := S.min' hS_ne
      have hj_right : t ≤ E.rightPt j := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
      have hj_left : E.leftPt j ≤ t := by
        by_cases hj0 : j.val = 0
        · have hj_eq : j.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
          change E.pts j.castSucc ≤ t
          rw [hj_eq, E.pts_zero]
          exact ht.1
        · let jprev : Fin E.n := ⟨j.val - 1, by omega⟩
          have hjprev_lt : jprev < j := by change j.val - 1 < j.val; omega
          have hjprev_not : jprev ∉ S := fun hmem =>
            not_lt_of_ge (Finset.min'_le S jprev hmem) hjprev_lt
          have hgt : E.rightPt jprev < t := by
            by_contra hle; push Not at hle
            exact hjprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have hidx : jprev.succ = j.castSucc :=
            Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, jprev]; omega)
          change E.pts j.castSucc ≤ t
          rw [← hidx]
          exact le_of_lt hgt
      -- Reemplazar únicamente la etiqueta j-ésima por t
      let ξt : TINT_DEF_00003_Tag E :=
        ⟨fun k => if k = j then t else ξ0.ξ k, fun k => by
          by_cases hk : k = j
          · subst hk; rw [if_pos rfl]; exact ⟨hj_left, hj_right⟩
          · rw [if_neg hk]; exact ξ0.mem_sub k⟩
      have hdiff_sum :
          TINT_DEF_00003_riemannSum f E ξt - TINT_DEF_00003_riemannSum f E ξ0 =
            (f t - f (ξ0.ξ j)) * E.width j := by
        unfold TINT_DEF_00003_riemannSum
        rw [← Finset.sum_sub_distrib]
        have honly : ∀ k : Fin E.n,
            f (ξt.ξ k) * E.width k - f (ξ0.ξ k) * E.width k =
              if k = j then (f t - f (ξ0.ξ j)) * E.width j else 0 := by
          intro k
          by_cases hk : k = j
          · subst hk; dsimp only [ξt]; rw [if_pos rfl, if_pos rfl]; ring
          · dsimp only [ξt]; rw [if_neg hk, if_neg hk]; ring
        simp [honly]
      have hR0 := h1 E ξ0 hmesh
      have hRt := h1 E ξt hmesh
      have hj_le_C0 : |f (ξ0.ξ j)| * E.width j ≤ C0 := by
        dsimp only [C0]
        exact Finset.single_le_sum (f := fun k : Fin E.n => |f (ξ0.ξ k)| * E.width k)
          (fun k _ => mul_nonneg (abs_nonneg _) (le_of_lt (E.width_pos k)))
          (Finset.mem_univ j)
      have hft_mul : |f t| * E.width j ≤ 2 + C0 := by
        have hid : f t * E.width j =
            (TINT_DEF_00003_riemannSum f E ξt - I) + (I - TINT_DEF_00003_riemannSum f E ξ0) +
              f (ξ0.ξ j) * E.width j := by linarith [hdiff_sum]
        have habs_l : |f t| * E.width j = |f t * E.width j| := by
          rw [abs_mul, abs_of_pos (E.width_pos j)]
        rw [habs_l, hid]
        have htri1 := abs_add_le
          ((TINT_DEF_00003_riemannSum f E ξt - I) + (I - TINT_DEF_00003_riemannSum f E ξ0))
          (f (ξ0.ξ j) * E.width j)
        have htri2 := abs_add_le
          (TINT_DEF_00003_riemannSum f E ξt - I) (I - TINT_DEF_00003_riemannSum f E ξ0)
        have hsym : |I - TINT_DEF_00003_riemannSum f E ξ0| =
            |TINT_DEF_00003_riemannSum f E ξ0 - I| := abs_sub_comm _ _
        have hfj : |f (ξ0.ξ j) * E.width j| = |f (ξ0.ξ j)| * E.width j := by
          rw [abs_mul, abs_of_pos (E.width_pos j)]
        linarith
      rw [hEw j] at hft_mul
      exact (le_div_iff₀ hμ_pos).mpr hft_mul
    obtain ⟨K, _, hK⟩ := hbdd
    have hbd := bdd_of_abs_le hK
    -- Paso 2: Criterio de Darboux e igualdad con I
    have hclose_all : ∀ ε > 0,
        ∃ P : TINT_DEF_00003_Partition a b hab,
          I - ε / 2 < TINT_DEF_00004_lowerSum f P ∧
          TINT_DEF_00004_upperSum f P < I + ε / 2 := by
      intro ε hε
      obtain ⟨δ, hδ, hspec⟩ := hRiem (ε / 4) (by linarith)
      obtain ⟨n, hn, _, hmesh⟩ := TINT_LEM_00003_exists_equidistant_mesh_lt hab hδ
      let E := TINT_LEM_00003_equidistant hab n hn
      obtain ⟨⟨ξm, _, hξm_lt⟩, ⟨ξp, hξp_gt, _⟩⟩ :=
        TINT_LEM_00004_tag_approx hK E (by linarith : (0 : ℝ) < ε / 4)
      have hm_c := hspec E ξm hmesh
      have hp_c := hspec E ξp hmesh
      rw [abs_lt] at hm_c hp_c
      exact ⟨E, by linarith, by linarith⟩
    have hf_int : f ∈ TINT_NOT_00002_RiemannSet hab := by
      rw [TINT_THM_00006_darboux_criterion hab hbd]
      intro ε hε
      obtain ⟨P, h1, h2⟩ := hclose_all ε hε
      exact ⟨P, by linarith⟩
    have hI_eq : TINT_NOT_00002_integral hab f = I := by
      by_contra hne
      have hpos : 0 < |TINT_NOT_00002_integral hab f - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨P, h1, h2⟩ := hclose_all _ hpos
      have hord := TINT_DEF_00005_lower_le_upper hab hbd
      have hlow : TINT_DEF_00004_lowerSum f P ≤ TINT_NOT_00002_integral hab f := hord.1 P
      have hup : TINT_NOT_00002_integral hab f ≤ TINT_DEF_00004_upperSum f P := by
        rw [TINT_NOT_00002_integral_eq_upper hf_int]; exact hord.2.1 P
      have habs : |TINT_NOT_00002_integral hab f - I| < |TINT_NOT_00002_integral hab f - I| := by
        rw [abs_lt]
        constructor <;> linarith
      exact lt_irrefl _ habs
    exact ⟨hf_int, hI_eq⟩

end TratadoIntegracion.Chapter2.RiemannEquiv
