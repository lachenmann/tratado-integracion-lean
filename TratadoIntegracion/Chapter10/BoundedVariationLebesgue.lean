import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter3.RiemannStieltjes
import TratadoIntegracion.Chapter4.Volterra
import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter8.RealPowersLp
import TratadoIntegracion.Chapter9.MonotoneDifferentiation

/-!
# Capítulo 10, Sección 10.2 — Variación acotada `BV([a, b])` bajo la luz de Lebesgue

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro nodos de §10.2 de
`TINT-C10 v1.0.0` (100 % libre de elección plena y de elección dependiente, sin importar el
conjunto no medible del Capítulo 5 ni atajos externos):

- `TINT-DEF-00044` (`choice-use: none`): Variación acumulada `T_f`, variaciones positiva y
  negativa `P_f, N_f`, espacio `BV([a, b])` normalizado a `0` fuera de `[a, b]` y norma `‖f‖_{BV}`.
- `TINT-PRO-00049` (`choice-use: none`): Descomposición mínima de Jordan, continuidad puntual
  y límites laterales con discontinuidades numerables, álgebra normada y completitud de Banach.
- `TINT-THM-00054` (`choice-use: AC_omega`): Diferenciabilidad `λ₁`-c.t.p. de toda `f ∈ BV([a, b])`,
  integrabilidad de `f'`, identidad `T_f' = |f'|` c.t.p. vía Fubini 1915 y cota `∫ |f'| ≤ V_a^b(f)`.
- `TINT-CEX-00027` (`choice-use: none`): `x sin(π / x)` continua en `[0, 1]` pero no en `BV([0, 1])`.
-/

namespace TratadoIntegracion.Chapter10.BoundedVariationLebesgue

open Filter Topology
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter4.Volterra
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter8.RealPowersLp
open TratadoIntegracion.Chapter9.MonotoneDifferentiation

/-! ## `TINT-DEF-00044` — Variación acumulada, variaciones positiva y negativa y norma `BV` -/

/-- `TINT-DEF-00044` (Parte 1): Función de variación acumulada `T_f(x) := V_a^x(f)`
(con `T_f(a) = 0`). -/
noncomputable def TINT_DEF_00044_varCum (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  TINT_DEF_00011_totalVar a x f

/-- `TINT-DEF-00044` (Parte 2a): Variación positiva `P_f(x) := (T_f(x) + f(x) - f(a)) / 2`. -/
noncomputable def TINT_DEF_00044_posVar (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (TINT_DEF_00044_varCum a f x + f x - f a) / 2

/-- `TINT-DEF-00044` (Parte 2b): Variación negativa `N_f(x) := (T_f(x) - (f(x) - f(a))) / 2`. -/
noncomputable def TINT_DEF_00044_negVar (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (TINT_DEF_00044_varCum a f x - (f x - f a)) / 2

/-- `TINT-DEF-00044` (Parte 3a): Norma `‖f‖_{BV} := |f(a)| + V_a^b(f)`. -/
noncomputable def TINT_DEF_00044_bvNorm (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  |f a| + TINT_DEF_00011_totalVar a b f

/-- `TINT-DEF-00044` (Parte 3b): Subtipo `BV([a, b])` de funciones de variación acotada en
`[a, b]`, normalizadas a `0` fuera de `[a, b]` para garantizar separación exacta de la norma. -/
def TINT_DEF_00044_BVSpace (a b : ℝ) (hab : a < b) : Type :=
  { f : ℝ → ℝ // TINT_DEF_00011_IsBV hab f ∧ ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0 }

/-! ### Auxiliares elementales de variación total -/

private lemma partition_pts_zero {u v : ℝ} {huv : u < v} (P : TINT_DEF_00003_Partition u v huv) :
    P.pts ⟨0, by omega⟩ = u := by
  have hmem := P.pts_mem ⟨0, by omega⟩
  have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
    change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
    exact Finset.range_orderEmbOfFin P.nodes P.card_eq
  obtain ⟨i, hi⟩ : ∃ i : Fin (P.n + 1), P.pts i = u := by
    have : u ∈ Set.range P.pts := by rw [hrange]; exact P.left_mem
    exact this
  have hle := P.pts.monotone (show (⟨0, by omega⟩ : Fin (P.n + 1)) ≤ i from Nat.zero_le _)
  exact le_antisymm (by rwa [hi] at hle) (P.subset_Icc _ hmem).1

private lemma partition_pts_last {u v : ℝ} {huv : u < v} (P : TINT_DEF_00003_Partition u v huv) :
    P.pts ⟨P.n, by omega⟩ = v := by
  have hmem := P.pts_mem ⟨P.n, by omega⟩
  have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
    change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
    exact Finset.range_orderEmbOfFin P.nodes P.card_eq
  obtain ⟨i, hi⟩ : ∃ i : Fin (P.n + 1), P.pts i = v := by
    have : v ∈ Set.range P.pts := by rw [hrange]; exact P.right_mem
    exact this
  have hle := P.pts.monotone (show i ≤ (⟨P.n, by omega⟩ : Fin (P.n + 1)) from Nat.le_of_lt_succ i.isLt)
  exact le_antisymm (P.subset_Icc _ hmem).2 (by rwa [hi] at hle)

private lemma partition_mem_pts {u v : ℝ} {huv : u < v} (P : TINT_DEF_00003_Partition u v huv)
    {z : ℝ} (hz : z ∈ P.nodes) : ∃ i : Fin (P.n + 1), P.pts i = z := by
  have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
    change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
    exact Finset.range_orderEmbOfFin P.nodes P.card_eq
  have : z ∈ Set.range P.pts := by rw [hrange]; exact hz
  exact this

private lemma partition_pair_var {u v : ℝ} (huv : u < v) (f : ℝ → ℝ)
    (P : TINT_DEF_00003_Partition u v huv) (hnodes : P.nodes = {u, v}) :
    TINT_DEF_00011_partitionVar f P = |f v - f u| := by
  have hcard : P.nodes.card = 2 := by rw [hnodes, Finset.card_pair (ne_of_lt huv)]
  have hn : P.n = 1 := by dsimp [TINT_DEF_00003_Partition.n]; omega
  unfold TINT_DEF_00011_partitionVar
  have heq : (Finset.univ : Finset (Fin P.n)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
  rw [heq, Finset.sum_singleton]
  change |f (P.pts ⟨1, by omega⟩) - f (P.pts ⟨0, by omega⟩)| = |f v - f u|
  rw [partition_pts_zero P]
  have h1 : P.pts ⟨1, by omega⟩ = v := by
    simpa [hn] using partition_pts_last P
  rw [h1]

private lemma abs_sub_le_totalVar {u v : ℝ} (huv : u < v) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV huv f) :
    |f v - f u| ≤ TINT_DEF_00011_totalVar u v f := by
  let P0 : TINT_DEF_00003_Partition u v huv :=
    { nodes := {u, v}, left_mem := by simp, right_mem := by simp,
      subset_Icc := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨le_rfl, le_of_lt huv⟩
        · exact ⟨le_of_lt huv, le_rfl⟩ }
  rw [← partition_pair_var huv f P0 rfl]
  exact partitionVar_le_totalVar hf P0

private lemma totalVar_nn (u v : ℝ) (f : ℝ → ℝ) : 0 ≤ TINT_DEF_00011_totalVar u v f := by
  unfold TINT_DEF_00011_totalVar
  split_ifs with huv
  · by_cases hb : BddAbove (Set.range (TINT_DEF_00011_partitionVar (hab := huv) f))
    · let P0 := TINT_LEM_00003_equidistant huv 1 Nat.one_pos
      exact le_trans (partitionVar_nonneg f P0) (le_csSup hb ⟨P0, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb]
  · exact le_rfl

private lemma isBV_subinterval {a b u v : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : TINT_DEF_00011_IsBV hab f)
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    TINT_DEF_00011_IsBV huv f := by
  rcases eq_or_lt_of_le hau with rfl | hau'
  · rcases eq_or_lt_of_le hvb with rfl | hvb'
    · exact hf
    · exact (TINT_PRO_00018_interval_additivity huv hvb' hf).1
  · have h1 := (TINT_PRO_00018_interval_additivity hau' (lt_of_lt_of_le huv hvb) hf).2.1
    rcases eq_or_lt_of_le hvb with rfl | hvb'
    · exact h1
    · exact (TINT_PRO_00018_interval_additivity huv hvb' h1).1

private lemma varCum_sub_eq {a b u v : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : TINT_DEF_00011_IsBV hab f)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    TINT_DEF_00044_varCum a f v - TINT_DEF_00044_varCum a f u = TINT_DEF_00011_totalVar u v f := by
  unfold TINT_DEF_00044_varCum
  rcases eq_or_lt_of_le huv with rfl | huv'
  · rw [sub_self, TINT_DEF_00011_totalVar_self]
  · rcases eq_or_lt_of_le hau with rfl | hau'
    · rw [TINT_DEF_00011_totalVar_self, sub_zero]
    · have hsub := isBV_subinterval hab hf le_rfl (lt_trans hau' huv') hvb
      linarith [(TINT_PRO_00018_interval_additivity hau' huv' hsub).2.2]

private lemma partition_telescope {u v : ℝ} {huv : u < v}
    (P : TINT_DEF_00003_Partition u v huv) (φ : ℝ → ℝ) :
    ∑ k : Fin P.n, (φ (P.rightPt k) - φ (P.leftPt k)) = φ v - φ u := by
  have hs : ∀ m (hm : m ≤ P.n),
      ∑ k : Fin m, (φ (P.pts ⟨k.val + 1, by omega⟩) - φ (P.pts ⟨k.val, by omega⟩)) =
        φ (P.pts ⟨m, by omega⟩) - φ (P.pts ⟨0, by omega⟩) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]; ring
  have := hs P.n le_rfl
  rw [partition_pts_zero P, partition_pts_last P] at this
  exact this

private lemma totalVar_le_of_monotone_diff {u v : ℝ} (huv : u < v) {f g h : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc u v)) (hh : MonotoneOn h (Set.Icc u v))
    (heq : ∀ x ∈ Set.Icc u v, f x = g x - h x) :
    TINT_DEF_00011_totalVar u v f ≤ (g v - g u) + (h v - h u) := by
  rw [TINT_DEF_00011_totalVar, dif_pos huv]
  let P0 := TINT_LEM_00003_equidistant huv 1 Nat.one_pos
  refine csSup_le ⟨TINT_DEF_00011_partitionVar f P0, P0, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  unfold TINT_DEF_00011_partitionVar
  calc ∑ k : Fin P.n, |f (P.rightPt k) - f (P.leftPt k)|
      ≤ ∑ k : Fin P.n, ((g (P.rightPt k) - g (P.leftPt k)) + (h (P.rightPt k) - h (P.leftPt k))) :=
        Finset.sum_le_sum fun k _ => by
          have hl : P.leftPt k ∈ Set.Icc u v := P.subset_Icc _ (P.pts_mem ⟨k.val, by omega⟩)
          have hr : P.rightPt k ∈ Set.Icc u v := P.subset_Icc _ (P.pts_mem ⟨k.val + 1, by omega⟩)
          have hlr : P.leftPt k ≤ P.rightPt k := le_of_lt (P.leftPt_lt_rightPt k)
          rw [heq _ hr, heq _ hl,
              show g (P.rightPt k) - h (P.rightPt k) - (g (P.leftPt k) - h (P.leftPt k)) =
                (g (P.rightPt k) - g (P.leftPt k)) - (h (P.rightPt k) - h (P.leftPt k)) by ring]
          exact le_trans (abs_sub _ _)
            (by rw [abs_of_nonneg (sub_nonneg.mpr (hg hl hr hlr)),
                    abs_of_nonneg (sub_nonneg.mpr (hh hl hr hlr))])
    _ = ∑ k : Fin P.n, (g (P.rightPt k) - g (P.leftPt k)) +
        ∑ k : Fin P.n, (h (P.rightPt k) - h (P.leftPt k)) := Finset.sum_add_distrib
    _ = (g v - g u) + (h v - h u) := by rw [partition_telescope P g, partition_telescope P h]

private lemma partitionVar_refinement_le {u v : ℝ} {huv : u < v} (f : ℝ → ℝ)
    {P P' : TINT_DEF_00003_Partition u v huv} (hRef : P.Refines P') :
    TINT_DEF_00011_partitionVar f P ≤ TINT_DEF_00011_partitionVar f P' := by
  classical
  have hsum : ∀ (α : ℝ → ℝ) (k : Fin P.n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin P'.n => TINT_LEM_00003_coverIdx hRef j = k),
        (α (P'.rightPt j) - α (P'.leftPt j)) = α (P.rightPt k) - α (P.leftPt k) := by
    intro α k
    have hL : P.leftPt k ∈ P'.nodes := hRef (P.pts_mem ⟨k.val, by omega⟩)
    have hR : P.rightPt k ∈ P'.nodes := hRef (P.pts_mem ⟨k.val + 1, by omega⟩)
    obtain ⟨iL, hiL⟩ := partition_mem_pts P' hL
    obtain ⟨iR, hiR⟩ := partition_mem_pts P' hR
    have hiLR : iL.val < iR.val := by
      by_contra hn; push Not at hn
      have hge := P'.pts.monotone (show iR ≤ iL from hn)
      rw [hiL, hiR] at hge; linarith [P.leftPt_lt_rightPt k]
    have hfilt : Finset.univ.filter (fun j : Fin P'.n => TINT_LEM_00003_coverIdx hRef j = k) =
        Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iR.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcov := TINT_LEM_00003_coverIdx_spec hRef j
      constructor
      · intro hj; rw [hj] at hcov
        have h1 : P'.pts iL ≤ P'.pts ⟨j.val, by omega⟩ := by rw [hiL]; exact hcov.1
        have h2 : P'.pts ⟨j.val + 1, by omega⟩ ≤ P'.pts iR := by rw [hiR]; exact hcov.2
        exact ⟨P'.pts.le_iff_le.mp h1, P'.pts.le_iff_le.mp h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : P.leftPt k ≤ P'.leftPt j := by rw [← hiL]; exact P'.pts.monotone h1
        have h2' : P'.rightPt j ≤ P.rightPt k := by rw [← hiR]; exact P'.pts.monotone h2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle_p : P.rightPt (TINT_LEM_00003_coverIdx hRef j) ≤ P.leftPt k :=
            P.pts.monotone (show (⟨(TINT_LEM_00003_coverIdx hRef j).val + 1, by omega⟩ : Fin (P.n + 1)) ≤
              ⟨k.val, by omega⟩ from Nat.succ_le_of_lt hlt)
          linarith [hcov.2, P'.leftPt_lt_rightPt j]
        · have hle_p : P.rightPt k ≤ P.leftPt (TINT_LEM_00003_coverIdx hRef j) :=
            P.pts.monotone (show (⟨k.val + 1, by omega⟩ : Fin (P.n + 1)) ≤
              ⟨(TINT_LEM_00003_coverIdx hRef j).val, by omega⟩ from Nat.succ_le_of_lt hgt)
          linarith [hcov.1, P'.leftPt_lt_rightPt j]
    rw [hfilt]
    have htel : ∀ m (hm1 : iL.val ≤ m) (hm2 : m ≤ P'.n),
        ∑ j ∈ Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < m),
          (α (P'.rightPt j) - α (P'.leftPt j)) = α (P'.pts ⟨m, by omega⟩) - α (P'.pts iL) := by
      intro m hm1 hm2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
      induction d with
      | zero =>
        have hempty : Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iL.val + 0) = ∅ := by
          ext j; simp
        rw [hempty, Finset.sum_empty]; simp
      | succ d ih =>
        have hins : Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iL.val + (d + 1)) =
            insert ⟨iL.val + d, by omega⟩
              (Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iL.val + d)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨iL.val + d, by omega⟩ : Fin P'.n) ∉
            Finset.univ.filter (fun j : Fin P'.n => iL.val ≤ j.val ∧ j.val < iL.val + d) := by
          simp
        rw [hins, Finset.sum_insert hnot, ih (by omega) (by omega)]
        change (α (P'.pts ⟨iL.val + d + 1, by omega⟩) - α (P'.pts ⟨iL.val + d, by omega⟩)) +
          (α (P'.pts ⟨iL.val + d, by omega⟩) - α (P'.pts iL)) = _
        have : iL.val + (d + 1) = iL.val + d + 1 := by omega
        simp only [this]; ring
    rw [htel iR.val (le_of_lt hiLR) (Nat.le_of_lt_succ iR.isLt),
        show (⟨iR.val, by omega⟩ : Fin (P'.n + 1)) = iR from Fin.ext rfl, hiR, hiL]
  unfold TINT_DEF_00011_partitionVar
  rw [← Finset.sum_fiberwise_of_maps_to (g := TINT_LEM_00003_coverIdx hRef) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← hsum f k]
  exact Finset.abs_sum_le_sum_abs _ _

/-! ## `TINT-PRO-00049` — Descomposición mínima de Jordan, continuidad, álgebra y Banach -/

/-- `TINT-PRO-00049` (Parte 1): Descomposición mínima de Jordan sobre `[a, b]`. -/
theorem TINT_PRO_00049_jordan_minimal_decomp {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    MonotoneOn (TINT_DEF_00044_varCum a f) (Set.Icc a b) ∧
    MonotoneOn (TINT_DEF_00044_posVar a f) (Set.Icc a b) ∧
    MonotoneOn (TINT_DEF_00044_negVar a f) (Set.Icc a b) ∧
    TINT_DEF_00044_varCum a f a = 0 ∧
    TINT_DEF_00044_posVar a f a = 0 ∧
    TINT_DEF_00044_negVar a f a = 0 ∧
    (∀ x ∈ Set.Icc a b, f x - f a = TINT_DEF_00044_posVar a f x - TINT_DEF_00044_negVar a f x) ∧
    (∀ x ∈ Set.Icc a b, TINT_DEF_00044_varCum a f x = TINT_DEF_00044_posVar a f x + TINT_DEF_00044_negVar a f x) ∧
    (∀ g h : ℝ → ℝ, MonotoneOn g (Set.Icc a b) → MonotoneOn h (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, f x = g x - h x) →
      (∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
        TINT_DEF_00044_posVar a f v - TINT_DEF_00044_posVar a f u ≤ g v - g u ∧
        TINT_DEF_00044_negVar a f v - TINT_DEF_00044_negVar a f u ≤ h v - h u) ∧
      TINT_DEF_00011_totalVar a b f ≤ (g b - g a) + (h b - h a)) := by
  have hT_mono : MonotoneOn (TINT_DEF_00044_varCum a f) (Set.Icc a b) := fun u hu v hv huv => by
    have hd := varCum_sub_eq hab hf hu.1 huv hv.2
    linarith [totalVar_nn u v f]
  have hP_mono : MonotoneOn (TINT_DEF_00044_posVar a f) (Set.Icc a b) := fun u hu v hv huv => by
    unfold TINT_DEF_00044_posVar
    have hd := varCum_sub_eq hab hf hu.1 huv hv.2
    have hdiff : |f v - f u| ≤ TINT_DEF_00011_totalVar u v f := by
      rcases eq_or_lt_of_le huv with rfl | huv'
      · simp [TINT_DEF_00011_totalVar_self]
      · exact abs_sub_le_totalVar huv' (isBV_subinterval hab hf hu.1 huv' hv.2)
    linarith [(abs_le.mp hdiff).1]
  have hN_mono : MonotoneOn (TINT_DEF_00044_negVar a f) (Set.Icc a b) := fun u hu v hv huv => by
    unfold TINT_DEF_00044_negVar
    have hd := varCum_sub_eq hab hf hu.1 huv hv.2
    have hdiff : |f v - f u| ≤ TINT_DEF_00011_totalVar u v f := by
      rcases eq_or_lt_of_le huv with rfl | huv'
      · simp [TINT_DEF_00011_totalVar_self]
      · exact abs_sub_le_totalVar huv' (isBV_subinterval hab hf hu.1 huv' hv.2)
    linarith [(abs_le.mp hdiff).2]
  have hT0 : TINT_DEF_00044_varCum a f a = 0 := TINT_DEF_00011_totalVar_self a f
  have hP0 : TINT_DEF_00044_posVar a f a = 0 := by unfold TINT_DEF_00044_posVar; rw [hT0]; ring
  have hN0 : TINT_DEF_00044_negVar a f a = 0 := by unfold TINT_DEF_00044_negVar; rw [hT0]; ring
  refine ⟨hT_mono, hP_mono, hN_mono, hT0, hP0, hN0,
    fun x _ => by unfold TINT_DEF_00044_posVar TINT_DEF_00044_negVar; ring,
    fun x _ => by unfold TINT_DEF_00044_posVar TINT_DEF_00044_negVar; ring,
    fun g h hg hh heq => ⟨fun u hu v hv huv => ?_, totalVar_le_of_monotone_diff hab hg hh heq⟩⟩
  rcases eq_or_lt_of_le huv with rfl | huv'
  · simp
  · have htv := totalVar_le_of_monotone_diff huv'
      (hg.mono fun x hx => ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩)
      (hh.mono fun x hx => ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩)
      (fun x hx => heq x ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩)
    have hd := varCum_sub_eq hab hf hu.1 huv hv.2
    have hfv : f v - f u = (g v - g u) - (h v - h u) := by rw [heq v hv, heq u hu]; ring
    exact ⟨by unfold TINT_DEF_00044_posVar; linarith,
           by unfold TINT_DEF_00044_negVar; linarith⟩

/-- `TINT-PRO-00049` (Parte 2): Continuidad puntual de `T_f` equivalente a la de `f`,
existencia de límites laterales finitos y numerabilidad del conjunto de discontinuidades. -/
theorem TINT_PRO_00049_varCum_continuity_and_lateral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    (∀ x₀ ∈ Set.Icc a b,
      ContinuousWithinAt f (Set.Icc a b) x₀ ↔
        ContinuousWithinAt (TINT_DEF_00044_varCum a f) (Set.Icc a b) x₀) ∧
    (∀ x₀ ∈ Set.Icc a b,
      (x₀ ∈ Set.Ioc a b → ∃ L : ℝ, Tendsto f (nhdsWithin x₀ (Set.Ioo a x₀)) (nhds L)) ∧
      (x₀ ∈ Set.Ico a b → ∃ R : ℝ, Tendsto f (nhdsWithin x₀ (Set.Ioo x₀ b)) (nhds R))) ∧
    ({ x ∈ Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) x }).Countable := by
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have hT_cont_imp_f : ∀ x₀ ∈ Set.Icc a b,
      ContinuousWithinAt (TINT_DEF_00044_varCum a f) (Set.Icc a b) x₀ →
      ContinuousWithinAt f (Set.Icc a b) x₀ := fun x₀ hx₀ hTc => by
    rw [Metric.continuousWithinAt_iff] at hTc ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := hTc ε hε
    refine ⟨δ, hδ, fun x hx hd => ?_⟩
    rw [Real.dist_eq]
    have hdiff : |f x - f x₀| ≤ |TINT_DEF_00044_varCum a f x - TINT_DEF_00044_varCum a f x₀| := by
      rcases le_total x₀ x with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr (hJ.1 hx₀ hx hle)),
            varCum_sub_eq hab hf hx₀.1 hle hx.2]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simp [TINT_DEF_00011_totalVar_self]
        · exact abs_sub_le_totalVar hlt (isBV_subinterval hab hf hx₀.1 hlt hx.2)
      · rw [abs_sub_comm (f x), abs_sub_comm (TINT_DEF_00044_varCum a f x),
            abs_of_nonneg (sub_nonneg.mpr (hJ.1 hx hx₀ hle)),
            varCum_sub_eq hab hf hx.1 hle hx₀.2]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simp [TINT_DEF_00011_totalVar_self]
        · exact abs_sub_le_totalVar hlt (isBV_subinterval hab hf hx.1 hlt hx₀.2)
    exact lt_of_le_of_lt hdiff (by simpa [Real.dist_eq] using hδc hx hd)
  -- Continuidad por la derecha de `T_f` vía `TINT_LEM_00003_insertNode` + `sum_split_at_node`
  have hf_right : ∀ x₀ ∈ Set.Ico a b, ContinuousWithinAt f (Set.Icc a b) x₀ →
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Set.Icc a b, x₀ < y → y < x₀ + δ →
        TINT_DEF_00044_varCum a f y - TINT_DEF_00044_varCum a f x₀ < ε := by
    intro x₀ hx₀ hfc ε hε
    obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousWithinAt_iff.mp hfc (ε / 2) (by linarith)
    have hbvR : TINT_DEF_00011_IsBV hx₀.2 f := isBV_subinterval hab hf hx₀.1 hx₀.2 le_rfl
    have hlt_sup : TINT_DEF_00011_totalVar x₀ b f - ε / 2 <
        sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hx₀.2) f)) := by
      rw [TINT_DEF_00011_totalVar, dif_pos hx₀.2]; linarith
    let P0 := TINT_LEM_00003_equidistant hx₀.2 1 Nat.one_pos
    have hne : (Set.range (TINT_DEF_00011_partitionVar (hab := hx₀.2) f)).Nonempty := ⟨_, P0, rfl⟩
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup hne hlt_sup
    have hx1_gt : x₀ < P.pts ⟨1, by have := P.one_le_n; omega⟩ := by
      calc x₀ = P.pts ⟨0, by omega⟩ := (partition_pts_zero P).symm
        _ < P.pts ⟨1, by have := P.one_le_n; omega⟩ :=
          P.pts_strictMono (show (⟨0, by omega⟩ : Fin (P.n + 1)) < ⟨1, by have := P.one_le_n; omega⟩ from Nat.zero_lt_one)
    refine ⟨min δ₁ (P.pts ⟨1, by have := P.one_le_n; omega⟩ - x₀), lt_min hδ₁ (by linarith), fun y hy hxy hyd => ?_⟩
    have hy_lt_x1 : y < P.pts ⟨1, by have := P.one_le_n; omega⟩ := by
      linarith [min_le_right δ₁ (P.pts ⟨1, by have := P.one_le_n; omega⟩ - x₀)]
    have hy_lt_b : y < b := lt_of_lt_of_le hy_lt_x1 (P.subset_Icc _ (P.pts_mem ⟨1, by have := P.one_le_n; omega⟩)).2
    have hfy : |f y - f x₀| < ε / 2 := by
      have hd : dist y x₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left δ₁ (P.pts ⟨1, by have := P.one_le_n; omega⟩ - x₀)]
      simpa [Real.dist_eq] using hδ₁c hy hd
    let P' := TINT_LEM_00003_insertNode P hxy hy_lt_b
    have hyP' : y ∈ P'.nodes := Finset.mem_insert_self y P.nodes
    have hmonoP := partitionVar_refinement_le f (show P.Refines P' from Finset.subset_insert y P.nodes)
    have hsplit := (TINT_LEM_00003_sum_split_at_node hxy hy_lt_b P' hyP' (fun u v => |f v - f u|)).2.2
    have hL_nodes : (TINT_LEM_00003_restrictLeft hxy P' hyP').nodes = {x₀, y} := by
      ext z; simp only [TINT_LEM_00003_restrictLeft, Finset.mem_filter, P',
        TINT_LEM_00003_insertNode, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzP, hzy⟩
        · exact Or.inr rfl
        · obtain ⟨i, hi⟩ := partition_mem_pts P hzP
          have hi0 : i.val = 0 := by
            by_contra hne
            have hge := P.pts.monotone (show (⟨1, by have := P.one_le_n; omega⟩ : Fin (P.n + 1)) ≤ i from Nat.one_le_iff_ne_zero.mpr hne)
            rw [hi] at hge; linarith
          exact Or.inl (by rw [← hi, show i = ⟨0, by omega⟩ from Fin.ext hi0, partition_pts_zero P])
      · rintro (rfl | rfl)
        · exact ⟨Or.inr P.left_mem, le_of_lt hxy⟩
        · exact ⟨Or.inl rfl, le_rfl⟩
    have hL_val : TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictLeft hxy P' hyP') = |f y - f x₀| :=
      partition_pair_var hxy f _ hL_nodes
    have hR_le : TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictRight hy_lt_b P' hyP') ≤
        TINT_DEF_00011_totalVar y b f :=
      partitionVar_le_totalVar (isBV_subinterval hab hf hy.1 hy_lt_b le_rfl) _
    have hP_le : TINT_DEF_00011_partitionVar f P ≤ |f y - f x₀| + TINT_DEF_00011_totalVar y b f := by
      change TINT_DEF_00011_partitionVar f P' =
        TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictLeft hxy P' hyP') +
        TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictRight hy_lt_b P' hyP') at hsplit
      linarith
    have hadd := varCum_sub_eq hab hf hx₀.1 (le_of_lt hx₀.2) le_rfl
    have hadd2 := varCum_sub_eq hab hf hy.1 hy.2 le_rfl
    linarith
  -- Continuidad por la izquierda de `T_f` simétrica
  have hf_left : ∀ x₀ ∈ Set.Ioc a b, ContinuousWithinAt f (Set.Icc a b) x₀ →
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Set.Icc a b, x₀ - δ < y → y < x₀ →
        TINT_DEF_00044_varCum a f x₀ - TINT_DEF_00044_varCum a f y < ε := by
    intro x₀ hx₀ hfc ε hε
    obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousWithinAt_iff.mp hfc (ε / 2) (by linarith)
    have hbvL : TINT_DEF_00011_IsBV hx₀.1 f := isBV_subinterval hab hf le_rfl hx₀.1 hx₀.2
    have hlt_sup : TINT_DEF_00011_totalVar a x₀ f - ε / 2 <
        sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hx₀.1) f)) := by
      rw [TINT_DEF_00011_totalVar, dif_pos hx₀.1]; linarith
    let P0 := TINT_LEM_00003_equidistant hx₀.1 1 Nat.one_pos
    have hne : (Set.range (TINT_DEF_00011_partitionVar (hab := hx₀.1) f)).Nonempty := ⟨_, P0, rfl⟩
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup hne hlt_sup
    have hprev_lt : P.pts ⟨P.n - 1, by omega⟩ < x₀ := by
      calc P.pts ⟨P.n - 1, by omega⟩
          < P.pts ⟨P.n, by omega⟩ :=
            P.pts_strictMono (show (⟨P.n - 1, by omega⟩ : Fin (P.n + 1)) < ⟨P.n, by omega⟩ from
              Nat.sub_lt P.n_pos Nat.one_pos)
        _ = x₀ := partition_pts_last P
    refine ⟨min δ₁ (x₀ - P.pts ⟨P.n - 1, by omega⟩), lt_min hδ₁ (by linarith), fun y hy hdy hyx => ?_⟩
    have hy_gt : P.pts ⟨P.n - 1, by omega⟩ < y := by linarith [min_le_right δ₁ (x₀ - P.pts ⟨P.n - 1, by omega⟩)]
    have ha_lt_y : a < y := lt_of_le_of_lt (P.subset_Icc _ (P.pts_mem ⟨P.n - 1, by omega⟩)).1 hy_gt
    have hfy : |f x₀ - f y| < ε / 2 := by
      rw [abs_sub_comm]
      have hd : dist y x₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left δ₁ (x₀ - P.pts ⟨P.n - 1, by omega⟩)]
      simpa [Real.dist_eq] using hδ₁c hy hd
    let P' := TINT_LEM_00003_insertNode P ha_lt_y hyx
    have hyP' : y ∈ P'.nodes := Finset.mem_insert_self y P.nodes
    have hmonoP := partitionVar_refinement_le f (show P.Refines P' from Finset.subset_insert y P.nodes)
    have hsplit := (TINT_LEM_00003_sum_split_at_node ha_lt_y hyx P' hyP' (fun u v => |f v - f u|)).2.2
    have hR_nodes : (TINT_LEM_00003_restrictRight hyx P' hyP').nodes = {y, x₀} := by
      ext z; simp only [TINT_LEM_00003_restrictRight, Finset.mem_filter, P',
        TINT_LEM_00003_insertNode, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzP, hyz⟩
        · exact Or.inl rfl
        · obtain ⟨i, hi⟩ := partition_mem_pts P hzP
          have hin : i.val = P.n := by
            by_contra hne
            have hle_i : i ≤ ⟨P.n - 1, by omega⟩ := by change i.val ≤ P.n - 1; omega
            have hle := P.pts.monotone hle_i
            rw [hi] at hle; linarith
          exact Or.inr (by rw [← hi, show i = ⟨P.n, by omega⟩ from Fin.ext hin, partition_pts_last P])
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, le_rfl⟩
        · exact ⟨Or.inr P.right_mem, le_of_lt hyx⟩
    have hR_val : TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictRight hyx P' hyP') = |f x₀ - f y| :=
      partition_pair_var hyx f _ hR_nodes
    have hL_le : TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictLeft ha_lt_y P' hyP') ≤
        TINT_DEF_00011_totalVar a y f :=
      partitionVar_le_totalVar (isBV_subinterval hab hf le_rfl ha_lt_y hy.2) _
    have hP_le : TINT_DEF_00011_partitionVar f P ≤ TINT_DEF_00011_totalVar a y f + |f x₀ - f y| := by
      change TINT_DEF_00011_partitionVar f P' =
        TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictLeft ha_lt_y P' hyP') +
        TINT_DEF_00011_partitionVar f (TINT_LEM_00003_restrictRight hyx P' hyP') at hsplit
      linarith
    have heq : TINT_DEF_00044_varCum a f x₀ - TINT_DEF_00044_varCum a f y =
        TINT_DEF_00011_totalVar a x₀ f - TINT_DEF_00011_totalVar a y f := rfl
    rw [heq]; linarith
  refine ⟨fun x₀ hx₀ => ⟨fun hfc => ?_, hT_cont_imp_f x₀ hx₀⟩,
    fun x₀ hx₀ => ⟨fun hxIoc => ?_, fun hxIco => ?_⟩, ?_⟩
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hR : ∃ δR > 0, ∀ y ∈ Set.Icc a b, x₀ < y → y < x₀ + δR →
        |TINT_DEF_00044_varCum a f y - TINT_DEF_00044_varCum a f x₀| < ε := by
      rcases eq_or_lt_of_le hx₀.2 with rfl | hxlt
      · exact ⟨1, zero_lt_one, fun y hy hxy _ => (not_lt_of_ge hy.2 hxy).elim⟩
      · obtain ⟨δR, hδR, hδRc⟩ := hf_right x₀ ⟨hx₀.1, hxlt⟩ hfc ε hε
        exact ⟨δR, hδR, fun y hy hxy hyd => by
          rw [abs_of_nonneg (sub_nonneg.mpr (hJ.1 hx₀ hy (le_of_lt hxy)))]
          exact hδRc y hy hxy hyd⟩
    have hL : ∃ δL > 0, ∀ y ∈ Set.Icc a b, x₀ - δL < y → y < x₀ →
        |TINT_DEF_00044_varCum a f y - TINT_DEF_00044_varCum a f x₀| < ε := by
      rcases eq_or_lt_of_le hx₀.1 with rfl | hxgt
      · exact ⟨1, zero_lt_one, fun y hy _ hxy => (not_lt_of_ge hy.1 hxy).elim⟩
      · obtain ⟨δL, hδL, hδLc⟩ := hf_left x₀ ⟨hxgt, hx₀.2⟩ hfc ε hε
        exact ⟨δL, hδL, fun y hy hdy hyx => by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hJ.1 hy hx₀ (le_of_lt hyx)))]
          exact hδLc y hy hdy hyx⟩
    obtain ⟨δR, hδR, hRc⟩ := hR
    obtain ⟨δL, hδL, hLc⟩ := hL
    refine ⟨min δR δL, lt_min hδR hδL, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · exact hLc y hy (by linarith [(abs_lt.mp hd).1, min_le_right δR δL]) hlt
    · simpa using hε
    · exact hRc y hy hgt (by linarith [(abs_lt.mp hd).2, min_le_left δR δL])
  · have hPl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.1
    have hNl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.2.1
    refine ⟨f a + TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) x₀ -
      TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) x₀, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hPl.2.2.2.1 x₀ hxIoc (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, h2⟩ := hNl.2.2.2.1 x₀ hxIoc (ε / 2) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hlo1 : max (x₀ - δ1) a < y := max_lt (by linarith [(abs_lt.mp hd).1, min_le_left δ1 δ2]) hy.1
    have hlo2 : max (x₀ - δ2) a < y := max_lt (by linarith [(abs_lt.mp hd).1, min_le_right δ1 δ2]) hy.1
    have h1y := h1 y hlo1 hy.2
    have h2y := h2 y hlo2 hy.2
    let s1 := (max (x₀ - δ1) a + y) / 2
    let s2 := (max (x₀ - δ2) a + y) / 2
    have hs1_gt : max (x₀ - δ1) a < s1 := by dsimp [s1]; linarith
    have hs1_lt : s1 < y := by dsimp [s1]; linarith
    have hs2_gt : max (x₀ - δ2) a < s2 := by dsimp [s2]; linarith
    have hs2_lt : s2 < y := by dsimp [s2]; linarith
    have hy_I : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx₀.2⟩
    have hs1_I : s1 ∈ Set.Icc a b := ⟨le_trans (le_max_right _ _) (le_of_lt hs1_gt), le_trans (le_of_lt hs1_lt) hy_I.2⟩
    have hs2_I : s2 ∈ Set.Icc a b := ⟨le_trans (le_max_right _ _) (le_of_lt hs2_gt), le_trans (le_of_lt hs2_lt) hy_I.2⟩
    have hP_lo : TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) x₀ - ε / 2 < TINT_DEF_00044_posVar a f y :=
      lt_of_lt_of_le (h1 s1 hs1_gt (lt_of_lt_of_le hs1_lt (le_of_lt hy.2))).1
        (le_trans (hPl.2.1 s1 hs1_I y hy_I hs1_lt) (hPl.1 y hy_I).1)
    have hP_hi : TINT_DEF_00044_posVar a f y ≤ TINT_PRO_00046_leftLim a (TINT_DEF_00044_posVar a f) x₀ :=
      le_trans (hPl.1 y hy_I).2 h1y.2
    have hN_lo : TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) x₀ - ε / 2 < TINT_DEF_00044_negVar a f y :=
      lt_of_lt_of_le (h2 s2 hs2_gt (lt_of_lt_of_le hs2_lt (le_of_lt hy.2))).1
        (le_trans (hNl.2.1 s2 hs2_I y hy_I hs2_lt) (hNl.1 y hy_I).1)
    have hN_hi : TINT_DEF_00044_negVar a f y ≤ TINT_PRO_00046_leftLim a (TINT_DEF_00044_negVar a f) x₀ :=
      le_trans (hNl.1 y hy_I).2 h2y.2
    have hfeq : f y = f a + TINT_DEF_00044_posVar a f y - TINT_DEF_00044_negVar a f y := by
      linarith [hJ.2.2.2.2.2.2.1 y hy_I]
    rw [hfeq, abs_lt]; constructor <;> linarith
  · have hPl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.1
    have hNl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.2.1
    refine ⟨f a + TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) x₀ -
      TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) x₀, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hPl.2.2.1 x₀ hxIco (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, h2⟩ := hNl.2.2.1 x₀ hxIco (ε / 2) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hhi1 : y < min (x₀ + δ1) b := lt_min (by linarith [(abs_lt.mp hd).2, min_le_left δ1 δ2]) hy.2
    have hhi2 : y < min (x₀ + δ2) b := lt_min (by linarith [(abs_lt.mp hd).2, min_le_right δ1 δ2]) hy.2
    have h1y := h1 y hy.1 hhi1
    have h2y := h2 y hy.1 hhi2
    let s1 := (y + min (x₀ + δ1) b) / 2
    let s2 := (y + min (x₀ + δ2) b) / 2
    have hs1_gt : y < s1 := by dsimp [s1]; linarith
    have hs1_lt : s1 < min (x₀ + δ1) b := by dsimp [s1]; linarith
    have hs2_gt : y < s2 := by dsimp [s2]; linarith
    have hs2_lt : s2 < min (x₀ + δ2) b := by dsimp [s2]; linarith
    have hy_I : y ∈ Set.Icc a b := ⟨le_trans hx₀.1 (le_of_lt hy.1), le_of_lt hy.2⟩
    have hs1_I : s1 ∈ Set.Icc a b := ⟨le_trans hy_I.1 (le_of_lt hs1_gt), le_trans (le_of_lt hs1_lt) (min_le_right _ _)⟩
    have hs2_I : s2 ∈ Set.Icc a b := ⟨le_trans hy_I.1 (le_of_lt hs2_gt), le_trans (le_of_lt hs2_lt) (min_le_right _ _)⟩
    let s0 := (x₀ + y) / 2
    have hs0_gt : x₀ < s0 := by dsimp [s0]; linarith [hy.1]
    have hs0_lt : s0 < y := by dsimp [s0]; linarith [hy.1]
    have hs0_I : s0 ∈ Set.Icc a b := ⟨le_trans hx₀.1 (le_of_lt hs0_gt), le_trans (le_of_lt hs0_lt) hy_I.2⟩
    have hP_lo : TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) x₀ ≤ TINT_DEF_00044_posVar a f y :=
      le_trans (h1 s0 hs0_gt (lt_trans hs0_lt hhi1)).1
        (le_trans (hPl.2.1 s0 hs0_I y hy_I hs0_lt) (hPl.1 y hy_I).1)
    have hP_hi : TINT_DEF_00044_posVar a f y < TINT_PRO_00046_rightLim b (TINT_DEF_00044_posVar a f) x₀ + ε / 2 :=
      lt_of_le_of_lt (le_trans (hPl.1 y hy_I).2
        (le_trans (hPl.2.1 y hy_I s1 hs1_I hs1_gt) (le_trans (hPl.1 s1 hs1_I).1 (hPl.1 s1 hs1_I).2)))
        (h1 s1 (lt_trans hy.1 hs1_gt) hs1_lt).2
    have hN_lo : TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) x₀ ≤ TINT_DEF_00044_negVar a f y :=
      le_trans (h2 s0 hs0_gt (lt_trans hs0_lt hhi2)).1
        (le_trans (hNl.2.1 s0 hs0_I y hy_I hs0_lt) (hNl.1 y hy_I).1)
    have hN_hi : TINT_DEF_00044_negVar a f y < TINT_PRO_00046_rightLim b (TINT_DEF_00044_negVar a f) x₀ + ε / 2 :=
      lt_of_le_of_lt (le_trans (hNl.1 y hy_I).2
        (le_trans (hNl.2.1 y hy_I s2 hs2_I hs2_gt) (le_trans (hNl.1 s2 hs2_I).1 (hNl.1 s2 hs2_I).2)))
        (h2 s2 (lt_trans hy.1 hs2_gt) hs2_lt).2
    have hfeq : f y = f a + TINT_DEF_00044_posVar a f y - TINT_DEF_00044_negVar a f y := by
      linarith [hJ.2.2.2.2.2.2.1 y hy_I]
    rw [hfeq, abs_lt]; constructor <;> linarith
  · have hPl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.1
    have hNl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hJ.2.2.1
    have hcont_eq : ∀ (g : ℝ → ℝ), MonotoneOn g (Set.Icc a b) → ∀ x ∈ Set.Icc a b,
        TINT_PRO_00046_leftLim a g x = TINT_PRO_00046_rightLim b g x →
        ContinuousWithinAt g (Set.Icc a b) x := by
      intro g hg x hx heq_lr
      have hgl := TINT_PRO_00046_monotone_lateral_limits_and_countable_discont hab hg
      have hx_eqL : TINT_PRO_00046_leftLim a g x = g x :=
        le_antisymm (hgl.1 x hx).1 (by rw [heq_lr]; exact (hgl.1 x hx).2)
      have hx_eqR : TINT_PRO_00046_rightLim b g x = g x := heq_lr.symm.trans hx_eqL
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hR' : ∃ δR > 0, ∀ y ∈ Set.Icc a b, x < y → y < x + δR → g y - g x < ε := by
        rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · exact ⟨1, zero_lt_one, fun y hy hxy _ => (not_lt_of_ge hy.2 hxy).elim⟩
        · obtain ⟨δ, hδ, hδc⟩ := hgl.2.2.1 x ⟨hx.1, hxb⟩ ε hε
          refine ⟨min δ (b - x), lt_min hδ (by linarith), fun y hy hxy hyd => ?_⟩
          have hyb : y < b := by linarith [min_le_right δ (b - x)]
          have hyd' : y < x + δ := by linarith [min_le_left δ (b - x)]
          have hltm : y < min (x + δ) b := lt_min hyd' hyb
          let s := (y + min (x + δ) b) / 2
          have hys : y < s := by dsimp [s]; linarith
          have hsm : s < min (x + δ) b := by dsimp [s]; linarith
          have hsI : s ∈ Set.Icc a b := ⟨le_trans hy.1 (le_of_lt hys), le_trans (le_of_lt hsm) (min_le_right _ _)⟩
          have hle := le_trans (hgl.1 y hy).2 (le_trans (hgl.2.1 y hy s hsI hys) (le_trans (hgl.1 s hsI).1 (hgl.1 s hsI).2))
          linarith [(hδc s (lt_trans hxy hys) hsm).2, hx_eqR]
      have hL' : ∃ δL > 0, ∀ y ∈ Set.Icc a b, x - δL < y → y < x → g x - g y < ε := by
        rcases eq_or_lt_of_le hx.1 with rfl | hxa
        · exact ⟨1, zero_lt_one, fun y hy _ hyx => (not_lt_of_ge hy.1 hyx).elim⟩
        · obtain ⟨δ, hδ, hδc⟩ := hgl.2.2.2.1 x ⟨hxa, hx.2⟩ ε hε
          refine ⟨min δ (x - a), lt_min hδ (by linarith), fun y hy hdy hyx => ?_⟩
          have hya : a < y := by linarith [min_le_right δ (x - a)]
          have hdy' : x - δ < y := by linarith [min_le_left δ (x - a)]
          have hltm : max (x - δ) a < y := max_lt hdy' hya
          let s := (max (x - δ) a + y) / 2
          have hms : max (x - δ) a < s := by dsimp [s]; linarith
          have hsy : s < y := by dsimp [s]; linarith
          have hsI : s ∈ Set.Icc a b := ⟨le_trans (le_max_right _ _) (le_of_lt hms), le_trans (le_of_lt hsy) hy.2⟩
          have hle := le_trans (hgl.2.1 s hsI y hy hsy) (hgl.1 y hy).1
          linarith [(hδc s hms (lt_trans hsy hyx)).1, hx_eqL]
      obtain ⟨δR, hδR, hRc⟩ := hR'
      obtain ⟨δL, hδL, hLc⟩ := hL'
      refine ⟨min δR δL, lt_min hδR hδL, fun y hy hd => ?_⟩
      rw [Real.dist_eq] at hd ⊢
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hg hy hx (le_of_lt hlt)))]
        exact hLc y hy (by linarith [(abs_lt.mp hd).1, min_le_right δR δL]) hlt
      · simpa using hε
      · rw [abs_of_nonneg (sub_nonneg.mpr (hg hx hy (le_of_lt hgt)))]
        exact hRc y hy hgt (by linarith [(abs_lt.mp hd).2, min_le_left δR δL])
    refine (hPl.2.2.2.2.2.union hNl.2.2.2.2.2).mono fun x ⟨hxI, hnc⟩ => ?_
    by_contra hnot; simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_lt] at hnot
    have hPe := le_antisymm (hnot.1 hxI) (le_trans (hPl.1 x hxI).1 (hPl.1 x hxI).2)
    have hNe := le_antisymm (hnot.2 hxI) (le_trans (hNl.1 x hxI).1 (hNl.1 x hxI).2)
    have hfeq : ∀ y ∈ Set.Icc a b, f y = f a + TINT_DEF_00044_posVar a f y - TINT_DEF_00044_negVar a f y :=
      fun y hy => by linarith [hJ.2.2.2.2.2.2.1 y hy]
    exact hnc ((continuousWithinAt_congr hfeq (hfeq x hxI)).mpr
      ((continuousWithinAt_const.add (hcont_eq _ hJ.2.1 x hxI hPe.symm)).sub
        (hcont_eq _ hJ.2.2.1 x hxI hNe.symm)))

/-- Estructura de espacio normado real `TINT_DEF_00035_RealNormedSpace` sobre `BV([a, b])`. -/
noncomputable def TINT_PRO_00049_bvNormedSpace (a b : ℝ) (hab : a < b) :
    TINT_DEF_00035_RealNormedSpace (TINT_DEF_00044_BVSpace a b hab) where
  zero := ⟨fun _ => 0,
    ⟨0, by rintro _ ⟨P, rfl⟩; simp [TINT_DEF_00011_partitionVar]⟩, fun _ _ => rfl⟩
  add f g := ⟨fun x => f.val x + g.val x, (TINT_PRO_00018_add hab f.prop.1 g.prop.1).1,
    fun x hx => by dsimp only; rw [f.prop.2 x hx, g.prop.2 x hx, add_zero]⟩
  neg f := ⟨fun x => (-1 : ℝ) * f.val x, (TINT_PRO_00018_smul hab (-1) f.prop.1).1,
    fun x hx => by dsimp only; rw [f.prop.2 x hx, mul_zero]⟩
  smul c f := ⟨fun x => c * f.val x, (TINT_PRO_00018_smul hab c f.prop.1).1,
    fun x hx => by dsimp only; rw [f.prop.2 x hx, mul_zero]⟩
  add_assoc u v w := Subtype.ext (funext fun x => add_assoc (u.val x) (v.val x) (w.val x))
  add_comm u v := Subtype.ext (funext fun x => add_comm (u.val x) (v.val x))
  zero_add u := Subtype.ext (funext fun x => zero_add (u.val x))
  neg_add_cancel u := Subtype.ext (funext fun x => by ring)
  one_smul u := Subtype.ext (funext fun x => one_mul (u.val x))
  mul_smul c d u := Subtype.ext (funext fun x => mul_assoc c d (u.val x))
  smul_add c u v := Subtype.ext (funext fun x => mul_add c (u.val x) (v.val x))
  add_smul c d u := Subtype.ext (funext fun x => add_mul c d (u.val x))
  norm f := TINT_DEF_00044_bvNorm a b f.val
  norm_nonneg f := by
    unfold TINT_DEF_00044_bvNorm
    exact add_nonneg (abs_nonneg _) (totalVar_nn a b f.val)
  norm_eq_zero_iff f := by
    unfold TINT_DEF_00044_bvNorm
    constructor
    · intro h0
      have ha0 : |f.val a| = 0 := by linarith [abs_nonneg (f.val a), totalVar_nn a b f.val]
      have htv0 : TINT_DEF_00011_totalVar a b f.val = 0 := by linarith [abs_nonneg (f.val a), totalVar_nn a b f.val]
      apply Subtype.ext; funext x
      by_cases hx : x ∈ Set.Icc a b
      · have hbd := (TINT_PRO_00018_bounded hab f.prop.1 hx).2
        rw [ha0, htv0, add_zero] at hbd
        exact abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
      · exact f.prop.2 x hx
    · intro h0
      have hfn : f.val = fun _ => 0 := congrArg Subtype.val h0
      rw [hfn, abs_zero, zero_add]
      unfold TINT_DEF_00011_totalVar; rw [dif_pos hab]
      have hr : Set.range (TINT_DEF_00011_partitionVar (hab := hab) (fun _ => (0 : ℝ))) = {0} := by
        ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨P, rfl⟩; simp [TINT_DEF_00011_partitionVar],
               by rintro rfl; exact ⟨TINT_LEM_00003_equidistant hab 1 Nat.one_pos, by simp [TINT_DEF_00011_partitionVar]⟩⟩
      rw [hr, csSup_singleton]
  norm_smul c f := by
    unfold TINT_DEF_00044_bvNorm
    have hsc := (TINT_PRO_00018_smul hab c f.prop.1).2
    show |c * f.val a| + TINT_DEF_00011_totalVar a b (fun x => c * f.val x) =
      |c| * (|f.val a| + TINT_DEF_00011_totalVar a b f.val)
    rw [abs_mul, hsc, mul_add]
  norm_add_le f g := by
    unfold TINT_DEF_00044_bvNorm
    have hadd := (TINT_PRO_00018_add hab f.prop.1 g.prop.1).2
    have habs := abs_add_le (f.val a) (g.val a)
    show |f.val a + g.val a| + TINT_DEF_00011_totalVar a b (fun x => f.val x + g.val x) ≤ _
    linarith

/-- `TINT-PRO-00049` (Parte 3): Desigualdad de álgebra `V_a^b(fg) ≤ M_f V_a^b(g) + M_g V_a^b(f)`
y completitud de Banach del espacio normado `(BV([a, b]), ‖·‖_{BV})`. -/
theorem TINT_PRO_00049_bv_algebra_and_banach {a b : ℝ} (hab : a < b) :
    (∀ f g : ℝ → ℝ, TINT_DEF_00011_IsBV hab f → TINT_DEF_00011_IsBV hab g →
      let Mf := |f a| + TINT_DEF_00011_totalVar a b f
      let Mg := |g a| + TINT_DEF_00011_totalVar a b g
      TINT_DEF_00011_IsBV hab (fun x => f x * g x) ∧
      TINT_DEF_00011_totalVar a b (fun x => f x * g x) ≤
        Mf * TINT_DEF_00011_totalVar a b g + Mg * TINT_DEF_00011_totalVar a b f) ∧
    TINT_DEF_00035_IsBanachSpace (TINT_PRO_00049_bvNormedSpace a b hab) := by
  constructor
  · intro f g hf hg Mf Mg
    have hle : ∀ P : TINT_DEF_00003_Partition a b hab,
        TINT_DEF_00011_partitionVar (fun x => f x * g x) P ≤
          Mf * TINT_DEF_00011_totalVar a b g + Mg * TINT_DEF_00011_totalVar a b f := fun P => by
      unfold TINT_DEF_00011_partitionVar
      calc ∑ k : Fin P.n, |f (P.rightPt k) * g (P.rightPt k) - f (P.leftPt k) * g (P.leftPt k)|
          ≤ ∑ k : Fin P.n, (Mf * |g (P.rightPt k) - g (P.leftPt k)| +
              Mg * |f (P.rightPt k) - f (P.leftPt k)|) := Finset.sum_le_sum fun k _ => by
            have hfr : |f (P.rightPt k)| ≤ Mf :=
              (TINT_PRO_00018_bounded hab hf (P.subset_Icc _ (P.pts_mem ⟨k.val + 1, by omega⟩))).2
            have hgl : |g (P.leftPt k)| ≤ Mg :=
              (TINT_PRO_00018_bounded hab hg (P.subset_Icc _ (P.pts_mem ⟨k.val, by omega⟩))).2
            rw [show f (P.rightPt k) * g (P.rightPt k) - f (P.leftPt k) * g (P.leftPt k) =
                f (P.rightPt k) * (g (P.rightPt k) - g (P.leftPt k)) +
                g (P.leftPt k) * (f (P.rightPt k) - f (P.leftPt k)) by ring]
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right hfr (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hgl (abs_nonneg _))
        _ = Mf * TINT_DEF_00011_partitionVar g P + Mg * TINT_DEF_00011_partitionVar f P := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ Mf * TINT_DEF_00011_totalVar a b g + Mg * TINT_DEF_00011_totalVar a b f :=
            add_le_add
              (mul_le_mul_of_nonneg_left (partitionVar_le_totalVar hg P) (add_nonneg (abs_nonneg _) (totalVar_nn a b f)))
              (mul_le_mul_of_nonneg_left (partitionVar_le_totalVar hf P) (add_nonneg (abs_nonneg _) (totalVar_nn a b g)))
    have hbv : TINT_DEF_00011_IsBV hab (fun x => f x * g x) := ⟨_, by rintro _ ⟨P, rfl⟩; exact hle P⟩
    refine ⟨hbv, ?_⟩
    rw [TINT_DEF_00011_totalVar, dif_pos hab]
    let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
    refine csSup_le ⟨TINT_DEF_00011_partitionVar (fun x => f x * g x) P0, P0, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩; exact hle P
  · intro u hu
    have hpt_cau : ∀ x : ℝ, CauchySeq (fun k => (u k).val x) := fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hu ε hε
        refine ⟨N, fun k hk m hm => ?_⟩
        rw [Real.dist_eq]
        have hdiff_bv : TINT_DEF_00011_IsBV hab (fun t => (u k).val t + (-1) * (u m).val t) :=
          (TINT_PRO_00018_add hab (u k).prop.1 (TINT_PRO_00018_smul hab (-1) (u m).prop.1).1).1
        have hbd := (TINT_PRO_00018_bounded hab hdiff_bv hx).2
        have hlt := hN k hk m hm
        change |((u k).val a + (-1) * (u m).val a)| +
          TINT_DEF_00011_totalVar a b (fun t => (u k).val t + (-1) * (u m).val t) < ε at hlt
        have heq : (u k).val x - (u m).val x = (u k).val x + (-1) * (u m).val x := by ring
        rw [heq]; exact lt_of_le_of_lt hbd hlt
      · have heq : (fun k => (u k).val x) = fun _ => 0 := funext fun k => (u k).prop.2 x hx
        rw [heq]; exact cauchySeq_const 0
    let f : ℝ → ℝ := fun x => limUnder atTop (fun k => (u k).val x)
    have htend : ∀ x : ℝ, Tendsto (fun k => (u k).val x) atTop (nhds (f x)) := fun x => by
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hpt_cau x)
      have heq : f x = L := hL.limUnder_eq
      rwa [heq]
    have hf_zero : ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0 := fun x hx => by
      have ht := htend x
      rw [show (fun k => (u k).val x) = fun _ => 0 from funext fun k => (u k).prop.2 x hx] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hstep : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
        TINT_DEF_00011_IsBV hab (fun x => (u k).val x + (-1) * f x) ∧
        TINT_DEF_00044_bvNorm a b (fun x => (u k).val x + (-1) * f x) ≤ ε := fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hpart : ∀ P : TINT_DEF_00003_Partition a b hab,
          |(u k).val a - f a| + TINT_DEF_00011_partitionVar (fun x => (u k).val x + (-1) * f x) P ≤ ε :=
        fun P => by
          have htL : Tendsto (fun m => |(u k).val a - (u m).val a| +
              TINT_DEF_00011_partitionVar (fun x => (u k).val x + (-1) * (u m).val x) P)
              atTop (nhds (|(u k).val a - f a| +
                TINT_DEF_00011_partitionVar (fun x => (u k).val x + (-1) * f x) P)) := by
            refine ((tendsto_const_nhds.sub (htend a)).abs).add ?_
            unfold TINT_DEF_00011_partitionVar
            refine tendsto_finsetSum _ fun j _ => ?_
            exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul (htend (P.rightPt j)))).sub
              (tendsto_const_nhds.add (tendsto_const_nhds.mul (htend (P.leftPt j))))).abs
          refine le_of_tendsto htL (Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
          have hlt := hN k hk m hm
          change |(u k).val a + (-1) * (u m).val a| +
            TINT_DEF_00011_totalVar a b (fun x => (u k).val x + (-1) * (u m).val x) < ε at hlt
          have hdiff_bv : TINT_DEF_00011_IsBV hab (fun x => (u k).val x + (-1) * (u m).val x) :=
            (TINT_PRO_00018_add hab (u k).prop.1 (TINT_PRO_00018_smul hab (-1) (u m).prop.1).1).1
          have hple := partitionVar_le_totalVar hdiff_bv P
          rw [show (u k).val a - (u m).val a = (u k).val a + (-1) * (u m).val a by ring]
          linarith
      have hbv_d : TINT_DEF_00011_IsBV hab (fun x => (u k).val x + (-1) * f x) :=
        ⟨ε, by rintro _ ⟨P, rfl⟩; linarith [hpart P, abs_nonneg ((u k).val a - f a)]⟩
      refine ⟨hbv_d, ?_⟩
      unfold TINT_DEF_00044_bvNorm
      dsimp only
      rw [show (u k).val a + (-1) * f a = (u k).val a - f a by ring]
      rw [TINT_DEF_00011_totalVar, dif_pos hab]
      let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
      have hs : sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hab)
          (fun x => (u k).val x + (-1) * f x))) ≤ ε - |(u k).val a - f a| := by
        refine csSup_le ⟨TINT_DEF_00011_partitionVar (fun x => (u k).val x + (-1) * f x) P0, P0, rfl⟩ ?_
        rintro _ ⟨P, rfl⟩; linarith [hpart P]
      linarith
    obtain ⟨N₁, hN₁⟩ := hstep 1 zero_lt_one
    have hf_bv : TINT_DEF_00011_IsBV hab f := by
      have heq : f = fun x => (u N₁).val x + (-1) * ((u N₁).val x + (-1) * f x) := funext fun x => by ring
      rw [heq]
      exact (TINT_PRO_00018_add hab (u N₁).prop.1 (TINT_PRO_00018_smul hab (-1) (hN₁ N₁ le_rfl).1).1).1
    refine ⟨⟨f, hf_bv, hf_zero⟩, ?_⟩
    unfold TINT_DEF_00035_TendstoNorm
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hstep (ε / 2) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero,
        abs_of_nonneg ((TINT_PRO_00049_bvNormedSpace a b hab).norm_nonneg _)]
    exact lt_of_le_of_lt (hN k hk).2 (by linarith)

/-! ## `TINT-THM-00054` — Diferenciabilidad c.t.p., integrabilidad de `f'` y `T_f' = |f'|` -/

open scoped Classical in
/-- `TINT-THM-00054`: Toda función `f ∈ BV([a, b])` (`a < b`) es derivable `λ₁`-c.t.p. en
`[a, b]`, su derivada `f'` es Lebesgue-medible, satisface `T_f'(x) = |f'(x)|` para `λ₁`-c.t.p.
`x ∈ [a, b]` (demostrado vía Fubini 1915), y cumple `∫_{[a, b]} |f'| dλ₁ ≤ V_a^b(f)`. -/
theorem TINT_THM_00054_bv_diff_and_var_deriv {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab f) :
    let N : Set ℝ := { x ∈ Set.Icc a b | ¬ (∃ L : ℝ, HasDerivAt f L x) }
    let fp : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ N then deriv f x else 0
    N ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D N = 0 ∧
    TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fp ∧
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal |fp x|) ≤ ofReal (TINT_DEF_00011_totalVar a b f) ∧
    TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt (TINT_DEF_00044_varCum a f) |deriv f x| x) := by
  classical
  intro N fp
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have hPd := TINT_THM_00053_lebesgue_monotone_diff hab hJ.2.1
  have hNd := TINT_THM_00053_lebesgue_monotone_diff hab hJ.2.2.1
  let NP : Set ℝ := { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt (TINT_DEF_00044_posVar a f) L x }
  let NN : Set ℝ := { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt (TINT_DEF_00044_negVar a f) L x }
  have hNP_m : NP ∈ TINT_DEF_00022_lebesgueSigma1D.sets := hPd.1
  have hNP_0 : TINT_DEF_00022_lebesgueMeasure1D NP = 0 := hPd.2.1
  have hNN_m : NN ∈ TINT_DEF_00022_lebesgueSigma1D.sets := hNd.1
  have hNN_0 : TINT_DEF_00022_lebesgueMeasure1D NN = 0 := hNd.2.1
  have hsub_N : N ⊆ NP ∪ NN ∪ {a, b} := fun x ⟨hxI, hnd⟩ => by
    by_cases hxa : x = a ∨ x = b
    · exact Or.inr hxa
    · left; by_contra hnot; simp only [Set.mem_union, not_or] at hnot
      push Not at hxa
      have hx_open : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa.1), lt_of_le_of_ne hxI.2 hxa.2⟩
      have hPex : ∃ LP, HasDerivAt (TINT_DEF_00044_posVar a f) LP x := by
        by_contra hn; exact hnot.1 ⟨hxI, hn⟩
      have hNex : ∃ LN, HasDerivAt (TINT_DEF_00044_negVar a f) LN x := by
        by_contra hn; exact hnot.2 ⟨hxI, hn⟩
      obtain ⟨LP, hLP⟩ := hPex; obtain ⟨LN, hLN⟩ := hNex
      have hfev : f =ᶠ[nhds x] fun t => f a + TINT_DEF_00044_posVar a f t - TINT_DEF_00044_negVar a f t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_open) fun t ht => by
          linarith [hJ.2.2.2.2.2.2.1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
      exact hnd ⟨LP - LN, (((hasDerivAt_const x (f a)).add hLP).sub hLN).congr_of_eventuallyEq hfev |>.congr_deriv (by ring)⟩
  have hnull_ab : ({a, b} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
      TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 := by
    have hsing : ∀ c : ℝ, ({c} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
        TINT_DEF_00022_lebesgueMeasure1D {c} = 0 := fun c => by
      have heq : TINT_DEF_00022_embed1D '' {c} = TINT_DEF_00018_closedBox (fun _ : Fin 1 => c) (fun _ => c) := by
        ext z; constructor
        · rintro ⟨x, rfl, rfl⟩ i; fin_cases i; exact ⟨le_rfl, le_rfl⟩
        · intro hz; exact ⟨c, rfl, funext fun i => by
            fin_cases i
            have hz0 : c ≤ z 0 ∧ z 0 ≤ c := hz 0
            exact (le_antisymm hz0.2 hz0.1).symm⟩
      have h0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {c}) = 0 := by
        rw [heq]
        have hv := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => c) (fun _ => c) (fun _ => le_rfl)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_self] at hv
        rw [hv, ofReal_of_nonneg le_rfl]; rfl
      refine ⟨fun A => ?_, h0⟩
      change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ {c})) +
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ {c}))
      refine le_antisymm ?_ ?_
      · rw [show TINT_DEF_00022_embed1D '' A =
            (TINT_DEF_00022_embed1D '' (A ∩ {c})) ∪ (TINT_DEF_00022_embed1D '' (A \ {c})) by
          rw [← Set.image_union, Set.inter_union_sdiff]]
        exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
      · have h1 : (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ {c})) = 0 :=
          le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.inter_subset_right))
            (le_of_eq h0)) (TINT_DEF_00015_NNExtReal.zero_le _)
        rw [h1, zero_add]
        exact (TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.sdiff_subset)
    have hpair : ({a, b} : Set ℝ) = {a} ∪ {b} := by ext x; simp [or_comm]
    rw [hpair]
    refine ⟨TINT_DEF_00022_lebesgueSigma1D.union_mem (hsing a).1 (hsing b).1,
      le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)⟩
    calc TINT_DEF_00022_lebesgueMeasure1D ({a} ∪ {b})
        ≤ TINT_DEF_00022_lebesgueMeasure1D {a} + TINT_DEF_00022_lebesgueMeasure1D {b} := by
          change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' ({a} ∪ {b})) ≤
            (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' {a}) +
            (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' {b})
          rw [Set.image_union]; exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
      _ = 0 := by rw [(hsing a).2, (hsing b).2, add_zero]
  have hbig_0 : TINT_DEF_00022_lebesgueMeasure1D (NP ∪ NN ∪ {a, b}) = 0 := by
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have h1 : TINT_DEF_00022_lebesgueMeasure1D (NP ∪ NN) ≤ 0 := by
      calc TINT_DEF_00022_lebesgueMeasure1D (NP ∪ NN)
          ≤ TINT_DEF_00022_lebesgueMeasure1D NP + TINT_DEF_00022_lebesgueMeasure1D NN := by
            change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (NP ∪ NN)) ≤
              (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' NP) +
              (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' NN)
            rw [Set.image_union]; exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
        _ = 0 := by rw [hNP_0, hNN_0, add_zero]
    calc TINT_DEF_00022_lebesgueMeasure1D (NP ∪ NN ∪ {a, b})
        ≤ TINT_DEF_00022_lebesgueMeasure1D (NP ∪ NN) + TINT_DEF_00022_lebesgueMeasure1D {a, b} := by
          change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' ((NP ∪ NN) ∪ {a, b})) ≤
            (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (NP ∪ NN)) +
            (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' {a, b})
          rw [Set.image_union]; exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
      _ ≤ 0 + 0 := add_le_add' h1 (le_of_eq hnull_ab.2)
      _ = 0 := add_zero 0
  have hnull_sub : ∀ E : Set ℝ, E ⊆ NP ∪ NN ∪ {a, b} →
      E ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧ TINT_DEF_00022_lebesgueMeasure1D E = 0 :=
    fun E hE => by
      have h0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' E) = 0 :=
        le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono hE)) (le_of_eq hbig_0))
          (TINT_DEF_00015_NNExtReal.zero_le _)
      refine ⟨fun A => ?_, h0⟩
      change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ E)) +
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ E))
      refine le_antisymm ?_ ?_
      · rw [show TINT_DEF_00022_embed1D '' A =
            (TINT_DEF_00022_embed1D '' (A ∩ E)) ∪ (TINT_DEF_00022_embed1D '' (A \ E)) by
          rw [← Set.image_union, Set.inter_union_sdiff]]
        exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
      · have h1 : (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ E)) = 0 :=
          le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.inter_subset_right))
            (le_of_eq h0)) (TINT_DEF_00015_NNExtReal.zero_le _)
        rw [h1, zero_add]
        exact (TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.sdiff_subset)
  have hN_pair := hnull_sub N hsub_N
  let M0 := NP ∪ NN ∪ {a, b}
  have hM0_m : M0 ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.union_mem (TINT_DEF_00022_lebesgueSigma1D.union_mem hNP_m hNN_m) hnull_ab.1
  let fpP : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ NP then deriv (TINT_DEF_00044_posVar a f) x else 0
  let fpN : ℝ → ℝ := fun x => if x ∈ Set.Icc a b \ NN then deriv (TINT_DEF_00044_negVar a f) x else 0
  have hfp_eq_off : ∀ x, x ∉ M0 → fp x = fpP x - fpN x := fun x hxM => by
    by_cases hxI : x ∈ Set.Icc a b
    · have hxa : x ≠ a := fun h => hxM (Or.inr (Or.inl h))
      have hxb : x ≠ b := fun h => hxM (Or.inr (Or.inr h))
      have hx_open : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
      have hxNP : x ∉ NP := fun h => hxM (Or.inl (Or.inl h))
      have hxNN : x ∉ NN := fun h => hxM (Or.inl (Or.inr h))
      have hPex : ∃ LP, HasDerivAt (TINT_DEF_00044_posVar a f) LP x := by
        by_contra hn; exact hxNP ⟨hxI, hn⟩
      have hNex : ∃ LN, HasDerivAt (TINT_DEF_00044_negVar a f) LN x := by
        by_contra hn; exact hxNN ⟨hxI, hn⟩
      obtain ⟨LP, hLP⟩ := hPex; obtain ⟨LN, hLN⟩ := hNex
      have hfev : f =ᶠ[nhds x] fun t => f a + TINT_DEF_00044_posVar a f t - TINT_DEF_00044_negVar a f t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_open) fun t ht => by
          linarith [hJ.2.2.2.2.2.2.1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
      have hfd : HasDerivAt f (LP - LN) x :=
        (((hasDerivAt_const x (f a)).add hLP).sub hLN).congr_of_eventuallyEq hfev |>.congr_deriv (by ring)
      have hxnotN : x ∉ N := fun h => h.2 ⟨LP - LN, hfd⟩
      have h1 : x ∈ Set.Icc a b \ N := ⟨hxI, hxnotN⟩
      have h2 : x ∈ Set.Icc a b \ NP := ⟨hxI, hxNP⟩
      have h3 : x ∈ Set.Icc a b \ NN := ⟨hxI, hxNN⟩
      simp only [fp, fpP, fpN, h1, h2, h3, ↓reduceIte, hfd.deriv, hLP.deriv, hLN.deriv]
    · have h1 : x ∉ Set.Icc a b \ N := fun h => hxI h.1
      have h2 : x ∉ Set.Icc a b \ NP := fun h => hxI h.1
      have h3 : x ∉ Set.Icc a b \ NN := fun h => hxI h.1
      simp only [fp, fpP, fpN, h1, h2, h3, ↓reduceIte, sub_self]
  -- `fpP - fpN` es medible, y `fp` coincide con él fuera del nulo `M0`
  have hmeas_diff : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => fpP x - fpN x) :=
    fun r => by
      have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (fpP x - fpN x) } =
          ⋃ q : ℚ, { x : ℝ | TINT_DEF_00015_ExtReal.finite (q : ℝ) < .finite (fpP x) } ∩
            ({ x : ℝ | TINT_DEF_00015_ExtReal.finite ((q : ℝ) - r) < .finite (fpN x) }ᶜ) := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
        change r < fpP x - fpN x ↔ ∃ q : ℚ, (q : ℝ) < fpP x ∧ ¬ ((q : ℝ) - r < fpN x)
        constructor
        · intro hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r + fpN x < fpP x by linarith)
          exact ⟨q, hq2, not_lt_of_ge (by linarith)⟩
        · rintro ⟨q, hq1, hq2⟩; linarith [le_of_not_gt hq2]
      rw [heq]
      haveI : Countable ℚ := inferInstance
      let e : ℕ → ℚ := fun k => (Encodable.decode (α := ℚ) k).getD 0
      have hsurj_e : Function.Surjective e := fun q =>
        ⟨Encodable.encode q, by simp [e, Encodable.encodek]⟩
      have heq_nat : (⋃ q : ℚ, { x : ℝ | TINT_DEF_00015_ExtReal.finite (q : ℝ) < .finite (fpP x) } ∩
            ({ x : ℝ | TINT_DEF_00015_ExtReal.finite ((q : ℝ) - r) < .finite (fpN x) }ᶜ)) =
          ⋃ k : ℕ, { x : ℝ | TINT_DEF_00015_ExtReal.finite (e k : ℝ) < .finite (fpP x) } ∩
            ({ x : ℝ | TINT_DEF_00015_ExtReal.finite ((e k : ℝ) - r) < .finite (fpN x) }ᶜ) := by
        ext x; simp only [Set.mem_iUnion]; constructor
        · rintro ⟨q, hq⟩; obtain ⟨k, rfl⟩ := hsurj_e q; exact ⟨k, hq⟩
        · rintro ⟨k, hk⟩; exact ⟨e k, hk⟩
      rw [heq_nat]
      have hPm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fpP := hPd.2.2.2.1
      have hNm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fpN := hNd.2.2.2.1
      exact TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ fun k =>
        TINT_DEF_00022_lebesgueSigma1D.inter_mem (hPm (e k))
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem (hNm ((e k : ℝ) - r)))
  have hmeas_fp : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fp := fun r => by
    have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (fp x) } =
        ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (fpP x - fpN x) } ∩ M0ᶜ) ∪
        ({ x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (fp x) } ∩ M0) := by
      ext x; by_cases hxM : x ∈ M0
      · simp [hxM]
      · simp [hxM, hfp_eq_off x hxM]
    rw [heq]
    exact TINT_DEF_00022_lebesgueSigma1D.union_mem
      (TINT_DEF_00022_lebesgueSigma1D.inter_mem (hmeas_diff r) (TINT_DEF_00022_lebesgueSigma1D.compl_mem hM0_m))
      (hnull_sub _ Set.inter_subset_right).1
  -- Cota integral `∫_{[a, b]} |fp| dλ₁ ≤ ∫_{[a, b]} (fpP + fpN) ≤ V_a^b(f)`
  have hIcc_m : Set.Icc a b ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    have hcl : TINT_DEF_00018_IsClosedN (TINT_DEF_00022_embed1D '' Set.Icc a b) := by
      intro z hz
      have hnot : z 0 < a ∨ b < z 0 := by
        by_contra hn; push Not at hn; exact hz ⟨z 0, hn, by funext i; fin_cases i; rfl⟩
      rcases hnot with h1 | h2
      · exact ⟨a - z 0, by linarith, fun y hy ⟨w, hw, hwy⟩ => by
          have := (abs_lt.mp (hy 0)).2; have : y 0 = w := congrFun hwy.symm 0; linarith [hw.1]⟩
      · exact ⟨z 0 - b, by linarith, fun y hy ⟨w, hw, hwy⟩ => by
          have := (abs_lt.mp (hy 0)).1; have : y 0 = w := congrFun hwy.symm 0; linarith [hw.2]⟩
    have hm : TINT_DEF_00022_embed1D '' Set.Icc a b ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
      TINT_THM_00025_borel_subset_lebesgue 1 (by
        rw [← (TINT_PRO_00025_borel_generators_Rn 1).1]; exact fun _ hN => hN hcl)
    intro A
    have hI : TINT_DEF_00022_embed1D '' (A ∩ Set.Icc a b) =
        (TINT_DEF_00022_embed1D '' A) ∩ (TINT_DEF_00022_embed1D '' Set.Icc a b) := by
      ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, ⟨x, h2, hxz⟩⟩,
        fun ⟨⟨x, h1, hxz⟩, ⟨y, h2, hyz⟩⟩ => ⟨x, ⟨h1, by have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ h2⟩, hxz⟩⟩
    have hD : TINT_DEF_00022_embed1D '' (A \ Set.Icc a b) =
        (TINT_DEF_00022_embed1D '' A) \ (TINT_DEF_00022_embed1D '' Set.Icc a b) := by
      ext z; exact ⟨fun ⟨x, ⟨h1, h2⟩, hxz⟩ => ⟨⟨x, h1, hxz⟩, fun ⟨y, hy, hyz⟩ => h2 (by have : y = x := congrFun (hyz.trans hxz.symm) 0; exact this ▸ hy)⟩,
        fun ⟨⟨x, h1, hxz⟩, hnot⟩ => ⟨x, ⟨h1, fun h2 => hnot ⟨x, h2, hxz⟩⟩, hxz⟩⟩
    change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
      (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ Set.Icc a b)) +
      (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ Set.Icc a b))
    rw [hI, hD]; exact hm (TINT_DEF_00022_embed1D '' A)
  have hmeas_nn : ∀ {g : ℝ → ℝ}, TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g →
      TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (fun x => ofReal (g x)) := fun {g} hg r => by
    have hnn_ext : ∀ v : TINT_DEF_00015_NNExtReal, TINT_DEF_00015_ExtReal.finite 0 ≤ v.toExtReal := fun v => by
      cases v with
      | finite _ hv => exact hv
      | posInf => trivial
    by_cases hr : r < 0
    · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (ofReal (g x)).toExtReal } = Set.univ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le (show TINT_DEF_00015_ExtReal.finite r < .finite 0 from hr) (hnn_ext _)
      rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
    · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (ofReal (g x)).toExtReal } =
          { x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite (g x) } := by
        ext x; by_cases hgx : 0 ≤ g x
        · simp [ofReal_of_nonneg hgx]; rfl
        · have h0 : ofReal (g x) = TINT_DEF_00015_NNExtReal.finite 0 le_rfl := by
            simp [ofReal, max_eq_right (le_of_not_ge hgx)]
          simp only [Set.mem_setOf_eq, h0]
          exact ⟨fun h => (not_lt_of_ge (le_of_not_gt hr) h).elim,
                 fun h => (not_lt_of_ge (le_trans (le_of_not_ge hgx) (le_of_not_gt hr)) h).elim⟩
      rw [this]; exact hg r
  have hint_bd : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b)
      (fun x => ofReal |fp x|) ≤ ofReal (TINT_DEF_00011_totalVar a b f) := by
    have hnn_ext : ∀ v : TINT_DEF_00015_NNExtReal, TINT_DEF_00015_ExtReal.finite 0 ≤ v.toExtReal := fun v => by
      cases v with
      | finite _ hv => exact hv
      | posInf => trivial
    have hae_le : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
        (fun x => ofReal |fp x| * TINT_DEF_00024_nnIndicator (Set.Icc a b) x ≤
          ofReal (fpP x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x +
          ofReal (fpN x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) := by
      refine ⟨M0, hM0_m, hbig_0, fun x hxM => ?_⟩
      by_cases hxI : x ∈ Set.Icc a b
      · have hxNP : x ∉ NP := fun h => hxM (Or.inl (Or.inl h))
        have hxNN : x ∉ NN := fun h => hxM (Or.inl (Or.inr h))
        have hP0 : 0 ≤ fpP x := hPd.2.2.1 x ⟨hxI, hxNP⟩
        have hN0 : 0 ≤ fpN x := hNd.2.2.1 x ⟨hxI, hxNN⟩
        have hfeq := hfp_eq_off x hxM
        simp only [TINT_DEF_00024_nnIndicator, if_pos hxI, mul_one]
        rw [hfeq, ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg hP0, ofReal_of_nonneg hN0]
        change |fpP x - fpN x| ≤ fpP x + fpN x
        exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg hP0, abs_of_nonneg hN0])
      · simp [TINT_DEF_00024_nnIndicator, hxI]
    have hmul_meas : ∀ g : ℝ → ℝ, TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D g →
        TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D
          (fun x => ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x) := fun g hg r => by
      by_cases hr : r < 0
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
            (ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x).toExtReal } = Set.univ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact lt_of_lt_of_le (show TINT_DEF_00015_ExtReal.finite r < .finite 0 from hr) (hnn_ext _)
        rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.univ_mem
      · have : { x : ℝ | TINT_DEF_00015_ExtReal.finite r <
            (ofReal (g x) * TINT_DEF_00024_nnIndicator (Set.Icc a b) x).toExtReal } =
            { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (ofReal (g x)).toExtReal } ∩ Set.Icc a b := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, TINT_DEF_00024_nnIndicator]
          split_ifs with hx
          · simp [hx]
          · simp only [mul_zero, hx, and_false, iff_false]
            exact not_lt_of_ge (show (0 : ℝ) ≤ r from le_of_not_gt hr)
        rw [this]
        exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (hmeas_nn hg r) hIcc_m
    have hPm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fpP := hPd.2.2.2.1
    have hNm : TINT_DEF_00023_RealMeasurable TINT_DEF_00022_lebesgueSigma1D fpN := hNd.2.2.2.1
    have h1 := (TINT_PRO_00032_ae_invariance TINT_DEF_00022_lebesgueMeasure1D).1 hae_le
    have h2 := (TINT_COR_00007_add_and_linear TINT_DEF_00022_lebesgueMeasure1D
      (hmul_meas fpP hPm) (hmul_meas fpN hNm)).1
    have hsum_bd := add_le_add' hPd.2.2.2.2 hNd.2.2.2.2
    have hP_nn : 0 ≤ TINT_DEF_00044_posVar a f b - TINT_DEF_00044_posVar a f a :=
      sub_nonneg.mpr (hJ.2.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))
    have hN_nn : 0 ≤ TINT_DEF_00044_negVar a f b - TINT_DEF_00044_negVar a f a :=
      sub_nonneg.mpr (hJ.2.2.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab))
    have hadd_eq : ofReal (TINT_DEF_00044_posVar a f b - TINT_DEF_00044_posVar a f a) +
        ofReal (TINT_DEF_00044_negVar a f b - TINT_DEF_00044_negVar a f a) =
        ofReal (TINT_DEF_00011_totalVar a b f) := by
      rw [ofReal_of_nonneg hP_nn, ofReal_of_nonneg hN_nn,
          ofReal_of_nonneg (totalVar_nn a b f)]
      change TINT_DEF_00015_NNExtReal.finite _ _ = TINT_DEF_00015_NNExtReal.finite _ _
      congr 1; unfold TINT_DEF_00044_posVar TINT_DEF_00044_negVar
      rw [TINT_DEF_00044_varCum, TINT_DEF_00044_varCum, TINT_DEF_00011_totalVar_self]; ring
    exact le_trans h1 (le_trans (le_of_eq h2) (le_trans hsum_bd (le_of_eq hadd_eq)))
  -- Parte 2: `T_f'(x) = |f'(x)|` c.t.p. vía particiones `P_k` y Fubini (1915)
  have hTd := TINT_THM_00053_lebesgue_monotone_diff hab hJ.1
  have hpart_seq : ∀ k : ℕ, ∃ P : TINT_DEF_00003_Partition a b hab,
      TINT_DEF_00011_totalVar a b f - TINT_DEF_00011_partitionVar f P < (1 / 2 : ℝ) ^ k := fun k => by
    have hlt : TINT_DEF_00011_totalVar a b f - (1 / 2 : ℝ) ^ k <
        sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hab) f)) := by
      rw [TINT_DEF_00011_totalVar, dif_pos hab]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
    let P0 := TINT_LEM_00003_equidistant hab 1 Nat.one_pos
    have hne : (Set.range (TINT_DEF_00011_partitionVar (hab := hab) f)).Nonempty := ⟨_, P0, rfl⟩
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨P, by linarith⟩
  let Pseq : ℕ → TINT_DEF_00003_Partition a b hab := fun k => (hpart_seq k).choose
  have hPseq : ∀ k : ℕ,
      TINT_DEF_00011_totalVar a b f - TINT_DEF_00011_partitionVar f (Pseq k) < (1 / 2 : ℝ) ^ k :=
    fun k => (hpart_seq k).choose_spec
  -- Para cada partición `P`, la variación firmada acumulada `s_P` hace que `d_P := T_f - s_P` sea monótona
  let sgnOf : ∀ (P : TINT_DEF_00003_Partition a b hab), Fin P.n → ℝ :=
    fun P j => if 0 ≤ f (P.rightPt j) - f (P.leftPt j) then 1 else -1
  let sFun : ∀ (P : TINT_DEF_00003_Partition a b hab), ℝ → ℝ := fun P x =>
    ∑ j : Fin P.n, sgnOf P j * (f (min (max x (P.leftPt j)) (P.rightPt j)) - f (P.leftPt j))
  let dFun : ℕ → ℝ → ℝ := fun k x => TINT_DEF_00044_varCum a f x - sFun (Pseq k) x
  have hs_sub : ∀ (P : TINT_DEF_00003_Partition a b hab) (u v : ℝ),
      u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      sFun P v - sFun P u ≤ TINT_DEF_00011_totalVar u v f := fun P u v hu hv huv => by
    have hdiff : sFun P v - sFun P u =
        ∑ j : Fin P.n, sgnOf P j *
          (f (min (max v (P.leftPt j)) (P.rightPt j)) -
           f (min (max u (P.leftPt j)) (P.rightPt j))) := by
      dsimp only [sFun]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    have hstep : ∀ j : Fin P.n,
        sgnOf P j * (f (min (max v (P.leftPt j)) (P.rightPt j)) -
          f (min (max u (P.leftPt j)) (P.rightPt j))) ≤
          TINT_DEF_00011_totalVar (min (max u (P.leftPt j)) (P.rightPt j))
            (min (max v (P.leftPt j)) (P.rightPt j)) f := fun j => by
      let u' := min (max u (P.leftPt j)) (P.rightPt j)
      let v' := min (max v (P.leftPt j)) (P.rightPt j)
      have hlr : P.leftPt j ≤ P.rightPt j := le_of_lt (P.leftPt_lt_rightPt j)
      have hu'_I : u' ∈ Set.Icc (P.leftPt j) (P.rightPt j) :=
        ⟨le_min (le_max_right _ _) hlr, min_le_right _ _⟩
      have hv'_I : v' ∈ Set.Icc (P.leftPt j) (P.rightPt j) :=
        ⟨le_min (le_max_right _ _) hlr, min_le_right _ _⟩
      have huv' : u' ≤ v' := min_le_min_right _ (max_le_max_right _ huv)
      have hsgn : |sgnOf P j| = 1 := by dsimp [sgnOf]; split_ifs <;> norm_num
      have hle_abs : sgnOf P j * (f v' - f u') ≤ |f v' - f u'| := by
        calc sgnOf P j * (f v' - f u') ≤ |sgnOf P j * (f v' - f u')| := le_abs_self _
          _ = |f v' - f u'| := by rw [abs_mul, hsgn, one_mul]
      refine le_trans hle_abs ?_
      rcases eq_or_lt_of_le huv' with heq | hlt
      · change |f v' - f u'| ≤ TINT_DEF_00011_totalVar u' v' f
        rw [show v' = u' from heq.symm, sub_self, abs_zero, TINT_DEF_00011_totalVar_self]
      · exact abs_sub_le_totalVar hlt (isBV_subinterval hab hf
          (le_trans (P.subset_Icc _ (P.pts_mem ⟨j.val, by omega⟩)).1 hu'_I.1) hlt
          (le_trans hv'_I.2 (P.subset_Icc _ (P.pts_mem ⟨j.val + 1, by omega⟩)).2))
    have hsum_tv : ∀ m (hm : m ≤ P.n),
        ∑ j : Fin m, TINT_DEF_00011_totalVar
          (min (max u (P.pts ⟨j.val, by omega⟩)) (P.pts ⟨j.val + 1, by omega⟩))
          (min (max v (P.pts ⟨j.val, by omega⟩)) (P.pts ⟨j.val + 1, by omega⟩)) f =
        TINT_DEF_00011_totalVar (min (max u a) (P.pts ⟨m, by omega⟩))
          (min (max v a) (P.pts ⟨m, by omega⟩)) f := by
      intro m hm; induction m with
      | zero =>
        rw [Fin.sum_univ_zero, partition_pts_zero P,
            min_eq_right (le_max_right u a), min_eq_right (le_max_right v a),
            TINT_DEF_00011_totalVar_self]
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        let p := P.pts ⟨m, by omega⟩
        let q := P.pts ⟨m + 1, by omega⟩
        have hap : a ≤ p := (P.subset_Icc _ (P.pts_mem ⟨m, by omega⟩)).1
        have hpq : p ≤ q := le_of_lt (P.pts_strictMono (show (⟨m, by omega⟩ : Fin (P.n + 1)) < ⟨m + 1, by omega⟩ by simp))
        have hqb : q ≤ b := (P.subset_Icc _ (P.pts_mem ⟨m + 1, by omega⟩)).2
        have hmu : max u a = u := max_eq_left hu.1
        have hmv : max v a = v := max_eq_left hv.1
        rw [hmu, hmv]
        by_cases hup : u ≤ p
        · by_cases hvp : v ≤ p
          · have e1 : min (max u p) q = p := by rw [max_eq_right hup, min_eq_left hpq]
            have e2 : min (max v p) q = p := by rw [max_eq_right hvp, min_eq_left hpq]
            rw [min_eq_left hup, min_eq_left hvp, min_eq_left (le_trans hup hpq),
                min_eq_left (le_trans hvp hpq), e1, e2, TINT_DEF_00011_totalVar_self, add_zero]
          · have hvp' : p < v := lt_of_not_ge hvp
            rw [min_eq_left hup, min_eq_right (le_of_lt hvp'),
                min_eq_left (le_trans hup hpq), max_eq_right hup, min_eq_left hpq,
                max_eq_left (le_of_lt hvp')]
            have heq := varCum_sub_eq hab hf hu.1 (le_trans hup (le_min (le_of_lt hvp') hpq))
              (le_trans (min_le_right _ _) hqb)
            have heq1 := varCum_sub_eq hab hf hu.1 hup (le_trans hpq hqb)
            have heq2 := varCum_sub_eq hab hf hap (le_min (le_of_lt hvp') hpq)
              (le_trans (min_le_right _ _) hqb)
            linarith
        · have hup' : p < u := lt_of_not_ge hup
          rw [min_eq_right (le_of_lt hup'), min_eq_right (le_trans (le_of_lt hup') huv),
              TINT_DEF_00011_totalVar_self, zero_add, max_eq_left (le_of_lt hup'),
              max_eq_left (le_trans (le_of_lt hup') huv)]
    calc ∑ j : Fin P.n, sgnOf P j *
            (f (min (max v (P.leftPt j)) (P.rightPt j)) -
             f (min (max u (P.leftPt j)) (P.rightPt j)))
        ≤ ∑ j : Fin P.n, TINT_DEF_00011_totalVar
            (min (max u (P.leftPt j)) (P.rightPt j))
            (min (max v (P.leftPt j)) (P.rightPt j)) f := Finset.sum_le_sum fun j _ => hstep j
      _ = TINT_DEF_00011_totalVar u v f := by
          have := hsum_tv P.n le_rfl
          rw [partition_pts_last P, max_eq_left hu.1, max_eq_left hv.1,
              min_eq_left hu.2, min_eq_left hv.2] at this
          exact this
  have hd_mono : ∀ k : ℕ, MonotoneOn (dFun k) (Set.Icc a b) := fun k u hu v hv huv => by
    dsimp only [dFun]
    have hd := varCum_sub_eq hab hf hu.1 huv hv.2
    linarith [hs_sub (Pseq k) u v hu hv huv]
  have hd_a : ∀ k : ℕ, dFun k a = 0 := fun k => by
    dsimp only [dFun, sFun]
    rw [TINT_DEF_00044_varCum, TINT_DEF_00011_totalVar_self, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hap : a ≤ (Pseq k).leftPt j := ((Pseq k).subset_Icc _ ((Pseq k).pts_mem ⟨j.val, by omega⟩)).1
    rw [max_eq_right hap, min_eq_left (le_of_lt ((Pseq k).leftPt_lt_rightPt j)), sub_self, mul_zero]
  have hd_b : ∀ k : ℕ, dFun k b = TINT_DEF_00011_totalVar a b f - TINT_DEF_00011_partitionVar f (Pseq k) :=
    fun k => by
      dsimp only [dFun, sFun, TINT_DEF_00044_varCum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrb : (Pseq k).rightPt j ≤ b := ((Pseq k).subset_Icc _ ((Pseq k).pts_mem ⟨j.val + 1, by omega⟩)).2
      rw [max_eq_left (le_trans (le_of_lt ((Pseq k).leftPt_lt_rightPt j)) hrb),
          min_eq_right hrb]
      dsimp [sgnOf]; split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hs)]
  have hd_sum : ∀ x ∈ Set.Icc a b, Summable (fun k => dFun k x) := fun x hx => by
    refine Summable.of_nonneg_of_le
      (fun k => by rw [← hd_a k]; exact hd_mono k ⟨le_rfl, le_of_lt hab⟩ hx hx.1)
      (fun k => le_trans (hd_mono k hx ⟨le_of_lt hab, le_rfl⟩ hx.2) (by rw [hd_b k]; exact le_of_lt (hPseq k)))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hfub := (TINT_COR_00019_fubini_1915_monotone_series hab dFun hd_mono hd_sum).2
  -- Conjunto numerable de nodos de todas las particiones `Pseq k`
  let nodesAll : Set ℝ := ⋃ k : ℕ, ((Pseq k).nodes : Set ℝ)
  have hnodes_count : nodesAll.Countable :=
    Set.countable_iUnion fun k => ((Pseq k).nodes).countable_toSet
  have hnodes_null : nodesAll ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
      TINT_DEF_00022_lebesgueMeasure1D nodesAll = 0 := by
    by_cases hne : nodesAll.Nonempty
    · obtain ⟨en, hen⟩ := hnodes_count.exists_eq_range hne
      have hEq : nodesAll = ⋃ m : ℕ, {en m} := by rw [hen]; ext x; simp [eq_comm]
      rw [hEq]
      have hsm : ∀ m : ℕ, ({en m} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := fun m => by
        have hv : TINT_DEF_00022_embed1D '' {en m} = TINT_DEF_00018_closedBox (fun _ : Fin 1 => en m) (fun _ => en m) := by
          ext z; constructor
          · rintro ⟨x, rfl, rfl⟩ i; fin_cases i; exact ⟨le_rfl, le_rfl⟩
          · intro hz; exact ⟨en m, rfl, funext fun i => by
              fin_cases i
              have hz0 : en m ≤ z 0 ∧ z 0 ≤ en m := hz 0
              exact (le_antisymm hz0.2 hz0.1).symm⟩
        have h0 : TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {en m}) = 0 := by
          rw [hv]
          have := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => en m) (fun _ => en m) (fun _ => le_rfl)
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_self] at this
          rw [this, ofReal_of_nonneg le_rfl]; rfl
        intro A
        change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) =
          (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ {en m})) +
          (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A \ {en m}))
        refine le_antisymm ?_ ?_
        · rw [show TINT_DEF_00022_embed1D '' A =
              (TINT_DEF_00022_embed1D '' (A ∩ {en m})) ∪ (TINT_DEF_00022_embed1D '' (A \ {en m})) by
            rw [← Set.image_union, Set.inter_union_sdiff]]
          exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
        · have h1 : (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∩ {en m})) = 0 :=
            le_antisymm (le_trans ((TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.inter_subset_right))
              (le_of_eq h0)) (TINT_DEF_00015_NNExtReal.zero_le _)
          rw [h1, zero_add]
          exact (TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono Set.sdiff_subset)
      have hs0 : ∀ m : ℕ, TINT_DEF_00022_lebesgueMeasure1D {en m} = 0 := fun m => by
        have hv : TINT_DEF_00022_embed1D '' {en m} = TINT_DEF_00018_closedBox (fun _ : Fin 1 => en m) (fun _ => en m) := by
          ext z; constructor
          · rintro ⟨x, rfl, rfl⟩ i; fin_cases i; exact ⟨le_rfl, le_rfl⟩
          · intro hz; exact ⟨en m, rfl, funext fun i => by
              fin_cases i
              have hz0 : en m ≤ z 0 ∧ z 0 ≤ en m := hz 0
              exact (le_antisymm hz0.2 hz0.1).symm⟩
        change TINT_PRO_00027_lebesgueOuter 1 (TINT_DEF_00022_embed1D '' {en m}) = 0
        rw [hv]
        have := (TINT_THM_00025_box_vol (n := 1)).1 (fun _ => en m) (fun _ => en m) (fun _ => le_rfl)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, sub_self] at this
        rw [this, ofReal_of_nonneg le_rfl]; rfl
      refine ⟨TINT_DEF_00022_lebesgueSigma1D.iUnion_mem _ hsm,
        le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)⟩
      exact le_trans (TINT_PRO_00026_countable_subadditivity TINT_DEF_00022_lebesgueMeasure1D _ hsm)
        (nnSup_le (by rintro _ ⟨K, rfl⟩; simp [TINT_DEF_00016_partialSum, hs0]))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨TINT_DEF_00022_lebesgueSigma1D.empty_mem, TINT_DEF_00022_lebesgueMeasure1D.empty⟩
  obtain ⟨NF, hNF_m, hNF_0, hNF_p⟩ := hfub
  let NT : Set ℝ := { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt (TINT_DEF_00044_varCum a f) L x }
  let Nall := M0 ∪ NT ∪ NF ∪ nodesAll
  have hNall_m : Nall ∈ TINT_DEF_00022_lebesgueSigma1D.sets :=
    TINT_DEF_00022_lebesgueSigma1D.union_mem
      (TINT_DEF_00022_lebesgueSigma1D.union_mem
        (TINT_DEF_00022_lebesgueSigma1D.union_mem hM0_m hTd.1) hNF_m) hnodes_null.1
  have hNall_0 : TINT_DEF_00022_lebesgueMeasure1D Nall = 0 := by
    refine le_antisymm ?_ (TINT_DEF_00015_NNExtReal.zero_le _)
    have hun : ∀ A B : Set ℝ, TINT_DEF_00022_lebesgueMeasure1D (A ∪ B) ≤
        TINT_DEF_00022_lebesgueMeasure1D A + TINT_DEF_00022_lebesgueMeasure1D B := fun A B => by
      change (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' (A ∪ B)) ≤
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' A) +
        (TINT_PRO_00027_lebesgueOuter 1).toFun (TINT_DEF_00022_embed1D '' B)
      rw [Set.image_union]; exact (TINT_PRO_00027_lebesgueOuter 1).union_le _ _
    calc TINT_DEF_00022_lebesgueMeasure1D Nall
        ≤ TINT_DEF_00022_lebesgueMeasure1D (M0 ∪ NT ∪ NF) + TINT_DEF_00022_lebesgueMeasure1D nodesAll := hun _ _
      _ ≤ (TINT_DEF_00022_lebesgueMeasure1D (M0 ∪ NT) + TINT_DEF_00022_lebesgueMeasure1D NF) + 0 :=
          add_le_add' (hun _ _) (le_of_eq hnodes_null.2)
      _ ≤ ((TINT_DEF_00022_lebesgueMeasure1D M0 + TINT_DEF_00022_lebesgueMeasure1D NT) + 0) + 0 :=
          add_le_add' (add_le_add' (hun _ _) (le_of_eq hNF_0)) le_rfl
      _ = 0 := by rw [hbig_0, hTd.2.1]; simp
  have hae_T : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt (TINT_DEF_00044_varCum a f) |deriv f x| x) := by
    refine ⟨Nall, hNall_m, hNall_0, fun x hxNot hxI => ?_⟩
    have hxM0 : x ∉ M0 := fun h => hxNot (Or.inl (Or.inl (Or.inl h)))
    have hxNT : x ∉ NT := fun h => hxNot (Or.inl (Or.inl (Or.inr h)))
    have hxNF : x ∉ NF := fun h => hxNot (Or.inl (Or.inr h))
    have hxno : x ∉ nodesAll := fun h => hxNot (Or.inr h)
    have hxa : a < x := lt_of_le_of_ne hxI.1 (fun h => hxM0 (Or.inr (Or.inl h.symm)))
    have hxb : x < b := lt_of_le_of_ne hxI.2 (fun h => hxM0 (Or.inr (Or.inr h)))
    have hPex : ∃ LP, HasDerivAt (TINT_DEF_00044_posVar a f) LP x := by
      by_contra hn; exact hxM0 (Or.inl (Or.inl ⟨hxI, hn⟩))
    have hNex : ∃ LN, HasDerivAt (TINT_DEF_00044_negVar a f) LN x := by
      by_contra hn; exact hxM0 (Or.inl (Or.inr ⟨hxI, hn⟩))
    obtain ⟨LP, hLP⟩ := hPex; obtain ⟨LN, hLN⟩ := hNex
    have hfev : f =ᶠ[nhds x] fun t => f a + TINT_DEF_00044_posVar a f t - TINT_DEF_00044_negVar a f t :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hxa, hxb⟩) fun t ht => by
        linarith [hJ.2.2.2.2.2.2.1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
    have hfd : HasDerivAt f (LP - LN) x :=
      (((hasDerivAt_const x (f a)).add hLP).sub hLN).congr_of_eventuallyEq hfev |>.congr_deriv (by ring)
    have hTex : ∃ LT, HasDerivAt (TINT_DEF_00044_varCum a f) LT x := by
      by_contra hn; exact hxNT ⟨hxI, hn⟩
    obtain ⟨LT, hLT⟩ := hTex
    have hle_abs : |LP - LN| ≤ LT := by
      have hnonneg : ∀ t ∈ Set.Ioo x b, |f t - f x| / (t - x) ≤ (TINT_DEF_00044_varCum a f t - TINT_DEF_00044_varCum a f x) / (t - x) :=
        fun t ht => by
          refine div_le_div_of_nonneg_right ?_ (by linarith [ht.1])
          rw [varCum_sub_eq hab hf hxI.1 (le_of_lt ht.1) (le_of_lt ht.2)]
          exact abs_sub_le_totalVar ht.1 (isBV_subinterval hab hf hxI.1 ht.1 (le_of_lt ht.2))
      have htR : Tendsto (fun t => (f t - f x) / (t - x)) (nhdsWithin x (Set.Ioo x b)) (nhds (LP - LN)) := by
        have htr := (hasDerivAt_iff_tendsto_slope.mp hfd).mono_left
          (nhdsWithin_mono x (fun t (ht : t ∈ Set.Ioo x b) => ne_of_gt ht.1))
        exact htr.congr fun t => by simp [slope_def_field]
      have htTR : Tendsto (fun t => (TINT_DEF_00044_varCum a f t - TINT_DEF_00044_varCum a f x) / (t - x))
          (nhdsWithin x (Set.Ioo x b)) (nhds LT) := by
        have htr := (hasDerivAt_iff_tendsto_slope.mp hLT).mono_left
          (nhdsWithin_mono x (fun t (ht : t ∈ Set.Ioo x b) => ne_of_gt ht.1))
        exact htr.congr fun t => by simp [slope_def_field]
      haveI : (nhdsWithin x (Set.Ioo x b)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (ne_of_lt hxb)]; exact ⟨le_rfl, le_of_lt hxb⟩)
      exact le_of_tendsto_of_tendsto htR.abs htTR
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
          simpa [abs_div, abs_of_pos (show 0 < t - x by linarith [ht.1])] using hnonneg t ht)
    -- Para cada `k`, `x` está en el interior de un subintervalo `(x_{j}, x_{j+1})` de `Pseq k`
    have hdk_deriv : ∀ k : ℕ, ∃ σ : ℝ, |σ| = 1 ∧
        HasDerivAt (dFun k) (LT - σ * (LP - LN)) x := fun k => by
      have hne_node : x ∉ (Pseq k).nodes := fun hm => hxno (Set.mem_iUnion.mpr ⟨k, hm⟩)
      have hcov : ∃ j : Fin (Pseq k).n, (Pseq k).leftPt j < x ∧ x < (Pseq k).rightPt j := by
        let S : Finset (Fin ((Pseq k).n + 1)) := Finset.univ.filter fun i => (Pseq k).pts i < x
        have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by change (Pseq k).pts ⟨0, by omega⟩ < x; rw [partition_pts_zero (Pseq k)]; exact hxa⟩⟩
        let i0 := S.max' hS_ne
        have hi0_lt : (Pseq k).pts i0 < x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hi0_lt_n : i0.val < (Pseq k).n := by
          by_contra hn; push Not at hn
          have hi0_le : i0.val ≤ (Pseq k).n := Nat.le_of_lt_succ i0.isLt
          have heq : i0 = ⟨(Pseq k).n, by omega⟩ := Fin.ext (le_antisymm hi0_le hn)
          rw [heq, partition_pts_last (Pseq k)] at hi0_lt; linarith
        refine ⟨⟨i0.val, hi0_lt_n⟩, hi0_lt, ?_⟩
        by_contra hge; push Not at hge
        have hne_eq : (Pseq k).pts ⟨i0.val + 1, by omega⟩ ≠ x := fun heq =>
          hne_node (by rw [← heq]; exact (Pseq k).pts_mem _)
        have hlt_x : (Pseq k).pts ⟨i0.val + 1, by omega⟩ < x := lt_of_le_of_ne hge hne_eq
        have hmemS : (⟨i0.val + 1, by omega⟩ : Fin ((Pseq k).n + 1)) ∈ S := by simp [S, hlt_x]
        have hle := Finset.le_max' S _ hmemS
        change i0.val + 1 ≤ i0.val at hle; omega
      obtain ⟨j₀, hjL, hjR⟩ := hcov
      have hev : sFun (Pseq k) =ᶠ[nhds x] fun t =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (Pseq k).n => j ≠ j₀),
            sgnOf (Pseq k) j * (f (min (max x ((Pseq k).leftPt j)) ((Pseq k).rightPt j)) - f ((Pseq k).leftPt j))) +
          sgnOf (Pseq k) j₀ * (f t - f ((Pseq k).leftPt j₀)) := by
        refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hjL, hjR⟩) fun t ht => ?_
        dsimp only [sFun]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm]
        congr 1
        · have hfilt : Finset.univ.filter (fun j : Fin (Pseq k).n => j ≠ j₀) = Finset.univ.erase j₀ := by
            ext j; simp
          rw [hfilt]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle_t : (Pseq k).rightPt j ≤ (Pseq k).leftPt j₀ :=
              (Pseq k).pts.monotone (show (⟨j.val + 1, by omega⟩ : Fin ((Pseq k).n + 1)) ≤ ⟨j₀.val, by omega⟩ from Nat.succ_le_of_lt hlt)
            rw [max_eq_left (le_trans (le_of_lt ((Pseq k).leftPt_lt_rightPt j)) (le_trans hle_t (le_of_lt ht.1))),
                min_eq_right (le_trans hle_t (le_of_lt ht.1)),
                max_eq_left (le_trans (le_of_lt ((Pseq k).leftPt_lt_rightPt j)) (le_trans hle_t (le_of_lt hjL))),
                min_eq_right (le_trans hle_t (le_of_lt hjL))]
          · have hge_t : (Pseq k).rightPt j₀ ≤ (Pseq k).leftPt j :=
              (Pseq k).pts.monotone (show (⟨j₀.val + 1, by omega⟩ : Fin ((Pseq k).n + 1)) ≤ ⟨j.val, by omega⟩ from Nat.succ_le_of_lt hgt)
            rw [max_eq_right (le_trans (le_of_lt ht.2) hge_t),
                min_eq_left (le_of_lt ((Pseq k).leftPt_lt_rightPt j)),
                max_eq_right (le_trans (le_of_lt hjR) hge_t),
                min_eq_left (le_of_lt ((Pseq k).leftPt_lt_rightPt j))]
        · rw [max_eq_left (le_of_lt ht.1), min_eq_left (le_of_lt ht.2)]
      have hsd : HasDerivAt (sFun (Pseq k)) (sgnOf (Pseq k) j₀ * (LP - LN)) x :=
        ((hasDerivAt_const x _).add ((hfd.sub (hasDerivAt_const x _)).const_mul _)).congr_of_eventuallyEq hev
          |>.congr_deriv (by ring)
      exact ⟨sgnOf (Pseq k) j₀, by dsimp [sgnOf]; split_ifs <;> norm_num, hLT.sub hsd⟩
    have hsum_d := (hNF_p x hxNF hxI).1
    have htend0 : Tendsto (fun k => deriv (dFun k) x) atTop (nhds 0) := hsum_d.tendsto_atTop_zero
    have hge_le : ∀ k : ℕ, 0 ≤ LT - |LP - LN| ∧ LT - |LP - LN| ≤ deriv (dFun k) x := fun k => by
      obtain ⟨σ, hσ, hdk⟩ := hdk_deriv k
      rw [hdk.deriv]
      have : σ * (LP - LN) ≤ |LP - LN| :=
        le_trans (le_abs_self _) (by rw [abs_mul, hσ, one_mul])
      exact ⟨by linarith, by linarith⟩
    have hLT_eq : LT = |LP - LN| := by
      have h1 : LT - |LP - LN| ≤ 0 := ge_of_tendsto htend0 (Filter.Eventually.of_forall fun k => (hge_le k).2)
      linarith [(hge_le 0).1]
    rw [hfd.deriv, ← hLT_eq]; exact hLT
  exact ⟨hN_pair.1, hN_pair.2, hmeas_fp, hint_bd, hae_T⟩

/-! ## `TINT-CEX-00027` — Separación estricta `C([0, 1]) ⊈ BV([0, 1])` -/

/-- Testigo `f(x) := x · sin(π / x)` para `x ≠ 0` y `f(0) := 0` (con `sin` y `π` propios de Cap. 4). -/
noncomputable def TINT_CEX_00027_xSinPiOverX (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * TINT_DEF_00013_sin (TINT_PRO_00021_pi / x)

/-- `TINT-CEX-00027`: `x sin(π / x)` es continua en `[0, 1]`, pero no pertenece a `BV([0, 1])`. -/
theorem TINT_CEX_00027_xSinPiOverX_cont_not_bv :
    ContinuousOn TINT_CEX_00027_xSinPiOverX (Set.Icc 0 1) ∧
    ¬ TINT_DEF_00011_IsBV zero_lt_one TINT_CEX_00027_xSinPiOverX := by
  have hsin_cont : Continuous TINT_DEF_00013_sin :=
    continuous_iff_continuousAt.mpr fun x => (TINT_PRO_00021_deriv.2.2.2.1 x).continuousAt
  have hcont : ContinuousOn TINT_CEX_00027_xSinPiOverX (Set.Icc 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y hy hd => ?_⟩
      rw [Real.dist_eq, sub_zero] at hd
      rw [Real.dist_eq]
      unfold TINT_CEX_00027_xSinPiOverX
      by_cases hy0 : y = 0
      · simpa [hy0] using hε
      · rw [if_neg hy0, if_pos rfl, sub_zero, abs_mul]
        calc |y| * |TINT_DEF_00013_sin (TINT_PRO_00021_pi / y)|
            ≤ |y| * 1 := mul_le_mul_of_nonneg_left (TINT_PRO_00021_pythagorean _).2.1 (abs_nonneg _)
          _ = |y| := mul_one _
          _ < ε := hd
    · have hc : ContinuousAt (fun t => t * TINT_DEF_00013_sin (TINT_PRO_00021_pi / t)) x :=
        continuousAt_id.mul (hsin_cont.continuousAt.comp (continuousAt_const.div continuousAt_id hx0))
      have hev : TINT_CEX_00027_xSinPiOverX =ᶠ[nhds x] fun t => t * TINT_DEF_00013_sin (TINT_PRO_00021_pi / t) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun t ht => if_neg ht
      exact (hc.congr hev.symm).continuousWithinAt
  have hnot_bv : ¬ TINT_DEF_00011_IsBV zero_lt_one TINT_CEX_00027_xSinPiOverX := by
    classical
    intro hbv
    -- Para cada `m ≥ 2`, nodos `x_k := 1 / (k + 1/2)` para `k = 1, ..., m`
    have hval : ∀ k : ℕ, 1 ≤ k →
        TINT_CEX_00027_xSinPiOverX (1 / ((k : ℝ) + 1 / 2)) =
          (-1 : ℝ) ^ k / ((k : ℝ) + 1 / 2) := fun k _ => by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
      unfold TINT_CEX_00027_xSinPiOverX
      rw [if_neg (by positivity)]
      have harg : TINT_PRO_00021_pi / (1 / ((k : ℝ) + 1 / 2)) =
          (k : ℝ) * TINT_PRO_00021_pi + TINT_PRO_00021_pi / 2 := by
        rw [div_div_eq_mul_div, div_one]; ring
      rw [harg, (TINT_PRO_00021_pi_and_zeros.2.2.2.2.1 ((k : ℝ) * TINT_PRO_00021_pi)).1,
          (TINT_PRO_00021_pi_and_zeros.2.2.2.2.2 k).2]
      ring
    have hlower : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / k ≤
          TINT_DEF_00011_totalVar 0 1 TINT_CEX_00027_xSinPiOverX := fun m hm => by
      let nd : Finset ℝ := insert 0 (insert 1 ((Finset.Icc 1 m).image fun k : ℕ => 1 / ((k : ℝ) + 1 / 2)))
      have hnd_iff : ∀ z : ℝ, z ∈ nd ↔ z = 0 ∨ z = 1 ∨ ∃ k ∈ Finset.Icc 1 m, 1 / ((k : ℝ) + 1 / 2) = z := by
        intro z; simp [nd]
      have hP_ex : ∃ P : TINT_DEF_00003_Partition 0 1 zero_lt_one, P.nodes = nd :=
        ⟨{ nodes := nd
           left_mem := (hnd_iff 0).mpr (Or.inl rfl)
           right_mem := (hnd_iff 1).mpr (Or.inr (Or.inl rfl))
           subset_Icc := fun z hz => by
             rcases (hnd_iff z).mp hz with rfl | rfl | ⟨k, hk, rfl⟩
             · exact ⟨le_rfl, zero_le_one⟩
             · exact ⟨zero_le_one, le_rfl⟩
             · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
               exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩ }, rfl⟩
      obtain ⟨P, hPn⟩ := hP_ex
      have hterm : ∀ k ∈ Finset.Icc 2 m,
          ∃ j : Fin P.n, P.leftPt j = 1 / ((k : ℝ) + 1 / 2) ∧
            P.rightPt j = 1 / (((k - 1 : ℕ) : ℝ) + 1 / 2) := fun k hk => by
        obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
        have hL_m : 1 / ((k : ℝ) + 1 / 2) ∈ P.nodes := by
          rw [hPn, hnd_iff]; exact Or.inr (Or.inr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hkm⟩, rfl⟩)
        have hR_m : 1 / (((k - 1 : ℕ) : ℝ) + 1 / 2) ∈ P.nodes := by
          rw [hPn, hnd_iff]; exact Or.inr (Or.inr ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        obtain ⟨iL, hiL⟩ := partition_mem_pts P hL_m
        obtain ⟨iR, hiR⟩ := partition_mem_pts P hR_m
        have hlt_pt : P.pts iL < P.pts iR := by
          rw [hiL, hiR]
          have hcast : ((k - 1 : ℕ) : ℝ) + 1 / 2 < (k : ℝ) + 1 / 2 := by
            have : (k - 1 : ℕ) < k := by omega
            have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast this
            linarith
          exact one_div_lt_one_div_of_lt (by positivity) hcast
        have hi_lt : iL.val < iR.val := P.pts.lt_iff_lt.mp hlt_pt
        have hiR_eq : iR.val = iL.val + 1 := by
          by_contra hne
          have hmid_i : iL.val + 1 < iR.val := by omega
          have hmem : P.pts ⟨iL.val + 1, by omega⟩ ∈ nd := by rw [← hPn]; exact P.pts_mem ⟨iL.val + 1, by omega⟩
          have hgt : 1 / ((k : ℝ) + 1 / 2) < P.pts ⟨iL.val + 1, by omega⟩ := by
            rw [← hiL]; exact P.pts_strictMono (show iL < ⟨iL.val + 1, by omega⟩ from Nat.lt_succ_self iL.val)
          have hlt' : P.pts ⟨iL.val + 1, by omega⟩ < 1 / (((k - 1 : ℕ) : ℝ) + 1 / 2) := by
            rw [← hiR]; exact P.pts_strictMono (show (⟨iL.val + 1, by omega⟩ : Fin (P.n + 1)) < iR from hmid_i)
          rcases (hnd_iff _).mp hmem with h0 | h1 | ⟨r, hr_mem, hr⟩
          · rw [h0] at hgt; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1 / 2) by positivity]
          · rw [h1] at hlt'
            have : 1 / (((k - 1 : ℕ) : ℝ) + 1 / 2) < 1 := by
              rw [div_lt_one (by positivity)]
              have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
              linarith
            linarith
          · rw [← hr] at hgt hlt'
            have h1' : (r : ℝ) + 1 / 2 < (k : ℝ) + 1 / 2 := (one_div_lt_one_div (by positivity) (by positivity)).mp hgt
            have h2' : ((k - 1 : ℕ) : ℝ) + 1 / 2 < (r : ℝ) + 1 / 2 := (one_div_lt_one_div (by positivity) (by positivity)).mp hlt'
            have hrk1 : r < k := by exact_mod_cast (show (r : ℝ) < k by linarith)
            have hrk2 : k - 1 < r := by exact_mod_cast (show ((k - 1 : ℕ) : ℝ) < r by linarith)
            omega
        refine ⟨⟨iL.val, by omega⟩, hiL, ?_⟩
        change P.pts ⟨iL.val + 1, by omega⟩ = _
        rwa [show (⟨iL.val + 1, by omega⟩ : Fin (P.n + 1)) = iR from Fin.ext hiR_eq.symm]
      let gIdx : ℕ → Fin P.n := fun k =>
        if hk : k ∈ Finset.Icc 2 m then (hterm k hk).choose else ⟨0, P.n_pos⟩
      have hinj : Set.InjOn gIdx (Finset.Icc 2 m : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq => by
        have h1 := (hterm k₁ hk₁).choose_spec.1
        have h2 := (hterm k₂ hk₂).choose_spec.1
        have he1 : gIdx k₁ = (hterm k₁ hk₁).choose := dif_pos hk₁
        have he2 : gIdx k₂ = (hterm k₂ hk₂).choose := dif_pos hk₂
        have hpeq : 1 / ((k₁ : ℝ) + 1 / 2) = 1 / ((k₂ : ℝ) + 1 / 2) := by
          rw [← h1, ← he1, heq, he2, h2]
        have : (k₁ : ℝ) = (k₂ : ℝ) := by
          have hp1 : (0 : ℝ) < (k₁ : ℝ) + 1 / 2 := by positivity
          have hp2 : (0 : ℝ) < (k₂ : ℝ) + 1 / 2 := by positivity
          field_simp [hp1.ne', hp2.ne'] at hpeq; linarith
        exact_mod_cast this
      have hterm_bd : ∀ k ∈ Finset.Icc 2 m,
          (1 : ℝ) / k ≤ |TINT_CEX_00027_xSinPiOverX (P.rightPt (gIdx k)) -
            TINT_CEX_00027_xSinPiOverX (P.leftPt (gIdx k))| := fun k hk => by
        obtain ⟨hk2, _⟩ := Finset.mem_Icc.mp hk
        have hs := (hterm k hk).choose_spec
        have he : gIdx k = (hterm k hk).choose := dif_pos hk
        rw [he, hs.1, hs.2, hval k (by omega), hval (k - 1) (by omega)]
        have hpow : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        have hfactor : (-1 : ℝ) ^ (k - 1) / (((k - 1 : ℕ) : ℝ) + 1 / 2) - (-1 : ℝ) ^ k / ((k : ℝ) + 1 / 2) =
            -((-1 : ℝ) ^ k) * (1 / (((k - 1 : ℕ) : ℝ) + 1 / 2) + 1 / ((k : ℝ) + 1 / 2)) := by
          rw [hpow]; ring
        rw [hfactor, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (by positivity)]
        have hlt_d : ((k - 1 : ℕ) : ℝ) + 1 / 2 < (k : ℝ) + 1 / 2 := by
          have : ((k - 1 : ℕ) : ℝ) < k := by exact_mod_cast (show k - 1 < k by omega)
          linarith
        have h1 : 1 / ((k : ℝ) + 1 / 2) < 1 / (((k - 1 : ℕ) : ℝ) + 1 / 2) :=
          one_div_lt_one_div_of_lt (by positivity) hlt_d
        have h2 : (1 : ℝ) / k ≤ 2 / ((k : ℝ) + 1 / 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          linarith
        have h2' : 2 / ((k : ℝ) + 1 / 2) = 1 / ((k : ℝ) + 1 / 2) + 1 / ((k : ℝ) + 1 / 2) := by ring
        linarith
      have hs1 : ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / k ≤
          ∑ k ∈ Finset.Icc 2 m, |TINT_CEX_00027_xSinPiOverX (P.rightPt (gIdx k)) -
            TINT_CEX_00027_xSinPiOverX (P.leftPt (gIdx k))| :=
        Finset.sum_le_sum hterm_bd
      have hs2 : ∑ k ∈ Finset.Icc 2 m, |TINT_CEX_00027_xSinPiOverX (P.rightPt (gIdx k)) -
            TINT_CEX_00027_xSinPiOverX (P.leftPt (gIdx k))| =
          ∑ j ∈ (Finset.Icc 2 m).image gIdx,
            |TINT_CEX_00027_xSinPiOverX (P.rightPt j) - TINT_CEX_00027_xSinPiOverX (P.leftPt j)| :=
        (Finset.sum_image (f := fun j : Fin P.n =>
          |TINT_CEX_00027_xSinPiOverX (P.rightPt j) - TINT_CEX_00027_xSinPiOverX (P.leftPt j)|) hinj).symm
      have hs3 : ∑ j ∈ (Finset.Icc 2 m).image gIdx,
            |TINT_CEX_00027_xSinPiOverX (P.rightPt j) - TINT_CEX_00027_xSinPiOverX (P.leftPt j)| ≤
          TINT_DEF_00011_partitionVar TINT_CEX_00027_xSinPiOverX P := by
        unfold TINT_DEF_00011_partitionVar
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      exact le_trans hs1 (le_trans (le_of_eq hs2) (le_trans hs3 (partitionVar_le_totalVar hbv P)))
    -- Cota diádica elemental de la serie armónica: `j / 2 ≤ ∑_{k=2}^{2^j} 1 / k`
    have hdyadic : ∀ j : ℕ, 1 ≤ j →
        (j : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ j), (1 : ℝ) / (k : ℝ) := fun j hj => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      clear hj
      induction d with
      | zero => norm_num
      | succ d ih =>
        let B : Finset ℕ := Finset.Icc (2 ^ (1 + d) + 1) (2 ^ (1 + (d + 1)))
        have hblk : (1 : ℝ) / 2 ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) := by
          have hcard : (B.card : ℝ) = (2 : ℝ) ^ (1 + d) := by
            dsimp only [B]; rw [Nat.card_Icc, show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]
            have : 2 ^ (1 + d) * 2 + 1 - (2 ^ (1 + d) + 1) = 2 ^ (1 + d) := by omega
            rw [this]; norm_cast
          have hmin : ∀ k ∈ B,
              (1 : ℝ) / (2 : ℝ) ^ (1 + (d + 1)) ≤ (1 : ℝ) / (k : ℝ) := fun k hk => by
            have hk' := Finset.mem_Icc.mp hk
            have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (1 + (d + 1)) := by exact_mod_cast hk'.2
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le (Nat.succ_pos _) hk'.1)
            exact one_div_le_one_div_of_le hk_pos hk_le
          calc (1 : ℝ) / 2
              = (2 : ℝ) ^ (1 + d) * (1 / (2 : ℝ) ^ (1 + (d + 1))) := by
                  rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]
                  have hp : (2 : ℝ) ^ (1 + d) ≠ 0 := by positivity
                  field_simp [hp]
            _ = ∑ _k ∈ B, (1 : ℝ) / (2 : ℝ) ^ (1 + (d + 1)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard]
            _ ≤ ∑ k ∈ B, (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum hmin
        have hunion : Finset.Icc (2 : ℕ) (2 ^ (1 + (d + 1))) = Finset.Icc (2 : ℕ) (2 ^ (1 + d)) ∪ B := by
          ext k; simp only [B, Finset.mem_Icc, Finset.mem_union]
          have hpow : 2 ≤ 2 ^ (1 + d) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (1 + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow2 : 2 ^ (1 + d) < 2 ^ (1 + (d + 1)) := by
            rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ]; omega
          omega
        have hdisj : Disjoint (Finset.Icc (2 : ℕ) (2 ^ (1 + d))) B := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        rw [hunion, Finset.sum_union hdisj]
        push_cast at ih ⊢; linarith
    obtain ⟨j, hj⟩ := exists_nat_gt (2 * TINT_DEF_00011_totalVar 0 1 TINT_CEX_00027_xSinPiOverX)
    let J := max j 1
    have hJ1 : 1 ≤ J := le_max_right _ _
    have h2le : 2 ≤ 2 ^ J := calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
    have hJgt : 2 * TINT_DEF_00011_totalVar 0 1 TINT_CEX_00027_xSinPiOverX < (J : ℝ) :=
      lt_of_lt_of_le hj (by exact_mod_cast le_max_left j 1)
    linarith [hdyadic J hJ1, hlower (2 ^ J) h2le]
  exact ⟨hcont, hnot_bv⟩

end TratadoIntegracion.Chapter10.BoundedVariationLebesgue
