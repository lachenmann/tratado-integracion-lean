import TratadoIntegracion.Chapter3.OscillationMeasureZero
import TratadoIntegracion.Chapter2.AlgebraProperties

/-!
# Capítulo 3, Sección 3.3 — Criterio de Lebesgue–Vitali y el conjunto ternario de Cantor

Certificación en nivel `lean-structural` de los cuatro resultados de §3.3 de
`TINT-C03 v1.0.0`:

- `TINT-THM-00013`: Criterio de integrabilidad de Lebesgue–Vitali (`choice-use: AC_omega`).
- `TINT-COR-00004`: Composición con función exterior continua y cociente en `ℛ([a, b])`
  (`choice-use: AC_omega`).
- `TINT-EXA-00003`: Construcción recursiva del conjunto ternario de Cantor (`choice-use: none`).
- `TINT-PRO-00015`: Compacidad, contenido nulo, no numerabilidad e integrabilidad de `1_C`
  (`choice-use: none`).

Sin importaciones de teoría de la medida ni integrales preconstruidas de Mathlib (`DQA-14`).
-/

namespace TratadoIntegracion.Chapter3

open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter2.Darboux
open TratadoIntegracion.Chapter2.AlgebraProperties

/-! ### Lemas auxiliares sobre particiones para el criterio de Lebesgue–Vitali -/

private lemma exists_subinterval_Ioo {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {x : ℝ} (hx : x ∈ Set.Icc a b) (hxnot : x ∉ P.nodes) :
    ∃ k : Fin P.n, x ∈ Set.Ioo (P.leftPt k) (P.rightPt k) := by
  classical
  let S : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun i => P.pts i < x)
  have h0_mem : (0 : Fin (P.n + 1)) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [P.pts_zero]
    exact lt_of_le_of_ne hx.1 (fun heq => hxnot (heq ▸ P.left_mem))
  have hSne : S.Nonempty := ⟨0, h0_mem⟩
  let i₀ : Fin (P.n + 1) := S.max' hSne
  have hi₀_lt_x : P.pts i₀ < x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hi₀_ne_last : i₀ ≠ Fin.last P.n := by
    intro heq
    rw [heq, P.pts_last] at hi₀_lt_x
    linarith [hx.2]
  have hi₀_lt_n : i₀.val < P.n := by
    have h1 := i₀.isLt
    have h2 : i₀.val ≠ P.n := fun h => hi₀_ne_last (Fin.ext h)
    omega
  let k : Fin P.n := ⟨i₀.val, hi₀_lt_n⟩
  have hL : P.leftPt k < x := by
    have hk : k.castSucc = i₀ := Fin.ext rfl
    simpa [TINT_DEF_00003_Partition.leftPt, hk] using hi₀_lt_x
  have hR_ge : x ≤ P.rightPt k := by
    by_contra hlt
    push Not at hlt
    have hksucc_mem : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : k.succ ≤ i₀ := Finset.le_max' S k.succ hksucc_mem
    have hval : k.val + 1 ≤ i₀.val := hle
    dsimp only [k] at hval
    omega
  have hR_gt : x < P.rightPt k :=
    lt_of_le_of_ne hR_ge (fun heq => hxnot (heq ▸ P.pts_mem k.succ))
  exact ⟨k, hL, hR_gt⟩

private lemma sum_filter_width_Ico {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) :
    ∀ (m l : ℕ), (hlm : l ≤ m) → (hm : m ≤ P.n) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m), P.width k =
        P.pts ⟨m, by omega⟩ - P.pts ⟨l, by omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro l hlm _
    have hl0 : l = 0 := by omega
    subst hl0
    have hemp : Finset.univ.filter (fun k : Fin P.n => 0 ≤ k.val ∧ k.val < 0) = ∅ := by
      ext k; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | succ m ih =>
    intro l hlm hm
    by_cases hlm' : l ≤ m
    · let km : Fin P.n := ⟨m, by omega⟩
      have hfilt :
          Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          by_cases heq : k.val = m
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | hk)
          · dsimp only [km]; omega
          · omega
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin P.n => l ≤ k.val ∧ k.val < m) := by
        simp [km]
      rw [hfilt, Finset.sum_insert hnotmem, ih l hlm' (by omega)]
      have hw : P.width km = P.pts ⟨m + 1, by omega⟩ - P.pts ⟨m, by omega⟩ := rfl
      rw [hw]
      ring
    · have hl_eq : l = m + 1 := by omega
      subst hl_eq
      have hemp : Finset.univ.filter (fun k : Fin P.n => m + 1 ≤ k.val ∧ k.val < m + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, sub_self]

private lemma sum_widths_contained_in {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {u v : ℝ} (huv : u ≤ v)
    (S : Finset (Fin P.n)) (hS : ∀ k ∈ S, u ≤ P.leftPt k ∧ P.rightPt k ≤ v) :
    ∑ k ∈ S, P.width k ≤ v - u := by
  by_cases hSne : S.Nonempty
  · let kmin := S.min' hSne
    let kmax := S.max' hSne
    have hkmin_mem : kmin ∈ S := Finset.min'_mem S hSne
    have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin P.n => kmin.val ≤ k.val ∧ k.val < kmax.val + 1) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact Finset.min'_le S k hk
      · have hle : k ≤ kmax := Finset.le_max' S k hk
        exact Nat.lt_succ_of_le hle
    have hle1 : ∑ k ∈ S, P.width k ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.n => kmin.val ≤ k.val ∧ k.val < kmax.val + 1), P.width k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (P.width_pos k))
    have hle_ord : kmin.val ≤ kmax.val + 1 := by
      have : kmin ≤ kmax := Finset.min'_le S kmax hkmax_mem
      exact Nat.le_succ_of_le this
    have htel := sum_filter_width_Ico P (kmax.val + 1) kmin.val hle_ord (Nat.succ_le_of_lt kmax.isLt)
    have hL : P.pts ⟨kmin.val, by omega⟩ = P.leftPt kmin := rfl
    have hR : P.pts ⟨kmax.val + 1, by omega⟩ = P.rightPt kmax := rfl
    rw [htel, hL, hR] at hle1
    have h1 := (hS kmin hkmin_mem).1
    have h2 := (hS kmax hkmax_mem).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    linarith

private lemma subinterval_subset_of_midpoint_mem {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (k : Fin P.n) {u v : ℝ}
    (hu_in : u ∈ Set.Icc a b → u ∈ P.nodes) (hv_in : v ∈ Set.Icc a b → v ∈ P.nodes)
    (hmid : (P.leftPt k + P.rightPt k) / 2 ∈ Set.Ioo u v) :
    u ≤ P.leftPt k ∧ P.rightPt k ≤ v := by
  have hLR := P.leftPt_lt_rightPt k
  have hLa : a ≤ P.leftPt k := (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt hLR))).1
  have hRb : P.rightPt k ≤ b := (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt hLR))).2
  constructor
  · by_contra hlt
    push Not at hlt
    have hu_ab : u ∈ Set.Icc a b := ⟨by linarith, by linarith [hmid.1]⟩
    have hu_lt_R : u < P.rightPt k := by linarith [hmid.1]
    exact P.no_node_strictly_between k (hu_in hu_ab) ⟨hlt, hu_lt_R⟩
  · by_contra hlt
    push Not at hlt
    have hv_ab : v ∈ Set.Icc a b := ⟨by linarith [hmid.2], by linarith⟩
    have hL_lt_v : P.leftPt k < v := by linarith [hmid.2]
    exact P.no_node_strictly_between k (hv_in hv_ab) ⟨hL_lt_v, hlt⟩

/-! ### `TINT-THM-00013` (§3.3.1): Criterio de integrabilidad de Lebesgue–Vitali (`AC_omega`) -/

/-- `TINT-THM-00013` (`choice-use: AC_omega`): Una función acotada `f` sobre `[a, b]` pertenece
a `ℛ([a, b])` si y sólo si su conjunto de discontinuidades `D_f` tiene medida nula elemental. -/
theorem TINT_THM_00013_lebesgue_vitali {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    f ∈ TINT_NOT_00002_RiemannSet hab ↔
      TINT_DEF_00007_HasElementalMeasureZero (TINT_DEF_00006_discontSet a b f) := by
  have hbd : ∀ x ∈ Set.Icc a b, -M ≤ f x ∧ f x ≤ M :=
    fun x hx => abs_le.mp (hM x hx)
  constructor
  · -- Dirección `(→)`: `f ∈ ℛ([a, b]) → D_f` tiene medida nula elemental (`AC_omega` vía `TINT-LEM-00005`).
    intro hf
    rw [TINT_PRO_00013_discontSet_eq_iUnion hM]
    refine TINT_LEM_00005_countable_iUnion_measureZero fun k => ?_
    refine TINT_PRO_00014_contentZero_imp_measureZero ?_
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    intro ε hε
    obtain ⟨P, hP⟩ := (TINT_THM_00006_darboux_criterion hab hbd).mp hf (η * ε / 2) (by positivity)
    classical
    let Bad : Finset (Fin P.n) :=
      Finset.univ.filter (fun r : Fin P.n => η ≤ TINT_DEF_00004_subSup f P r - TINT_DEF_00004_subInf f P r)
    have hBad_sum : ∑ r ∈ Bad, P.width r < ε / 2 := by
      have h1 : η * ∑ r ∈ Bad, P.width r ≤
          ∑ r ∈ Bad, (TINT_DEF_00004_subSup f P r - TINT_DEF_00004_subInf f P r) * P.width r := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hηr := (Finset.mem_filter.mp hr).2
        exact mul_le_mul_of_nonneg_right hηr (le_of_lt (P.width_pos r))
      have h2 : ∑ r ∈ Bad, (TINT_DEF_00004_subSup f P r - TINT_DEF_00004_subInf f P r) * P.width r ≤
          TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P := by
        unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
        rw [← Finset.sum_sub_distrib]
        have hrew : ∀ r : Fin P.n,
            TINT_DEF_00004_subSup f P r * P.width r - TINT_DEF_00004_subInf f P r * P.width r =
            (TINT_DEF_00004_subSup f P r - TINT_DEF_00004_subInf f P r) * P.width r := fun _ => by ring
        simp_rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad) fun r _ _ => ?_
        have hne_r : (Set.Icc (P.leftPt r) (P.rightPt r)).Nonempty :=
          ⟨P.leftPt r, le_rfl, le_of_lt (P.leftPt_lt_rightPt r)⟩
        have hosc0 : 0 ≤ TINT_DEF_00004_subSup f P r - TINT_DEF_00004_subInf f P r :=
          (TINT_PRO_00013_setOsc_eq_sSup_abs_diff hM hne_r (P.subinterval_subset_Icc r)).2.1
        exact mul_nonneg hosc0 (le_of_lt (P.width_pos r))
      nlinarith
    have hcov_split :
        TINT_DEF_00006_oscGeSet a b f η ⊆
          (P.nodes : Set ℝ) ∪ (⋃ r ∈ Bad, Set.Ioo (P.leftPt r) (P.rightPt r)) := by
      intro x hx
      by_cases hxn : x ∈ P.nodes
      · exact Or.inl hxn
      · right
        obtain ⟨r, hr⟩ := exists_subinterval_Ioo P hx.1 hxn
        refine Set.mem_iUnion₂.mpr ⟨r, ?_, hr⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set δ := min (x - P.leftPt r) (P.rightPt r - x)
        have hδ : 0 < δ := lt_min (by linarith [hr.1]) (by linarith [hr.2])
        have hsub : Set.Icc a b ∩ Set.Ioo (x - δ) (x + δ) ⊆ Set.Icc (P.leftPt r) (P.rightPt r) := by
          intro y hy
          exact ⟨by linarith [min_le_left (x - P.leftPt r) (P.rightPt r - x), hy.2.1],
                 by linarith [min_le_right (x - P.leftPt r) (P.rightPt r - x), hy.2.2]⟩
        have hne' : (Set.Icc a b ∩ Set.Ioo (x - δ) (x + δ)).Nonempty :=
          ⟨x, hx.1, by linarith, by linarith⟩
        have hmono := TINT_PRO_00013_setOsc_mono hM hne' hsub (P.subinterval_subset_Icc r)
        have hle := pointOsc_le_setOsc hM hx.1 hδ
        have hosc_eq : TINT_DEF_00006_setOsc f (Set.Icc (P.leftPt r) (P.rightPt r)) =
            TINT_DEF_00004_subSup f P r - TINT_DEF_00004_subInf f P r := rfl
        linarith [hx.2, hle, hmono, hosc_eq]
    -- Cubrimos `P.nodes` con longitud `< ε / 2` y unimos los intervalos abiertos de `Bad`
    obtain ⟨m₁, a₁, b₁, hm₁, hab₁, hcov₁, hsum₁⟩ :=
      TINT_PRO_00014_finite_contentZero (Finset.finite_toSet P.nodes) (ε / 2) (by linarith)
    let eBad := Bad.equivFin.symm
    let a₂ : Fin Bad.card → ℝ := fun j => P.leftPt (eBad j).1
    let b₂ : Fin Bad.card → ℝ := fun j => P.rightPt (eBad j).1
    refine ⟨m₁ + Bad.card, Fin.append a₁ a₂, Fin.append b₁ b₂, by omega, ?_, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using hab₁ i
      · simpa [a₂, b₂] using P.leftPt_lt_rightPt (eBad i).1
    · intro x hx
      rcases hcov_split hx with hx1 | hx2
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov₁ hx1)
        exact Set.mem_iUnion.mpr ⟨Fin.castAdd Bad.card i, by simpa using hi⟩
      · obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hx2
        refine Set.mem_iUnion.mpr ⟨Fin.natAdd m₁ (Bad.equivFin ⟨r, hr⟩), ?_⟩
        simpa [a₂, b₂, eBad] using hxr
    · rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin m₁, (Fin.append b₁ b₂ (Fin.castAdd Bad.card i) -
          Fin.append a₁ a₂ (Fin.castAdd Bad.card i)) = ∑ i, (b₁ i - a₁ i) :=
        Finset.sum_congr rfl fun i _ => by simp
      have h2 : ∑ i : Fin Bad.card, (Fin.append b₁ b₂ (Fin.natAdd m₁ i) -
          Fin.append a₁ a₂ (Fin.natAdd m₁ i)) = ∑ r ∈ Bad, P.width r := by
        have h2a : ∑ i : Fin Bad.card, (Fin.append b₁ b₂ (Fin.natAdd m₁ i) -
            Fin.append a₁ a₂ (Fin.natAdd m₁ i)) = ∑ i : Fin Bad.card, P.width (eBad i).1 :=
          Finset.sum_congr rfl fun i _ => by simp [a₂, b₂, TINT_DEF_00003_Partition.width]
        rw [h2a, ← Finset.sum_attach (s := Bad)]
        exact Fintype.sum_equiv eBad (fun i => P.width (eBad i).1) (fun r => P.width r.1) (fun _ => rfl)
      rw [h1, h2]
      linarith
  · -- Dirección `(←)`: `D_f` tiene medida nula elemental `→ f ∈ ℛ([a, b])` (sin elección).
    intro hDf
    rw [TINT_THM_00006_darboux_criterion hab hbd]
    intro ε hε
    let K : ℝ := max M 0
    have hK_nonneg : 0 ≤ K := le_max_right M 0
    have hK_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ K :=
      fun x hx => le_trans (hM x hx) (le_max_left M 0)
    let η : ℝ := ε / (2 * (b - a))
    have hη : 0 < η := by
      have : 0 < b - a := sub_pos.mpr hab
      dsimp only [η]; positivity
    -- `D_η ⊆ D_f`, compacto, luego tiene contenido nulo
    have hDη_sub : TINT_DEF_00006_oscGeSet a b f η ⊆ TINT_DEF_00006_discontSet a b f := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      intro hcont
      have h0 := (TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero hM hx.1).mp hcont
      linarith [hx.2]
    have hDη_c0 : TINT_DEF_00007_HasContentZero (TINT_DEF_00006_oscGeSet a b f η) :=
      (TINT_PRO_00014_compact_measureZero_iff_contentZero
        (TINT_PRO_00013_oscGeSet_isClosed_isCompact hM hη).2).mp
        ((TINT_PRO_00014_subset_mono hDη_sub).2 hDf)
    obtain ⟨m, u, v, _hm, huv, hcov_Dη, hsum_uv⟩ :=
      hDη_c0 (ε / (4 * (K + 1))) (by positivity)
    let U : Set ℝ := ⋃ j : Fin m, Set.Ioo (u j) (v j)
    have hU_open : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
    let F : Set ℝ := Set.Icc a b \ U
    have hF_compact : IsCompact F :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.sdiff hU_open) Set.sdiff_subset
    -- Sobre `F`, todo punto `x` tiene `ω(f; x) < η`, luego existe `(c_x, d_x)` con oscilación `< η` en `[c_x, d_x]`
    have hF_local : ∀ x ∈ F, ∃ δ > 0,
        TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Icc (x - δ / 2) (x + δ / 2)) < η := by
      intro x hx
      have hlt : TINT_DEF_00006_pointOsc a b f x < η := by
        by_contra hge
        push Not at hge
        exact hx.2 (hcov_Dη ⟨hx.1, hge⟩)
      have hneS : { r : ℝ | ∃ δ > 0, r = TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x - δ) (x + δ)) }.Nonempty :=
        ⟨TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Ioo (x - 1) (x + 1)), 1, zero_lt_one, rfl⟩
      obtain ⟨_, ⟨δ, hδ, rfl⟩, hosc⟩ := exists_lt_of_csInf_lt hneS hlt
      refine ⟨δ, hδ, ?_⟩
      have hne' : (Set.Icc a b ∩ Set.Icc (x - δ / 2) (x + δ / 2)).Nonempty :=
        ⟨x, hx.1, by linarith, by linarith⟩
      have hsub : Set.Icc a b ∩ Set.Icc (x - δ / 2) (x + δ / 2) ⊆
          Set.Icc a b ∩ Set.Ioo (x - δ) (x + δ) :=
        fun y hy => ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
      exact lt_of_le_of_lt (TINT_PRO_00013_setOsc_mono hM hne' hsub Set.inter_subset_left) hosc
    -- Cubrimiento abierto de `F` y extracción finita por compacidad
    classical
    let rad : ℝ → ℝ := fun x => if h : x ∈ F then (hF_local x h).choose / 2 else 1
    have hrad_pos : ∀ x ∈ F, 0 < rad x := fun x hx => by
      simp only [rad, dif_pos hx]
      exact half_pos (hF_local x hx).choose_spec.1
    have hrad_osc : ∀ x ∈ F,
        TINT_DEF_00006_setOsc f (Set.Icc a b ∩ Set.Icc (x - rad x) (x + rad x)) < η := fun x hx => by
      simpa only [rad, dif_pos hx] using (hF_local x hx).choose_spec.2
    have hF_cov : F ⊆ ⋃ x ∈ F, Set.Ioo (x - rad x) (x + rad x) := by
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_, ?_⟩ <;> linarith [hrad_pos x hx]
    obtain ⟨tF_set, htF_sub, htF_fin, htF_cov⟩ :=
      hF_compact.elim_finite_subcover_image (fun x _ => isOpen_Ioo) hF_cov
    let tF : Finset ℝ := htF_fin.toFinset
    -- Construimos la partición `P` reuniendo `{a, b}` y todos los extremos en `[a, b]`
    let allEnds : Finset ℝ :=
      Finset.univ.image u ∪ Finset.univ.image v ∪
      tF.image (fun x => x - rad x) ∪ tF.image (fun x => x + rad x)
    let Pnodes : Finset ℝ := {a, b} ∪ allEnds.filter (fun z => a ≤ z ∧ z ≤ b)
    let P : TINT_DEF_00003_Partition a b hab :=
      { nodes := Pnodes
        left_mem := Finset.mem_union_left _ (by simp)
        right_mem := Finset.mem_union_left _ (by simp)
        subset_Icc := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact ⟨le_rfl, le_of_lt hab⟩
            · exact ⟨le_of_lt hab, le_rfl⟩
          · exact (Finset.mem_filter.mp hz2).2 }
    have hmem_of_end : ∀ z ∈ allEnds, z ∈ Set.Icc a b → z ∈ P.nodes := by
      intro z hz hzab
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzab.1, hzab.2⟩)
    -- Clasificamos los subintervalos de `P` según su punto medio caiga en `U` o en `F`
    let Bad : Finset (Fin P.n) :=
      Finset.univ.filter (fun k : Fin P.n => (P.leftPt k + P.rightPt k) / 2 ∈ U)
    have hBad_width : ∑ k ∈ Bad, P.width k ≤ ∑ j : Fin m, (v j - u j) := by
      have hassign : ∀ k ∈ Bad, ∃ j : Fin m, u j ≤ P.leftPt k ∧ P.rightPt k ≤ v j := by
        intro k hk
        have hmidU : (P.leftPt k + P.rightPt k) / 2 ∈ U := (Finset.mem_filter.mp hk).2
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmidU
        refine ⟨j, subinterval_subset_of_midpoint_mem P k ?_ ?_ hj⟩
        · exact hmem_of_end (u j) (by simp [allEnds])
        · exact hmem_of_end (v j) (by simp [allEnds])
      by_cases hm0 : m = 0
      · have hBad_empty : Bad = ∅ := by
          ext k
          simp only [Finset.notMem_empty, iff_false]
          intro hk
          obtain ⟨j, _⟩ := Set.mem_iUnion.mp (Finset.mem_filter.mp hk).2
          omega
        rw [hBad_empty, Finset.sum_empty]
        exact Finset.sum_nonneg fun j _ => le_of_lt (sub_pos.mpr (huv j))
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let pick' : Fin P.n → Fin m := fun k =>
          if h : k ∈ Bad then (hassign k h).choose else ⟨0, hm_pos⟩
        have hpart : ∑ k ∈ Bad, P.width k =
            ∑ j : Fin m, ∑ k ∈ Bad.filter (fun k => pick' k = j), P.width k := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := pick') (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
        rw [hpart]
        refine Finset.sum_le_sum fun j _ => ?_
        refine sum_widths_contained_in P (le_of_lt (huv j)) _ ?_
        intro k hk
        have hkB : k ∈ Bad := (Finset.mem_filter.mp hk).1
        have hpk : pick' k = j := (Finset.mem_filter.mp hk).2
        have hspec := (hassign k hkB).choose_spec
        have hEq : (hassign k hkB).choose = j := by
          simpa [pick', dif_pos hkB] using hpk
        rwa [hEq] at hspec
    have hGood_osc : ∀ k ∈ Finset.univ \ Bad,
        TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k ≤ η := by
      intro k hk
      have hnotB : k ∉ Bad := (Finset.mem_sdiff.mp hk).2
      have hLR := P.leftPt_lt_rightPt k
      have hmid_ab : (P.leftPt k + P.rightPt k) / 2 ∈ Set.Icc a b :=
        P.subinterval_subset_Icc k ⟨by linarith, by linarith⟩
      have hmid_notU : (P.leftPt k + P.rightPt k) / 2 ∉ U :=
        fun hU => hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
      have hmid_F : (P.leftPt k + P.rightPt k) / 2 ∈ F := ⟨hmid_ab, hmid_notU⟩
      obtain ⟨x, hxtF_set, hmid_x⟩ := Set.mem_iUnion₂.mp (htF_cov hmid_F)
      have hxtF : x ∈ tF := htF_fin.mem_toFinset.mpr hxtF_set
      have hsub_lr := subinterval_subset_of_midpoint_mem P k
        (hmem_of_end (x - rad x) (by
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image_of_mem _ hxtF))
        (hmem_of_end (x + rad x) (by
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image_of_mem _ hxtF))
        hmid_x
      have hsub : Set.Icc (P.leftPt k) (P.rightPt k) ⊆ Set.Icc a b ∩ Set.Icc (x - rad x) (x + rad x) :=
        fun y hy => ⟨P.subinterval_subset_Icc k hy,
          ⟨le_trans hsub_lr.1 hy.1, le_trans hy.2 hsub_lr.2⟩⟩
      have hne_k : (Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
        ⟨P.leftPt k, le_rfl, le_of_lt hLR⟩
      have hmono := TINT_PRO_00013_setOsc_mono hM hne_k hsub Set.inter_subset_left
      have hlt := hrad_osc x (htF_sub hxtF_set)
      have heq : TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k =
          TINT_DEF_00006_setOsc f (Set.Icc (P.leftPt k) (P.rightPt k)) := rfl
      linarith
    -- Estimamos `S(f, P) - s(f, P)` sumando sobre `Bad` y `univ \ Bad`
    refine ⟨P, ?_⟩
    have hsplit : TINT_DEF_00004_upperSum f P - TINT_DEF_00004_lowerSum f P =
        (∑ k ∈ Bad, (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k) +
        (∑ k ∈ Finset.univ \ Bad, (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k) := by
      unfold TINT_DEF_00004_upperSum TINT_DEF_00004_lowerSum
      rw [← Finset.sum_sub_distrib]
      have hrew : ∀ k : Fin P.n,
          TINT_DEF_00004_subSup f P k * P.width k - TINT_DEF_00004_subInf f P k * P.width k =
          (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k := fun _ => by ring
      simp_rw [hrew]
      rw [← Finset.sum_sdiff (Finset.subset_univ Bad), add_comm]
    have hBad_est : ∑ k ∈ Bad, (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k ≤
        (2 * K) * ∑ k ∈ Bad, P.width k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hne_k : (Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
        ⟨P.leftPt k, le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩
      have hosc2K : TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k ≤ 2 * K :=
        (TINT_PRO_00013_setOsc_eq_sSup_abs_diff hK_bound hne_k (P.subinterval_subset_Icc k)).2.2
      exact mul_le_mul_of_nonneg_right hosc2K (le_of_lt (P.width_pos k))
    have hGood_est : ∑ k ∈ Finset.univ \ Bad,
        (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k ≤
        η * (b - a) := by
      have h1 : ∑ k ∈ Finset.univ \ Bad,
          (TINT_DEF_00004_subSup f P k - TINT_DEF_00004_subInf f P k) * P.width k ≤
          η * ∑ k ∈ Finset.univ \ Bad, P.width k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hGood_osc k hk) (le_of_lt (P.width_pos k))
      have h2 : ∑ k ∈ Finset.univ \ Bad, P.width k ≤ b - a := by
        rw [← TINT_LEM_00003_sum_widths P]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun k _ _ => le_of_lt (P.width_pos k))
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hη))
    have hηba : η * (b - a) = ε / 2 := by
      have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      dsimp only [η]; field_simp
    have hBad_lt : (2 * K) * ∑ k ∈ Bad, P.width k < ε / 2 := by
      have hK1 : 0 < K + 1 := by linarith
      have hsum_nonneg : 0 ≤ ∑ j : Fin m, (v j - u j) :=
        Finset.sum_nonneg fun j _ => le_of_lt (sub_pos.mpr (huv j))
      calc (2 * K) * ∑ k ∈ Bad, P.width k
          ≤ (2 * K) * ∑ j : Fin m, (v j - u j) :=
            mul_le_mul_of_nonneg_left hBad_width (by linarith)
        _ ≤ (2 * (K + 1)) * ∑ j : Fin m, (v j - u j) :=
            mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
        _ < (2 * (K + 1)) * (ε / (4 * (K + 1))) :=
            mul_lt_mul_of_pos_left hsum_uv (by linarith)
        _ = ε / 2 := by field_simp; ring
    linarith

/-! ### `TINT-COR-00004` (§3.3.2): Composición exterior continua y cociente en `ℛ([a, b])` -/

/-- `TINT-COR-00004` (Parte 1, `choice-use: AC_omega`): Si `f ∈ ℛ([a, b])`, `f([a, b]) ⊆ [c, d]`
y `Φ` es continua en `[c, d]`, entonces `Φ ∘ f ∈ ℛ([a, b])`. -/
theorem TINT_COR_00004_comp_continuous {a b c d : ℝ} (hab : a < b) (_hcd : c ≤ d)
    {f Φ : ℝ → ℝ} (hf : f ∈ TINT_NOT_00002_RiemannSet hab)
    (hrange : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d)
    (hΦ : ContinuousOn Φ (Set.Icc c d)) :
    (Φ ∘ f) ∈ TINT_NOT_00002_RiemannSet hab := by
  have ⟨⟨m, M, hbd⟩, _⟩ := hf
  let K : ℝ := max |m| |M|
  have hfM : ∀ x ∈ Set.Icc a b, |f x| ≤ K := fun x hx => by
    have h1 := hbd x hx
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
           by linarith [le_abs_self M, le_max_right |m| |M|]⟩
  have hcomp_img : IsCompact (Φ '' Set.Icc c d) := isCompact_Icc.image_of_continuousOn hΦ
  obtain ⟨R, hR⟩ := hcomp_img.isBounded.subset_closedBall (0 : ℝ)
  have hΦf_bd : ∀ x ∈ Set.Icc a b, |(Φ ∘ f) x| ≤ R := by
    intro x hx
    have hmem : Φ (f x) ∈ Metric.closedBall (0 : ℝ) R := hR ⟨f x, hrange x hx, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using hmem
  have hsub : TINT_DEF_00006_discontSet a b (Φ ∘ f) ⊆ TINT_DEF_00006_discontSet a b f := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hcont_f
    exact hx.2 ((hΦ (f x) (hrange x hx.1)).comp hcont_f (fun y hy => hrange y hy))
  have hDf : TINT_DEF_00007_HasElementalMeasureZero (TINT_DEF_00006_discontSet a b f) :=
    (TINT_THM_00013_lebesgue_vitali hab hfM).mp hf
  exact (TINT_THM_00013_lebesgue_vitali hab hΦf_bd).mpr
    ((TINT_PRO_00014_subset_mono hsub).2 hDf)

/-- `TINT-COR-00004` (Parte 2, `choice-use: AC_omega`): Si `f, g ∈ ℛ([a, b])` y `|g(x)| ≥ c > 0`
en `[a, b]`, entonces `f / g ∈ ℛ([a, b])`. -/
theorem TINT_COR_00004_div {a b c : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : f ∈ TINT_NOT_00002_RiemannSet hab) (hg : g ∈ TINT_NOT_00002_RiemannSet hab)
    (hc : 0 < c) (hgc : ∀ x ∈ Set.Icc a b, c ≤ |g x|) :
    (fun x => f x / g x) ∈ TINT_NOT_00002_RiemannSet hab := by
  have ⟨⟨mg, Mg, hbdg⟩, _⟩ := hg
  let Kg : ℝ := max |mg| |Mg|
  have hgM : ∀ x ∈ Set.Icc a b, |g x| ≤ Kg := fun x hx => by
    have h1 := hbdg x hx
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le mg, le_max_left |mg| |Mg|],
           by linarith [le_abs_self Mg, le_max_right |mg| |Mg|]⟩
  have hinv_bd : ∀ x ∈ Set.Icc a b, |(g x)⁻¹| ≤ c⁻¹ := by
    intro x hx
    rw [abs_inv]
    exact inv_anti₀ hc (hgc x hx)
  have hsub : TINT_DEF_00006_discontSet a b (fun x => (g x)⁻¹) ⊆ TINT_DEF_00006_discontSet a b g := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hcont_g
    have hne : g x ≠ 0 := by
      intro h0
      have := hgc x hx.1
      rw [h0, abs_zero] at this
      linarith
    exact hx.2 (hcont_g.inv₀ hne)
  have hDg := (TINT_THM_00013_lebesgue_vitali hab hgM).mp hg
  have hinv_int : (fun x => (g x)⁻¹) ∈ TINT_NOT_00002_RiemannSet hab :=
    (TINT_THM_00013_lebesgue_vitali hab hinv_bd).mpr ((TINT_PRO_00014_subset_mono hsub).2 hDg)
  have hmul := TINT_PRO_00010_mul hf hinv_int
  simpa only [div_eq_mul_inv] using hmul

/-! ### `TINT-EXA-00003` (§3.3.3): El conjunto ternario de Cantor (`choice-use: none`) -/

/-- Etapas recursivas `C_n` del conjunto ternario de Cantor. -/
def TINT_EXA_00003_cantorStage : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 =>
      ((fun x => x / 3) '' TINT_EXA_00003_cantorStage n) ∪
      ((fun x => (2 + x) / 3) '' TINT_EXA_00003_cantorStage n)

/-- El conjunto ternario de Cantor `C := ⋂_{n=0}^∞ C_n`. -/
def TINT_EXA_00003_cantorSet : Set ℝ :=
  ⋂ n : ℕ, TINT_EXA_00003_cantorStage n

/-! ### `TINT-PRO-00015` (§3.3.4): Compacidad, contenido nulo, no numerabilidad e integrabilidad de `1_C` -/

/-- Extremo izquierdo `u_{n, j}` del `j`-ésimo intervalo cerrado de la etapa `C_n` (`0 ≤ j < 2^n`). -/
noncomputable def TINT_PRO_00015_cantorLeft : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, j =>
      if j < 2 ^ n then TINT_PRO_00015_cantorLeft n j / 3
      else (2 + TINT_PRO_00015_cantorLeft n (j - 2 ^ n)) / 3

private lemma cantorLeft_zero : ∀ n : ℕ, TINT_PRO_00015_cantorLeft n 0 = 0
  | 0 => rfl
  | n + 1 => by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    simp [TINT_PRO_00015_cantorLeft, hpos, cantorLeft_zero n]

private lemma cantorLeft_bounds :
    ∀ n j : ℕ, j < 2 ^ n →
      0 ≤ TINT_PRO_00015_cantorLeft n j ∧
      TINT_PRO_00015_cantorLeft n j + (1 / 3 : ℝ) ^ n ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro j _
    simp [TINT_PRO_00015_cantorLeft]
  | succ n ih =>
    intro j hj
    have hpow : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by
      rw [pow_succ]; ring
    by_cases hlt : j < 2 ^ n
    · obtain ⟨h1, h2⟩ := ih j hlt
      simp only [TINT_PRO_00015_cantorLeft, if_pos hlt]
      rw [hpow]
      constructor <;> linarith
    · have hj' : j - 2 ^ n < 2 ^ n := by
        rw [pow_succ] at hj; omega
      obtain ⟨h1, h2⟩ := ih (j - 2 ^ n) hj'
      simp only [TINT_PRO_00015_cantorLeft, if_neg hlt]
      rw [hpow]
      constructor <;> linarith

private lemma cantorLeft_gap :
    ∀ n j : ℕ, j + 1 < 2 ^ n →
      TINT_PRO_00015_cantorLeft n j + (1 / 3 : ℝ) ^ n + (1 / 3 : ℝ) ^ n ≤
        TINT_PRO_00015_cantorLeft n (j + 1) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    simp at hj
  | succ n ih =>
    intro j hj
    have hpow : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by
      rw [pow_succ]; ring
    by_cases h1 : j + 1 < 2 ^ n
    · have hjlt : j < 2 ^ n := by omega
      simp only [TINT_PRO_00015_cantorLeft, if_pos hjlt, if_pos h1]
      have hih := ih j h1
      rw [hpow]; linarith
    · by_cases h2 : j < 2 ^ n
      · have heq : j + 1 = 2 ^ n := by omega
        have hnot : ¬ (j + 1 < 2 ^ n) := by omega
        rw [TINT_PRO_00015_cantorLeft, if_pos h2]
        rw [TINT_PRO_00015_cantorLeft, if_neg hnot, heq, Nat.sub_self, cantorLeft_zero]
        have hb := (cantorLeft_bounds n j h2).2
        have hpow_le : (1 / 3 : ℝ) ^ n ≤ 1 := by
          exact pow_le_one₀ (by norm_num) (by norm_num)
        rw [hpow]
        linarith
      · have hnot1 : ¬ (j + 1 < 2 ^ n) := by omega
        have hsub : j + 1 - 2 ^ n = (j - 2 ^ n) + 1 := by omega
        have hlt' : (j - 2 ^ n) + 1 < 2 ^ n := by
          rw [pow_succ] at hj; omega
        simp only [TINT_PRO_00015_cantorLeft, if_neg h2, if_neg hnot1, hsub]
        have hih := ih (j - 2 ^ n) hlt'
        rw [hpow]; linarith

private lemma cantorLeft_disjoint {n : ℕ} {i j : ℕ} (_hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : i < j) :
    TINT_PRO_00015_cantorLeft n i + (1 / 3 : ℝ) ^ n < TINT_PRO_00015_cantorLeft n j := by
  have haux : ∀ d : ℕ, i + d + 1 < 2 ^ n →
      TINT_PRO_00015_cantorLeft n i + (1 / 3 : ℝ) ^ n < TINT_PRO_00015_cantorLeft n (i + d + 1) := by
    intro d
    induction d with
    | zero =>
      intro hlt
      have hgap := cantorLeft_gap n i hlt
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
      linarith
    | succ d ih =>
      intro hlt
      have h1 := ih (by omega)
      have hgap := cantorLeft_gap n (i + d + 1) hlt
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
      have hEqIdx : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
      rw [hEqIdx]
      linarith
  have hd : j = i + (j - i - 1) + 1 := by omega
  rw [hd]
  exact haux (j - i - 1) (by omega)

private lemma cantorStage_eq_iUnion :
    ∀ n : ℕ, TINT_EXA_00003_cantorStage n =
      ⋃ j : Fin (2 ^ n), Set.Icc (TINT_PRO_00015_cantorLeft n j.val)
        (TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n) := by
  intro n
  induction n with
  | zero =>
    ext x
    simp [TINT_EXA_00003_cantorStage, TINT_PRO_00015_cantorLeft]
  | succ n ih =>
    ext x
    simp only [TINT_EXA_00003_cantorStage, ih, Set.mem_union, Set.mem_image, Set.mem_iUnion]
    have hpow : (1 / 3 : ℝ) ^ (n + 1) = (1 / 3 : ℝ) ^ n / 3 := by rw [pow_succ]; ring
    constructor
    · rintro (⟨y, ⟨j, hy1, hy2⟩, rfl⟩ | ⟨y, ⟨j, hy1, hy2⟩, rfl⟩)
      · refine ⟨⟨j.val, by rw [pow_succ]; omega⟩, ?_⟩
        simp only [TINT_PRO_00015_cantorLeft, if_pos j.isLt, Set.mem_Icc]
        rw [hpow]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨j.val + 2 ^ n, by rw [pow_succ]; omega⟩, ?_⟩
        have hnot : ¬ (j.val + 2 ^ n < 2 ^ n) := by omega
        simp only [TINT_PRO_00015_cantorLeft, if_neg hnot, Nat.add_sub_cancel, Set.mem_Icc]
        rw [hpow]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, hx1, hx2⟩
      by_cases hlt : j.val < 2 ^ n
      · left
        simp only [TINT_PRO_00015_cantorLeft, if_pos hlt] at hx1 hx2
        refine ⟨3 * x, ⟨⟨j.val, hlt⟩, ?_, ?_⟩, by ring⟩
        · linarith
        · rw [hpow] at hx2; linarith
      · right
        simp only [TINT_PRO_00015_cantorLeft, if_neg hlt] at hx1 hx2
        have hj' : j.val - 2 ^ n < 2 ^ n := by
          have hval : j.val < 2 ^ n * 2 := by simpa [pow_succ] using j.isLt
          omega
        refine ⟨3 * x - 2, ⟨⟨j.val - 2 ^ n, hj'⟩, ?_, ?_⟩, by ring⟩
        · linarith
        · rw [hpow] at hx2; linarith

private lemma cantorStage_antitone :
    ∀ n : ℕ, TINT_EXA_00003_cantorStage (n + 1) ⊆ TINT_EXA_00003_cantorStage n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  | succ n ih =>
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨y, ih hy, rfl⟩
    · exact Or.inr ⟨y, ih hy, rfl⟩

private lemma cantorLeft_split :
    ∀ n j : ℕ, j < 2 ^ n →
      (∃ jL < 2 ^ (n + 1), TINT_PRO_00015_cantorLeft (n + 1) jL = TINT_PRO_00015_cantorLeft n j) ∧
      (∃ jR < 2 ^ (n + 1), TINT_PRO_00015_cantorLeft (n + 1) jR =
        TINT_PRO_00015_cantorLeft n j + 2 * (1 / 3 : ℝ) ^ (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro j _
    constructor
    · refine ⟨0, by norm_num, ?_⟩
      simp [TINT_PRO_00015_cantorLeft]
    · refine ⟨1, by norm_num, ?_⟩
      simp [TINT_PRO_00015_cantorLeft]; ring
  | succ n ih =>
    intro j hj
    have hpow : (1 / 3 : ℝ) ^ (n + 2) = (1 / 3 : ℝ) ^ (n + 1) / 3 := by rw [pow_succ]; ring
    by_cases hlt : j < 2 ^ n
    · obtain ⟨⟨jL, hjL, hEqL⟩, ⟨jR, hjR, hEqR⟩⟩ := ih j hlt
      constructor
      · refine ⟨jL, by rw [pow_succ]; omega, ?_⟩
        rw [TINT_PRO_00015_cantorLeft, if_pos hjL, hEqL]
        rw [TINT_PRO_00015_cantorLeft, if_pos hlt]
      · refine ⟨jR, by rw [pow_succ]; omega, ?_⟩
        rw [TINT_PRO_00015_cantorLeft, if_pos hjR, hEqR]
        rw [TINT_PRO_00015_cantorLeft, if_pos hlt, hpow]
        ring
    · have hj' : j - 2 ^ n < 2 ^ n := by rw [pow_succ] at hj; omega
      obtain ⟨⟨jL, hjL, hEqL⟩, ⟨jR, hjR, hEqR⟩⟩ := ih (j - 2 ^ n) hj'
      constructor
      · refine ⟨jL + 2 ^ (n + 1), by rw [pow_succ]; omega, ?_⟩
        have hnot : ¬ (jL + 2 ^ (n + 1) < 2 ^ (n + 1)) := by omega
        rw [TINT_PRO_00015_cantorLeft, if_neg hnot, Nat.add_sub_cancel, hEqL]
        rw [TINT_PRO_00015_cantorLeft, if_neg hlt]
      · refine ⟨jR + 2 ^ (n + 1), by rw [pow_succ]; omega, ?_⟩
        have hnot : ¬ (jR + 2 ^ (n + 1) < 2 ^ (n + 1)) := by omega
        rw [TINT_PRO_00015_cantorLeft, if_neg hnot, Nat.add_sub_cancel, hEqR]
        rw [TINT_PRO_00015_cantorLeft, if_neg hlt, hpow]
        ring

/-- `TINT-PRO-00015` (Parte 1): Descomposición de `C_n` en `2^n` intervalos cerrados disjuntos de
longitud `3^{-n}`, monotonía `C_{n+1} ⊆ C_n`, no vacuidad (`0 ∈ C`), cerradura, compacidad e
inexistencia de intervalos no degenerados contenidos en `C`. -/
theorem TINT_PRO_00015_cantor_structure :
    (∀ n : ℕ, TINT_EXA_00003_cantorStage n =
      ⋃ j : Fin (2 ^ n), Set.Icc (TINT_PRO_00015_cantorLeft n j.val)
        (TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n)) ∧
    (∀ n : ℕ, ∀ i j : Fin (2 ^ n), i ≠ j →
      Disjoint
        (Set.Icc (TINT_PRO_00015_cantorLeft n i.val) (TINT_PRO_00015_cantorLeft n i.val + (1 / 3 : ℝ) ^ n))
        (Set.Icc (TINT_PRO_00015_cantorLeft n j.val) (TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n))) ∧
    (∀ n : ℕ, TINT_EXA_00003_cantorStage (n + 1) ⊆ TINT_EXA_00003_cantorStage n) ∧
    ((0 : ℝ) ∈ TINT_EXA_00003_cantorSet) ∧
    (TINT_EXA_00003_cantorSet ⊆ Set.Icc 0 1) ∧
    IsClosed TINT_EXA_00003_cantorSet ∧
    IsCompact TINT_EXA_00003_cantorSet := by
  have hdisj : ∀ n : ℕ, ∀ i j : Fin (2 ^ n), i ≠ j →
      Disjoint
        (Set.Icc (TINT_PRO_00015_cantorLeft n i.val) (TINT_PRO_00015_cantorLeft n i.val + (1 / 3 : ℝ) ^ n))
        (Set.Icc (TINT_PRO_00015_cantorLeft n j.val) (TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n)) := by
    intro n i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have := cantorLeft_disjoint i.isLt j.isLt hlt
      linarith [hxi.2, hxj.1]
    · have := cantorLeft_disjoint j.isLt i.isLt hgt
      linarith [hxj.2, hxi.1]
  have h0_mem : (0 : ℝ) ∈ TINT_EXA_00003_cantorSet := by
    refine Set.mem_iInter.mpr fun n => ?_
    rw [cantorStage_eq_iUnion n]
    refine Set.mem_iUnion.mpr ⟨⟨0, Nat.two_pow_pos n⟩, ?_⟩
    rw [cantorLeft_zero n]
    exact ⟨le_rfl, by positivity⟩
  have hsub01 : TINT_EXA_00003_cantorSet ⊆ Set.Icc 0 1 :=
    Set.iInter_subset TINT_EXA_00003_cantorStage 0
  have hclosed : IsClosed TINT_EXA_00003_cantorSet := by
    refine isClosed_iInter fun n => ?_
    rw [cantorStage_eq_iUnion n]
    exact isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have hcompact : IsCompact TINT_EXA_00003_cantorSet :=
    isCompact_Icc.of_isClosed_subset hclosed hsub01
  exact ⟨cantorStage_eq_iUnion, hdisj, cantorStage_antitone, h0_mem, hsub01, hclosed, hcompact⟩

/-- `TINT-PRO-00015` (Parte 2): El conjunto ternario de Cantor tiene contenido nulo (y por tanto
medida nula elemental) y no contiene ningún intervalo cerrado no degenerado. -/
theorem TINT_PRO_00015_cantor_contentZero :
    TINT_DEF_00007_HasContentZero TINT_EXA_00003_cantorSet ∧
    TINT_DEF_00007_HasElementalMeasureZero TINT_EXA_00003_cantorSet ∧
    (∀ u v : ℝ, u < v → ¬ Set.Icc u v ⊆ TINT_EXA_00003_cantorSet) := by
  have hc0 : TINT_DEF_00007_HasContentZero TINT_EXA_00003_cantorSet := by
    intro ε hε
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨n, hn⟩ := htend (ε / 2) (by linarith)
    have hpow_lt : ((2 / 3 : ℝ) ^ n) < ε / 2 := by
      have h1 := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    let δ : ℝ := ε / (2 ^ (n + 2) : ℝ)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    refine ⟨2 ^ n,
      fun j => TINT_PRO_00015_cantorLeft n j.val - δ,
      fun j => TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n + δ,
      Nat.one_le_two_pow, ?_, ?_, ?_⟩
    · intro j
      have : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
      linarith
    · intro x hx
      have hxn : x ∈ TINT_EXA_00003_cantorStage n := Set.mem_iInter.mp hx n
      rw [cantorStage_eq_iUnion n] at hxn
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxn
      exact Set.mem_iUnion.mpr ⟨j, by linarith [hj.1], by linarith [hj.2]⟩
    · have hterm : ∀ j : Fin (2 ^ n),
          (TINT_PRO_00015_cantorLeft n j.val + (1 / 3 : ℝ) ^ n + δ) -
          (TINT_PRO_00015_cantorLeft n j.val - δ) = (1 / 3 : ℝ) ^ n + 2 * δ := fun _ => by ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcalc : ((2 ^ n : ℕ) : ℝ) * ((1 / 3 : ℝ) ^ n + 2 * δ) = (2 / 3 : ℝ) ^ n + ε / 2 := by
        dsimp only [δ]
        push_cast
        have h1 : (2 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = (2 / 3 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        have h2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
        have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [mul_add, h1, h2]
        field_simp
        ring
      rw [hcalc]
      linarith
  refine ⟨hc0, TINT_PRO_00014_contentZero_imp_measureZero hc0, ?_⟩
  intro u v huv hsub
  exact (TINT_PRO_00014_interval_not_measureZero huv).1
    ((TINT_PRO_00014_subset_mono hsub).1 hc0)

/-- Recursión determinista de intervalos cerrados encajados para demostrar la no numerabilidad de `C`
sin usar el axioma de elección (`TINT-PRO-00015` Parte 3). -/
private noncomputable def cantorAvoidLeft (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      let a := cantorAvoidLeft e n
      if e n ∈ Set.Icc a (a + (1 / 3 : ℝ) ^ (n + 1))
      then a + 2 * (1 / 3 : ℝ) ^ (n + 1)
      else a

/-- `TINT-PRO-00015` (Parte 3, `choice-use: none`): El conjunto ternario de Cantor es no numerable
(no existe ninguna función sobreyectiva `e : ℕ → C`). -/
theorem TINT_PRO_00015_cantor_uncountable :
    (∀ e : ℕ → ℝ, ∃ x ∈ TINT_EXA_00003_cantorSet, ∀ n : ℕ, x ≠ e n) ∧
    (¬ ∃ e : ℕ → TINT_EXA_00003_cantorSet, Function.Surjective e) := by
  have hmain : ∀ e : ℕ → ℝ, ∃ x ∈ TINT_EXA_00003_cantorSet, ∀ n : ℕ, x ≠ e n := by
    intro e
    let L : ℕ → ℝ := cantorAvoidLeft e
    let R : ℕ → ℝ := fun n => L n + (1 / 3 : ℝ) ^ n
    have hL_is_piece : ∀ n : ℕ, ∃ j < 2 ^ n, L n = TINT_PRO_00015_cantorLeft n j := by
      intro n
      induction n with
      | zero => exact ⟨0, by norm_num, rfl⟩
      | succ n ih =>
        obtain ⟨j, hj, hEq⟩ := ih
        obtain ⟨⟨jL, hjL, hEqL⟩, ⟨jR, hjR, hEqR⟩⟩ := cantorLeft_split n j hj
        dsimp only [L, cantorAvoidLeft]
        by_cases hmem : e n ∈ Set.Icc (cantorAvoidLeft e n) (cantorAvoidLeft e n + (1 / 3 : ℝ) ^ (n + 1))
        · rw [if_pos hmem]
          refine ⟨jR, hjR, ?_⟩
          have hLn : cantorAvoidLeft e n = TINT_PRO_00015_cantorLeft n j := hEq
          linarith
        · rw [if_neg hmem]
          refine ⟨jL, hjL, ?_⟩
          have hLn : cantorAvoidLeft e n = TINT_PRO_00015_cantorLeft n j := hEq
          linarith
    have hL_step : ∀ n : ℕ, L n ≤ L (n + 1) ∧ R (n + 1) ≤ R n := by
      intro n
      have hpow : (1 / 3 : ℝ) ^ n = 3 * (1 / 3 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (n + 1) := by positivity
      dsimp only [R, L, cantorAvoidLeft]
      split_ifs <;> constructor <;> linarith
    have hL_mono : Monotone L := monotone_nat_of_le_succ fun n => (hL_step n).1
    have hR_anti : Antitone R := antitone_nat_of_succ_le fun n => (hL_step n).2
    have hL_le_R : ∀ m n : ℕ, L m ≤ R n := by
      intro m n
      have h1 : L m ≤ L (max m n) := hL_mono (le_max_left m n)
      have h2 : L (max m n) ≤ R (max m n) := by
        dsimp only [R]
        have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ max m n := by positivity
        linarith
      have h3 : R (max m n) ≤ R n := hR_anti (le_max_right m n)
      linarith
    let x : ℝ := sSup (Set.range L)
    have hba : BddAbove (Set.range L) := ⟨R 0, by rintro _ ⟨m, rfl⟩; exact hL_le_R m 0⟩
    have hx_in : ∀ n : ℕ, x ∈ Set.Icc (L n) (R n) := by
      intro n
      refine ⟨le_csSup hba ⟨n, rfl⟩, csSup_le (Set.range_nonempty L) ?_⟩
      rintro _ ⟨m, rfl⟩
      exact hL_le_R m n
    have hx_C : x ∈ TINT_EXA_00003_cantorSet := by
      refine Set.mem_iInter.mpr fun n => ?_
      obtain ⟨j, hj, hEq⟩ := hL_is_piece n
      rw [cantorStage_eq_iUnion n]
      refine Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
      have h1 := hx_in n
      dsimp only [R] at h1
      rwa [hEq] at h1
    have hx_ne : ∀ n : ℕ, x ≠ e n := by
      intro n heq
      have hmem := hx_in (n + 1)
      rw [heq] at hmem
      have hpow : (1 / 3 : ℝ) ^ (n + 1) > 0 := by positivity
      dsimp only [R, L, cantorAvoidLeft] at hmem
      by_cases hcase : e n ∈ Set.Icc (cantorAvoidLeft e n) (cantorAvoidLeft e n + (1 / 3 : ℝ) ^ (n + 1))
      · rw [if_pos hcase] at hmem
        linarith [hcase.2, hmem.1]
      · rw [if_neg hcase] at hmem
        exact hcase hmem
    exact ⟨x, hx_C, hx_ne⟩
  refine ⟨hmain, ?_⟩
  rintro ⟨e, hsurj⟩
  obtain ⟨x, hxC, hxne⟩ := hmain (fun n => (e n).1)
  obtain ⟨n, hn⟩ := hsurj ⟨x, hxC⟩
  exact hxne n (congrArg Subtype.val hn.symm)

open Classical in
/-- Función indicatriz `1_C` del conjunto ternario de Cantor. -/
noncomputable def TINT_PRO_00015_cantorIndicator (x : ℝ) : ℝ :=
  if x ∈ TINT_EXA_00003_cantorSet then 1 else 0

/-- `TINT-PRO-00015` (Parte 4, `choice-use: none`): La indicatriz `1_C` tiene conjunto de
discontinuidades `D_{1_C} = C`, pertenece a `ℛ([0, 1])` (demostrado directamente por Darboux sin
`AC_omega`) y satisface `∫_0^1 1_C = 0`. -/
theorem TINT_PRO_00015_cantorIndicator_properties :
    TINT_DEF_00006_discontSet 0 1 TINT_PRO_00015_cantorIndicator = TINT_EXA_00003_cantorSet ∧
    TINT_PRO_00015_cantorIndicator ∈ TINT_NOT_00002_RiemannSet (by norm_num : (0 : ℝ) < 1) ∧
    TINT_NOT_00002_integral (by norm_num : (0 : ℝ) < 1) TINT_PRO_00015_cantorIndicator = 0 := by
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ TINT_PRO_00015_cantorIndicator x ∧
      TINT_PRO_00015_cantorIndicator x ≤ 1 := by
    intro x _
    dsimp only [TINT_PRO_00015_cantorIndicator]
    split_ifs <;> norm_num
  have hdiscont : TINT_DEF_00006_discontSet 0 1 TINT_PRO_00015_cantorIndicator =
      TINT_EXA_00003_cantorSet := by
    ext x
    constructor
    · rintro ⟨hx01, hnc⟩
      by_contra hnotC
      have hopen : IsOpen TINT_EXA_00003_cantorSetᶜ :=
        TINT_PRO_00015_cantor_structure.2.2.2.2.2.1.isOpen_compl
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hnotC
      refine hnc ?_
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨δ, hδ, fun y _ hdy => ?_⟩
      have hy_notC : y ∉ TINT_EXA_00003_cantorSet := hball hdy
      simp [TINT_PRO_00015_cantorIndicator, hnotC, hy_notC, hε]
    · intro hxC
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := TINT_PRO_00015_cantor_structure.2.2.2.2.1 hxC
      refine ⟨hx01, ?_⟩
      intro hcont
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ, hspec⟩ := hcont (1 / 2) (by norm_num)
      let u := max 0 (x - δ / 2)
      let v := min 1 (x + δ / 2)
      have huv : u < v := by
        dsimp only [u, v]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by norm_num, by linarith [hx01.1]⟩, ⟨by linarith [hx01.2], by linarith⟩⟩
      have hnot_sub := TINT_PRO_00015_cantor_contentZero.2.2 u v huv
      have hy_ex : ∃ y ∈ Set.Icc u v, y ∉ TINT_EXA_00003_cantorSet := by
        by_contra hall
        push Not at hall
        exact hnot_sub hall
      obtain ⟨y, hyuv, hynotC⟩ := hy_ex
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (le_max_left _ _) hyuv.1, le_trans hyuv.2 (min_le_left _ _)⟩
      have hdy : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (x - δ / 2), hyuv.1],
               by linarith [min_le_right (1 : ℝ) (x + δ / 2), hyuv.2]⟩
      have hdist := hspec hy01 hdy
      simp only [TINT_PRO_00015_cantorIndicator, if_neg hynotC, if_pos hxC,
        Real.dist_eq, zero_sub, abs_neg, abs_one] at hdist
      linarith
  -- Para toda partición `P` de `[0, 1]`, `s(1_C, P) = 0`
  have hlower_zero : ∀ P : TINT_DEF_00003_Partition 0 1 h01,
      TINT_DEF_00004_lowerSum TINT_PRO_00015_cantorIndicator P = 0 := by
    intro P
    unfold TINT_DEF_00004_lowerSum
    refine Finset.sum_eq_zero fun k _ => ?_
    have hinf0 : TINT_DEF_00004_subInf TINT_PRO_00015_cantorIndicator P k = 0 := by
      apply le_antisymm
      · have hnot_sub := TINT_PRO_00015_cantor_contentZero.2.2
          (P.leftPt k) (P.rightPt k) (P.leftPt_lt_rightPt k)
        have hy_ex : ∃ y ∈ Set.Icc (P.leftPt k) (P.rightPt k), y ∉ TINT_EXA_00003_cantorSet := by
          by_contra hall
          push Not at hall
          exact hnot_sub hall
        obtain ⟨y, hy, hynotC⟩ := hy_ex
        have hbb : BddBelow (TINT_PRO_00015_cantorIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
          ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).1⟩
        have hle := csInf_le hbb ⟨y, hy, rfl⟩
        simpa [TINT_DEF_00004_subInf, TINT_PRO_00015_cantorIndicator, hynotC] using hle
      · have hne : (TINT_PRO_00015_cantorIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
          ⟨TINT_PRO_00015_cantorIndicator (P.leftPt k), P.leftPt k,
            ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
        refine le_csInf hne ?_
        rintro _ ⟨t, ht, rfl⟩
        exact (hbd t (P.subinterval_subset_Icc k ht)).1
    rw [hinf0, zero_mul]
  -- Integrabilidad directa por Darboux (sin `AC_omega`) usando el cubrimiento finito de `C_n`
  have hint : TINT_PRO_00015_cantorIndicator ∈ TINT_NOT_00002_RiemannSet h01 := by
    rw [TINT_THM_00006_darboux_criterion h01 hbd]
    intro ε hε
    obtain ⟨m, u, v, _hm, huv, hcov_C, hsum_uv⟩ := TINT_PRO_00015_cantor_contentZero.1 ε hε
    classical
    let ends : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
    let P : TINT_DEF_00003_Partition 0 1 h01 :=
      { nodes := {0, 1} ∪ ends.filter (fun z => 0 ≤ z ∧ z ≤ 1)
        left_mem := Finset.mem_union_left _ (by simp)
        right_mem := Finset.mem_union_left _ (by simp)
        subset_Icc := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl <;> norm_num
          · exact (Finset.mem_filter.mp hz2).2 }
    have hmem_end : ∀ z ∈ ends, z ∈ Set.Icc (0 : ℝ) 1 → z ∈ P.nodes :=
      fun z hz hzab => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzab.1, hzab.2⟩)
    -- Si `[P.leftPt k, P.rightPt k]` corta a `C`, entonces existe `j` con `u j ≤ P.leftPt k` y `P.rightPt k ≤ v j`
    let Hit : Finset (Fin P.n) :=
      Finset.univ.filter (fun k : Fin P.n => ∃ x ∈ Set.Icc (P.leftPt k) (P.rightPt k), x ∈ TINT_EXA_00003_cantorSet)
    have hHit_contained : ∀ k ∈ Hit, ∃ j : Fin m, u j ≤ P.leftPt k ∧ P.rightPt k ≤ v j := by
      intro k hk
      obtain ⟨x, hx_sub, hxC⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov_C hxC)
      refine ⟨j, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hLR := P.leftPt_lt_rightPt k
        have hu01 : u j ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt hLR))).1 (le_of_lt hlt),
           le_trans (le_of_lt (lt_of_lt_of_le hj.1 hx_sub.2))
             (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt hLR))).2⟩
        have hu_lt_R : u j < P.rightPt k := lt_of_lt_of_le hj.1 hx_sub.2
        exact P.no_node_strictly_between k (hmem_end (u j) (by simp [ends]) hu01) ⟨hlt, hu_lt_R⟩
      · by_contra hlt
        push Not at hlt
        have hLR := P.leftPt_lt_rightPt k
        have hv01 : v j ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (P.subinterval_subset_Icc k (Set.left_mem_Icc.mpr (le_of_lt hLR))).1
             (le_of_lt (lt_of_le_of_lt hx_sub.1 hj.2)),
           le_trans (le_of_lt hlt)
             (P.subinterval_subset_Icc k (Set.right_mem_Icc.mpr (le_of_lt hLR))).2⟩
        have hL_lt_v : P.leftPt k < v j := lt_of_le_of_lt hx_sub.1 hj.2
        exact P.no_node_strictly_between k (hmem_end (v j) (by simp [ends]) hv01) ⟨hL_lt_v, hlt⟩
    have hHit_width : ∑ k ∈ Hit, P.width k ≤ ∑ j : Fin m, (v j - u j) := by
      have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one _hm
      let pick : Fin P.n → Fin m := fun k =>
        if h : k ∈ Hit then (hHit_contained k h).choose else ⟨0, hm_pos⟩
      have hpart : ∑ k ∈ Hit, P.width k =
          ∑ j : Fin m, ∑ k ∈ Hit.filter (fun k => pick k = j), P.width k := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart]
      refine Finset.sum_le_sum fun j _ => ?_
      refine sum_widths_contained_in P (le_of_lt (huv j)) _ ?_
      intro k hk
      have hkH : k ∈ Hit := (Finset.mem_filter.mp hk).1
      have hpk : pick k = j := (Finset.mem_filter.mp hk).2
      have hspec := (hHit_contained k hkH).choose_spec
      have hEq : (hHit_contained k hkH).choose = j := by
        simpa [pick, dif_pos hkH] using hpk
      rwa [hEq] at hspec
    refine ⟨P, ?_⟩
    rw [hlower_zero P, sub_zero]
    unfold TINT_DEF_00004_upperSum
    have hupper_le : ∑ k : Fin P.n, TINT_DEF_00004_subSup TINT_PRO_00015_cantorIndicator P k * P.width k ≤
        ∑ k ∈ Hit, P.width k := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Hit)]
      have hrest0 : ∑ k ∈ Finset.univ \ Hit,
          TINT_DEF_00004_subSup TINT_PRO_00015_cantorIndicator P k * P.width k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnotH : k ∉ Hit := (Finset.mem_sdiff.mp hk).2
        have hsup0 : TINT_DEF_00004_subSup TINT_PRO_00015_cantorIndicator P k = 0 := by
          have hne : (TINT_PRO_00015_cantorIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
            ⟨TINT_PRO_00015_cantorIndicator (P.leftPt k), P.leftPt k,
              ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
          apply le_antisymm
          · refine csSup_le hne ?_
            rintro _ ⟨y, hy, rfl⟩
            have hynotC : y ∉ TINT_EXA_00003_cantorSet := fun hyC =>
              hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hyC⟩)
            simp [TINT_PRO_00015_cantorIndicator, hynotC]
          · have hba : BddAbove (TINT_PRO_00015_cantorIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)) :=
              ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).2⟩
            have hge := le_csSup hba ⟨P.leftPt k, ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
            have h0 := (hbd (P.leftPt k) (P.subinterval_subset_Icc k ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩)).1
            unfold TINT_DEF_00004_subSup
            linarith
        rw [hsup0, zero_mul]
      rw [hrest0, zero_add]
      refine Finset.sum_le_sum fun k _ => ?_
      have hne : (TINT_PRO_00015_cantorIndicator '' Set.Icc (P.leftPt k) (P.rightPt k)).Nonempty :=
        ⟨TINT_PRO_00015_cantorIndicator (P.leftPt k), P.leftPt k,
          ⟨le_rfl, le_of_lt (P.leftPt_lt_rightPt k)⟩, rfl⟩
      have hsup1 : TINT_DEF_00004_subSup TINT_PRO_00015_cantorIndicator P k ≤ 1 :=
        csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (hbd t (P.subinterval_subset_Icc k ht)).2)
      have hw := le_of_lt (P.width_pos k)
      nlinarith
    linarith
  have hint_val : TINT_NOT_00002_integral h01 TINT_PRO_00015_cantorIndicator = 0 := by
    unfold TINT_NOT_00002_integral TINT_DEF_00005_lowerIntegral
    have hrange : Set.range (TINT_DEF_00004_lowerSum TINT_PRO_00015_cantorIndicator (a := 0) (b := 1) (hab := h01)) = {0} := by
      ext r
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, rfl⟩; exact hlower_zero P
      · rintro rfl
        exact ⟨TINT_LEM_00003_equidistant h01 1 Nat.one_pos, hlower_zero _⟩
    rw [hrange, csSup_singleton]
  exact ⟨hdiscont, hint, hint_val⟩

end TratadoIntegracion.Chapter3
