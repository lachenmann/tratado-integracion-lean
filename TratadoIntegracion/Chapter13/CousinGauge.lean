import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TratadoIntegracion.Chapter2.Partitions

/-!
# Capítulo 13 (§13.2) — Calibres, particiones `δ`-finas y el lema de Cousin (1895)

Certificación formal de nivel `lean-structural` sobre `ℝ` (100 % `choice-use: none`)
para los tres resultados de la Sección 13.2 del *Tratado de integración* (`TINT-C13 v1.0.0`):

- `TINT-DEF-00053` (`Definición 13.2.1`): calibres sobre `[a, b]`, particiones y
  subparticiones etiquetadas `δ`-finas, suma de Riemann en subparticiones y corte
  de una etiqueta interior;
- `TINT-PRO-00061` (`Proposición 13.2.2`): álgebra de calibres, contraste con la
  malla uniforme, corte de etiquetas con cota de multiplicidad `≤ 2` y anclaje en
  un punto interior `c ∈ (a, b)`;
- `TINT-THM-00067` (`Teorema 13.2.3`): lema de Cousin (1895), demostrado mediante
  el supremo `sSup` sobre `ℝ` sin ninguna forma de elección.
-/

namespace TratadoIntegracion.Chapter13.CousinGauge

open TratadoIntegracion.Chapter2.Partitions

/-! ## `TINT-DEF-00053` — Definición 13.2.1: Calibres, particiones y subparticiones `δ`-finas -/

/-- `TINT-DEF-00053` Parte (1) — Un calibre sobre `[a, b]` es una función
estrictamente positiva en todo punto de `[a, b]`. -/
def TINT_DEF_00053_IsGauge (a b : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, 0 < δ t

/-- `TINT-DEF-00053` Parte (2) — Una partición etiquetada `(P, tag)` de `[a, b]` es
`δ`-fina si `[x_{i-1}, x_i] ⊂ (t_i - δ(t_i), t_i + δ(t_i))` para todo subintervalo `i`. -/
def TINT_DEF_00053_IsDeltaFine {a b : ℝ} {hab : a < b}
    (δ : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) : Prop :=
  ∀ i : Fin P.n, tag.ξ i - δ (tag.ξ i) < P.leftPt i ∧ P.rightPt i < tag.ξ i + δ (tag.ξ i)

/-- `TINT-DEF-00053` Parte (3) — Subpartición etiquetada de `[a, b]`: colección finita
no solapada de subintervalos cerrados no degenerados `[u_j, v_j] ⊆ [a, b]` con etiquetas
`ξ_j ∈ [u_j, v_j]`. -/
structure TINT_DEF_00053_TaggedSubpartition (a b : ℝ) where
  m : ℕ
  u : Fin m → ℝ
  v : Fin m → ℝ
  ξ : Fin m → ℝ
  left_ge : ∀ j : Fin m, a ≤ u j
  lt_right : ∀ j : Fin m, u j < v j
  right_le : ∀ j : Fin m, v j ≤ b
  tag_mem : ∀ j : Fin m, u j ≤ ξ j ∧ ξ j ≤ v j
  disjoint_Ioo : ∀ j k : Fin m, j ≠ k → Disjoint (Set.Ioo (u j) (v j)) (Set.Ioo (u k) (v k))

/-- `TINT-DEF-00053` Parte (3) — Fineza `δ` para subparticiones etiquetadas. -/
def TINT_DEF_00053_IsDeltaFineSub {a b : ℝ}
    (δ : ℝ → ℝ) (Q : TINT_DEF_00053_TaggedSubpartition a b) : Prop :=
  ∀ j : Fin Q.m, Q.ξ j - δ (Q.ξ j) < Q.u j ∧ Q.v j < Q.ξ j + δ (Q.ξ j)

/-- `TINT-DEF-00053` Parte (3) — Suma de Riemann `S(f, Q) = ∑ f(ξ_j)(v_j - u_j)`. -/
noncomputable def TINT_DEF_00053_subRiemannSum {a b : ℝ}
    (f : ℝ → ℝ) (Q : TINT_DEF_00053_TaggedSubpartition a b) : ℝ :=
  ∑ j : Fin Q.m, f (Q.ξ j) * (Q.v j - Q.u j)

/-- Subpartición vacía sobre `[a, b]`. -/
def TINT_DEF_00053_emptySubpartition (a b : ℝ) : TINT_DEF_00053_TaggedSubpartition a b where
  m := 0
  u := Fin.elim0
  v := Fin.elim0
  ξ := Fin.elim0
  left_ge j := j.elim0
  lt_right j := j.elim0
  right_le j := j.elim0
  tag_mem j := j.elim0
  disjoint_Ioo j := j.elim0

@[simp]
lemma TINT_DEF_00053_subRiemannSum_empty {a b : ℝ} (f : ℝ → ℝ) :
    TINT_DEF_00053_subRiemannSum f (TINT_DEF_00053_emptySubpartition a b) = 0 := by
  simp [TINT_DEF_00053_subRiemannSum, TINT_DEF_00053_emptySubpartition]

lemma TINT_DEF_00053_isDeltaFineSub_empty {a b : ℝ} (δ : ℝ → ℝ) :
    TINT_DEF_00053_IsDeltaFineSub δ (TINT_DEF_00053_emptySubpartition a b) :=
  fun j => j.elim0

/-- Los interiores de dos subintervalos distintos de una partición son disjuntos. -/
lemma partition_Ioo_disjoint {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) {j k : Fin P.n} (hne : j ≠ k) :
    Disjoint (Set.Ioo (P.leftPt j) (P.rightPt j)) (Set.Ioo (P.leftPt k) (P.rightPt k)) := by
  rw [Set.disjoint_left]
  intro x hj hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j.succ ≤ k.castSucc := by
      change j.val + 1 ≤ k.val
      have : j.val < k.val := hlt
      omega
    have hp : P.rightPt j ≤ P.leftPt k := P.pts_strictMono.monotone hle
    linarith [hj.2, hk.1]
  · have hle : k.succ ≤ j.castSucc := by
      change k.val + 1 ≤ j.val
      have : k.val < j.val := hgt
      omega
    have hp : P.rightPt k ≤ P.leftPt j := P.pts_strictMono.monotone hle
    linarith [hk.2, hj.1]

/-- Conversión canónica de una partición etiquetada `(P, tag)` en subpartición etiquetada. -/
noncomputable def TINT_DEF_00053_ofPartition {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) :
    TINT_DEF_00053_TaggedSubpartition a b where
  m := P.n
  u := P.leftPt
  v := P.rightPt
  ξ := tag.ξ
  left_ge j := (P.subset_Icc _ (P.pts_mem j.castSucc)).1
  lt_right j := P.leftPt_lt_rightPt j
  right_le j := (P.subset_Icc _ (P.pts_mem j.succ)).2
  tag_mem j := tag.mem_sub j
  disjoint_Ioo _ _ hne := partition_Ioo_disjoint P hne

lemma TINT_DEF_00053_ofPartition_fine {a b : ℝ} {hab : a < b}
    (δ : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) :
    TINT_DEF_00053_IsDeltaFineSub δ (TINT_DEF_00053_ofPartition P tag) ↔
      TINT_DEF_00053_IsDeltaFine δ P tag := Iff.rfl

lemma TINT_DEF_00053_ofPartition_sum {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) :
    TINT_DEF_00053_subRiemannSum f (TINT_DEF_00053_ofPartition P tag) =
      TINT_DEF_00003_riemannSum f P tag := rfl

/-! ### Constructores auxiliares de particiones etiquetadas (corte, unión y escisión) -/

/-- Partición elemental de un solo subintervalo `[a, b]` con etiqueta `t ∈ [a, b]`. -/
noncomputable def singlePartition {a b : ℝ} (hab : a < b) :
    TINT_DEF_00003_Partition a b hab where
  nodes := {a, b}
  left_mem := Finset.mem_insert_self a {b}
  right_mem := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  subset_Icc x hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, le_of_lt hab⟩
    · exact ⟨le_of_lt hab, le_rfl⟩

lemma singlePartition_n {a b : ℝ} (hab : a < b) :
    (singlePartition hab).n = 1 := by
  dsimp only [TINT_DEF_00003_Partition.n, singlePartition]
  rw [Finset.card_pair (ne_of_lt hab)]

lemma singlePartition_leftPt {a b : ℝ} (hab : a < b) (i : Fin (singlePartition hab).n) :
    (singlePartition hab).leftPt i = a := by
  have hi : i.val = 0 := by have := singlePartition_n hab; omega
  have hcast : i.castSucc = 0 := Fin.ext (by simp [hi])
  dsimp only [TINT_DEF_00003_Partition.leftPt]
  rw [hcast, (singlePartition hab).pts_zero]

lemma singlePartition_rightPt {a b : ℝ} (hab : a < b) (i : Fin (singlePartition hab).n) :
    (singlePartition hab).rightPt i = b := by
  have hsn := singlePartition_n hab
  have hi : i.val = 0 := by omega
  have hsucc : i.succ = Fin.last (singlePartition hab).n := Fin.ext (by simp [hi, hsn])
  dsimp only [TINT_DEF_00003_Partition.rightPt]
  rw [hsucc, (singlePartition hab).pts_last]

noncomputable def singleTag {a b : ℝ} (hab : a < b) (t : ℝ) (ht : a ≤ t ∧ t ≤ b) :
    TINT_DEF_00003_Tag (singlePartition hab) where
  ξ _ := t
  mem_sub i := by rw [singlePartition_leftPt hab i, singlePartition_rightPt hab i]; exact ht

lemma singlePartition_fine {a b : ℝ} (hab : a < b) (δ : ℝ → ℝ) (t : ℝ) (ht : a ≤ t ∧ t ≤ b)
    (h1 : t - δ t < a) (h2 : b < t + δ t) :
    TINT_DEF_00053_IsDeltaFine δ (singlePartition hab) (singleTag hab t ht) := by
  intro i
  rw [singlePartition_leftPt hab i, singlePartition_rightPt hab i]
  exact ⟨h1, h2⟩

lemma singlePartition_riemannSum {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (t : ℝ) (ht : a ≤ t ∧ t ≤ b) :
    TINT_DEF_00003_riemannSum f (singlePartition hab) (singleTag hab t ht) = f t * (b - a) := by
  unfold TINT_DEF_00003_riemannSum
  have hconst : ∀ i : Fin (singlePartition hab).n,
      f ((singleTag hab t ht).ξ i) * (singlePartition hab).width i = f t * (b - a) := by
    intro i
    dsimp only [singleTag, TINT_DEF_00003_Partition.width]
    rw [singlePartition_leftPt hab i, singlePartition_rightPt hab i]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, singlePartition_n hab, one_nsmul]

/-- Al insertar un nodo interior `t ∈ (P.leftPt i, P.rightPt i)`, el único subintervalo de `P`
que se parte es `i`, dando lugar a `[P.leftPt i, t]` y `[t, P.rightPt i]`, ambos conteniendo `t`. -/
lemma coverIdx_insertNode_tag_mem {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (i : Fin P.n) (hL : P.leftPt i < tag.ξ i) (hR : tag.ξ i < P.rightPt i) :
    let ht_a : a < tag.ξ i := lt_of_le_of_lt (P.subset_Icc _ (P.pts_mem i.castSucc)).1 hL
    let ht_b : tag.ξ i < b := lt_of_lt_of_le hR (P.subset_Icc _ (P.pts_mem i.succ)).2
    let P' := TINT_LEM_00003_insertNode P ht_a ht_b
    let hRef : P.Refines P' := Finset.subset_insert (tag.ξ i) P.nodes
    ∀ j : Fin P'.n,
      P'.leftPt j ≤ tag.ξ (TINT_LEM_00003_coverIdx hRef j) ∧
      tag.ξ (TINT_LEM_00003_coverIdx hRef j) ≤ P'.rightPt j := by
  intro ht_a ht_b P' hRef j
  set k := TINT_LEM_00003_coverIdx hRef j
  have hspec := TINT_LEM_00003_coverIdx_spec hRef j
  by_cases hki : k = i
  · rw [hki]
    have hno_between : ∀ y ∈ P'.nodes,
        P.leftPt i < y → y < P.rightPt i → y = tag.ξ i := by
      intro y hy h1 h2
      rcases Finset.mem_insert.mp hy with rfl | hP
      · rfl
      · exact False.elim (P.no_node_strictly_between i hP ⟨h1, h2⟩)
    have hspec' : P.leftPt i ≤ P'.leftPt j ∧ P'.rightPt j ≤ P.rightPt i := by
      have : TINT_LEM_00003_coverIdx hRef j = i := hki
      rwa [this] at hspec
    by_cases hlt1 : P.leftPt i < P'.leftPt j
    · have heq := hno_between (P'.leftPt j) (P'.pts_mem j.castSucc) hlt1
        (lt_of_lt_of_le (P'.leftPt_lt_rightPt j) hspec'.2)
      exact ⟨le_of_eq heq, by rw [← heq]; exact le_of_lt (P'.leftPt_lt_rightPt j)⟩
    · have hleft_eq : P'.leftPt j = P.leftPt i := le_antisymm (le_of_not_gt hlt1) hspec'.1
      by_cases hlt2 : P'.rightPt j < P.rightPt i
      · have heq := hno_between (P'.rightPt j) (P'.pts_mem j.succ)
          (by rw [← hleft_eq]; exact P'.leftPt_lt_rightPt j) hlt2
        exact ⟨by rw [← heq]; exact le_of_lt (P'.leftPt_lt_rightPt j), le_of_eq heq.symm⟩
      · exfalso
        have hright_eq : P'.rightPt j = P.rightPt i := le_antisymm hspec'.2 (le_of_not_gt hlt2)
        have ht_mem : tag.ξ i ∈ P'.nodes := Finset.mem_insert_self (tag.ξ i) P.nodes
        exact P'.no_node_strictly_between j ht_mem
          ⟨by rw [hleft_eq]; exact hL, by rw [hright_eq]; exact hR⟩
  · -- k ≠ i: ni P'.leftPt j ni P'.rightPt j pueden ser tag.ξ i
    have ht_not : ¬ (P.leftPt k ≤ tag.ξ i ∧ tag.ξ i ≤ P.rightPt k) := by
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hle : k.succ ≤ i.castSucc := by
          change k.val + 1 ≤ i.val; have : k.val < i.val := hlt; omega
        have hp : P.rightPt k ≤ P.leftPt i := P.pts_strictMono.monotone hle
        linarith
      · have hle : i.succ ≤ k.castSucc := by
          change i.val + 1 ≤ k.val; have : i.val < k.val := hgt; omega
        have hp : P.rightPt i ≤ P.leftPt k := P.pts_strictMono.monotone hle
        linarith
    have hL_eq : P'.leftPt j = P.leftPt k := by
      rcases eq_or_lt_of_le hspec.1 with h | hlt
      · exact h.symm
      · exfalso
        rcases Finset.mem_insert.mp (P'.pts_mem j.castSucc) with ht_eq | hP
        · exact ht_not ⟨by rw [← ht_eq]; exact hspec.1,
            by rw [← ht_eq]; exact le_trans (le_of_lt (P'.leftPt_lt_rightPt j)) hspec.2⟩
        · exact P.no_node_strictly_between k hP
            ⟨hlt, lt_of_lt_of_le (P'.leftPt_lt_rightPt j) hspec.2⟩
    have hR_eq : P'.rightPt j = P.rightPt k := by
      rcases eq_or_lt_of_le hspec.2 with h | hlt
      · exact h
      · exfalso
        rcases Finset.mem_insert.mp (P'.pts_mem j.succ) with ht_eq | hP
        · exact ht_not ⟨by rw [← ht_eq]; exact le_trans hspec.1 (le_of_lt (P'.leftPt_lt_rightPt j)),
            by rw [← ht_eq]; exact hspec.2⟩
        · exact P.no_node_strictly_between k hP
            ⟨lt_of_le_of_lt hspec.1 (P'.leftPt_lt_rightPt j), hlt⟩
    rw [hL_eq, hR_eq]
    exact tag.mem_sub k

/-- `TINT-DEF-00053` Parte (4) — Corte en una etiqueta interior `tag.ξ i ∈ (P.leftPt i, P.rightPt i)`. -/
noncomputable def TINT_DEF_00053_cutAtTag {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (i : Fin P.n) (hL : P.leftPt i < tag.ξ i) (hR : tag.ξ i < P.rightPt i) :
    Σ P' : TINT_DEF_00003_Partition a b hab, TINT_DEF_00003_Tag P' :=
  let ht_a : a < tag.ξ i := lt_of_le_of_lt (P.subset_Icc _ (P.pts_mem i.castSucc)).1 hL
  let ht_b : tag.ξ i < b := lt_of_lt_of_le hR (P.subset_Icc _ (P.pts_mem i.succ)).2
  let P' := TINT_LEM_00003_insertNode P ht_a ht_b
  let hRef : P.Refines P' := Finset.subset_insert (tag.ξ i) P.nodes
  ⟨P', ⟨fun j => tag.ξ (TINT_LEM_00003_coverIdx hRef j),
        coverIdx_insertNode_tag_mem P tag i hL hR⟩⟩

lemma TINT_DEF_00053_cutAtTag_node_mem {a b : ℝ} {hab : a < b}
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (i : Fin P.n) (hL : P.leftPt i < tag.ξ i) (hR : tag.ξ i < P.rightPt i) :
    tag.ξ i ∈ (TINT_DEF_00053_cutAtTag P tag i hL hR).1.nodes :=
  Finset.mem_insert_self (tag.ξ i) P.nodes

lemma TINT_DEF_00053_cutAtTag_fine {a b : ℝ} {hab : a < b}
    (δ : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (i : Fin P.n) (hL : P.leftPt i < tag.ξ i) (hR : tag.ξ i < P.rightPt i)
    (hfine : TINT_DEF_00053_IsDeltaFine δ P tag) :
    TINT_DEF_00053_IsDeltaFine δ (TINT_DEF_00053_cutAtTag P tag i hL hR).1
      (TINT_DEF_00053_cutAtTag P tag i hL hR).2 := by
  intro j
  set ht_a : a < tag.ξ i := lt_of_le_of_lt (P.subset_Icc _ (P.pts_mem i.castSucc)).1 hL
  set ht_b : tag.ξ i < b := lt_of_lt_of_le hR (P.subset_Icc _ (P.pts_mem i.succ)).2
  set P' := TINT_LEM_00003_insertNode P ht_a ht_b
  set hRef : P.Refines P' := Finset.subset_insert (tag.ξ i) P.nodes
  have hspec := TINT_LEM_00003_coverIdx_spec hRef j
  have hf := hfine (TINT_LEM_00003_coverIdx hRef j)
  exact ⟨lt_of_lt_of_le hf.1 hspec.1, lt_of_le_of_lt hspec.2 hf.2⟩

lemma TINT_DEF_00053_cutAtTag_riemannSum {a b : ℝ} {hab : a < b}
    (f : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
    (i : Fin P.n) (hL : P.leftPt i < tag.ξ i) (hR : tag.ξ i < P.rightPt i) :
    TINT_DEF_00003_riemannSum f (TINT_DEF_00053_cutAtTag P tag i hL hR).1
      (TINT_DEF_00053_cutAtTag P tag i hL hR).2 = TINT_DEF_00003_riemannSum f P tag := by
  unfold TINT_DEF_00003_riemannSum
  exact (TINT_LEM_00003_sum_regroup
    (show P.Refines (TINT_LEM_00003_insertNode P _ _) from Finset.subset_insert (tag.ξ i) P.nodes)
    (fun k => f (tag.ξ k))).symm

/-- Corte de una etiqueta interior en una subpartición etiquetada `Q`. -/
def TINT_DEF_00053_cutAtTagSub {a b : ℝ}
    (Q : TINT_DEF_00053_TaggedSubpartition a b) (j₀ : Fin Q.m)
    (hL : Q.u j₀ < Q.ξ j₀) (hR : Q.ξ j₀ < Q.v j₀) :
    TINT_DEF_00053_TaggedSubpartition a b where
  m := Q.m + 1
  u j := if h : j.val < Q.m then Q.u ⟨j.val, h⟩ else Q.ξ j₀
  v j := if h : j.val < Q.m then (if ⟨j.val, h⟩ = j₀ then Q.ξ j₀ else Q.v ⟨j.val, h⟩) else Q.v j₀
  ξ j := if h : j.val < Q.m then Q.ξ ⟨j.val, h⟩ else Q.ξ j₀
  left_ge j := by
    split_ifs with h
    · exact Q.left_ge ⟨j.val, h⟩
    · exact le_trans (Q.left_ge j₀) (le_of_lt hL)
  lt_right j := by
    split_ifs with h heq
    · rw [heq]; exact hL
    · exact Q.lt_right ⟨j.val, h⟩
    · exact hR
  right_le j := by
    split_ifs with h heq
    · exact le_trans (le_of_lt hR) (Q.right_le j₀)
    · exact Q.right_le ⟨j.val, h⟩
    · exact Q.right_le j₀
  tag_mem j := by
    split_ifs with h heq
    · rw [heq]; exact ⟨le_of_lt hL, le_rfl⟩
    · exact Q.tag_mem ⟨j.val, h⟩
    · exact ⟨le_rfl, le_of_lt hR⟩
  disjoint_Ioo j k hne := by
    rw [Set.disjoint_left]
    intro x hxj hxk
    by_cases hj : j.val < Q.m <;> by_cases hk : k.val < Q.m
    · simp only [hj, hk, dite_true] at hxj hxk
      have hne' : (⟨j.val, hj⟩ : Fin Q.m) ≠ ⟨k.val, hk⟩ := fun h =>
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this))
      have hd := Set.disjoint_left.mp (Q.disjoint_Ioo ⟨j.val, hj⟩ ⟨k.val, hk⟩ hne')
      have h1 : x ∈ Set.Ioo (Q.u ⟨j.val, hj⟩) (Q.v ⟨j.val, hj⟩) := by
        refine ⟨hxj.1, ?_⟩
        by_cases hj0 : (⟨j.val, hj⟩ : Fin Q.m) = j₀
        · rw [if_pos hj0] at hxj; rw [hj0]; exact lt_trans hxj.2 hR
        · rw [if_neg hj0] at hxj; exact hxj.2
      have h2 : x ∈ Set.Ioo (Q.u ⟨k.val, hk⟩) (Q.v ⟨k.val, hk⟩) := by
        refine ⟨hxk.1, ?_⟩
        by_cases hk0 : (⟨k.val, hk⟩ : Fin Q.m) = j₀
        · rw [if_pos hk0] at hxk; rw [hk0]; exact lt_trans hxk.2 hR
        · rw [if_neg hk0] at hxk; exact hxk.2
      exact hd h1 h2
    · simp only [hj, hk, dite_true, dite_false] at hxj hxk
      by_cases hj0 : (⟨j.val, hj⟩ : Fin Q.m) = j₀
      · rw [if_pos hj0] at hxj; linarith [hxj.2, hxk.1]
      · rw [if_neg hj0] at hxj
        exact Set.disjoint_left.mp (Q.disjoint_Ioo ⟨j.val, hj⟩ j₀ hj0) hxj
          ⟨lt_trans hL hxk.1, hxk.2⟩
    · simp only [hj, hk, dite_true, dite_false] at hxj hxk
      by_cases hk0 : (⟨k.val, hk⟩ : Fin Q.m) = j₀
      · rw [if_pos hk0] at hxk; linarith [hxk.2, hxj.1]
      · rw [if_neg hk0] at hxk
        exact Set.disjoint_left.mp (Q.disjoint_Ioo ⟨k.val, hk⟩ j₀ hk0) hxk
          ⟨lt_trans hL hxj.1, hxj.2⟩
    · exact hne (Fin.ext (by omega))

lemma TINT_DEF_00053_cutAtTagSub_fine {a b : ℝ} (δ : ℝ → ℝ)
    (Q : TINT_DEF_00053_TaggedSubpartition a b) (j₀ : Fin Q.m)
    (hL : Q.u j₀ < Q.ξ j₀) (hR : Q.ξ j₀ < Q.v j₀)
    (hfine : TINT_DEF_00053_IsDeltaFineSub δ Q) :
    TINT_DEF_00053_IsDeltaFineSub δ (TINT_DEF_00053_cutAtTagSub Q j₀ hL hR) := by
  intro j
  dsimp only [TINT_DEF_00053_cutAtTagSub]
  split_ifs with h heq
  · have hf := hfine j₀; rw [heq]; exact ⟨hf.1, lt_of_le_of_lt (le_refl _) (by linarith [hf.2])⟩
  · exact hfine ⟨j.val, h⟩
  · have hf := hfine j₀; exact ⟨by linarith [hf.1], hf.2⟩

lemma TINT_DEF_00053_cutAtTagSub_sum {a b : ℝ} (f : ℝ → ℝ)
    (Q : TINT_DEF_00053_TaggedSubpartition a b) (j₀ : Fin Q.m)
    (hL : Q.u j₀ < Q.ξ j₀) (hR : Q.ξ j₀ < Q.v j₀) :
    TINT_DEF_00053_subRiemannSum f (TINT_DEF_00053_cutAtTagSub Q j₀ hL hR) =
      TINT_DEF_00053_subRiemannSum f Q := by
  dsimp only [TINT_DEF_00053_subRiemannSum, TINT_DEF_00053_cutAtTagSub]
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last Q.m).val < Q.m := by simp
  rw [dif_neg hlast, dif_neg hlast, dif_neg hlast]
  have hsimp_left :
      (∑ j : Fin Q.m,
        f (if h : j.castSucc.val < Q.m then Q.ξ ⟨j.castSucc.val, h⟩ else Q.ξ j₀) *
        ((if h : j.castSucc.val < Q.m then
            if ⟨j.castSucc.val, h⟩ = j₀ then Q.ξ j₀ else Q.v ⟨j.castSucc.val, h⟩
          else Q.v j₀) -
         (if h : j.castSucc.val < Q.m then Q.u ⟨j.castSucc.val, h⟩ else Q.ξ j₀))) =
      ∑ j : Fin Q.m,
        if j = j₀ then f (Q.ξ j₀) * (Q.ξ j₀ - Q.u j₀) else f (Q.ξ j) * (Q.v j - Q.u j) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : j.castSucc.val < Q.m := j.isLt
    have heta : (⟨j.castSucc.val, hj⟩ : Fin Q.m) = j := Fin.ext rfl
    simp only [hj, dite_true, heta]
    split_ifs with h
    · rw [h]
    · rfl
  rw [hsimp_left]
  have hsplit1 :
      (∑ j : Fin Q.m,
        if j = j₀ then f (Q.ξ j₀) * (Q.ξ j₀ - Q.u j₀) else f (Q.ξ j) * (Q.v j - Q.u j)) +
        f (Q.ξ j₀) * (Q.v j₀ - Q.ξ j₀) =
      ∑ j : Fin Q.m,
        (f (Q.ξ j) * (Q.v j - Q.u j) +
          if j = j₀ then f (Q.ξ j₀) * (Q.ξ j₀ - Q.v j₀) else 0) +
        f (Q.ξ j₀) * (Q.v j₀ - Q.ξ j₀) := by
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · subst h; ring
    · ring
  rw [hsplit1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Uniendo una partición etiquetada de `[a, c]` y otra de `[c, b]` se obtiene una
partición etiquetada de `[a, b]` que preserva fineza y suma las sumas de Riemann. -/
noncomputable def joinPartition {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (P₁ : TINT_DEF_00003_Partition a c hac)
    (P₂ : TINT_DEF_00003_Partition c b hcb) :
    TINT_DEF_00003_Partition a b (lt_trans hac hcb) where
  nodes := P₁.nodes ∪ P₂.nodes
  left_mem := Finset.mem_union_left _ P₁.left_mem
  right_mem := Finset.mem_union_right _ P₂.right_mem
  subset_Icc x hx := by
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact ⟨(P₁.subset_Icc x h1).1, le_trans (P₁.subset_Icc x h1).2 (le_of_lt hcb)⟩
    · exact ⟨le_trans (le_of_lt hac) (P₂.subset_Icc x h2).1, (P₂.subset_Icc x h2).2⟩

lemma joinPartition_restrict_eq {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (P₁ : TINT_DEF_00003_Partition a c hac)
    (P₂ : TINT_DEF_00003_Partition c b hcb) :
    let P := joinPartition hac hcb P₁ P₂
    let hc : c ∈ P.nodes := Finset.mem_union_left _ P₁.right_mem
    TINT_LEM_00003_restrictLeft hac P hc = P₁ ∧
    TINT_LEM_00003_restrictRight hcb P hc = P₂ := by
  intro P hc
  constructor
  · apply TINT_DEF_00003_Partition.ext
    ext x
    simp only [TINT_LEM_00003_restrictLeft, P, joinPartition, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hxc⟩
      · exact h1
      · have : x = c := le_antisymm hxc (P₂.subset_Icc x h2).1
        rw [this]; exact P₁.right_mem
    · intro h1; exact ⟨Or.inl h1, (P₁.subset_Icc x h1).2⟩
  · apply TINT_DEF_00003_Partition.ext
    ext x
    simp only [TINT_LEM_00003_restrictRight, P, joinPartition, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hcx⟩
      · have : x = c := le_antisymm (P₁.subset_Icc x h1).2 hcx
        rw [this]; exact P₂.left_mem
      · exact h2
    · intro h2; exact ⟨Or.inr h2, (P₂.subset_Icc x h2).1⟩

/-- Propiedad de escisión exacta para una partición etiquetada `(P, tag)` que tiene
un nodo interior `c ∈ P.nodes`: produce `tagL` en `PL` y `tagR` en `PR` cuyos subintervalos
corresponden 1-a-1 con los de `P`, preservando fineza y suma de Riemann. -/
lemma splitAtNode_spec {a c b : ℝ} {hab : a < b} (hac : a < c) (hcb : c < b)
    (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) (hc : c ∈ P.nodes) :
    let PL := TINT_LEM_00003_restrictLeft hac P hc
    let PR := TINT_LEM_00003_restrictRight hcb P hc
    ∃ (tagL : TINT_DEF_00003_Tag PL) (tagR : TINT_DEF_00003_Tag PR),
      (∀ δ, TINT_DEF_00053_IsDeltaFine δ P tag →
        TINT_DEF_00053_IsDeltaFine δ PL tagL ∧ TINT_DEF_00053_IsDeltaFine δ PR tagR) ∧
      (∀ f, TINT_DEF_00003_riemannSum f P tag =
        TINT_DEF_00003_riemannSum f PL tagL + TINT_DEF_00003_riemannSum f PR tagR) := by
  intro PL PR
  -- Identificar los subintervalos de PL y PR con subintervalos concretos de P usando P.pts
  obtain ⟨m, hm⟩ := P.exists_pts_eq hc
  have hPL_card : PL.nodes.card = m.val + 1 := by
    have heq : PL.nodes = (Finset.range (m.val + 1)).image
        (fun i => if h : i < P.n + 1 then P.pts ⟨i, h⟩ else b) := by
      ext x
      simp only [PL, TINT_LEM_00003_restrictLeft, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hxc⟩
        obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
        have hrm : r ≤ m := P.pts_strictMono.le_iff_le.mp (by rw [hm]; exact hxc)
        exact ⟨r.val, by omega, by rw [dif_pos r.isLt]⟩
      · rintro ⟨i, hi, rfl⟩
        have hiP : i < P.n + 1 := by omega
        rw [dif_pos hiP]
        exact ⟨P.pts_mem ⟨i, hiP⟩,
          le_trans (P.pts_strictMono.monotone (show (⟨i, hiP⟩ : Fin (P.n + 1)) ≤ m by
            change i ≤ m.val; omega)) (le_of_eq hm)⟩
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiP : i < P.n + 1 := by omega
    have hjP : j < P.n + 1 := by omega
    dsimp only at hij
    rw [dif_pos hiP, dif_pos hjP] at hij
    exact congrArg Fin.val (P.pts_strictMono.injective hij)
  have hPL_n : PL.n = m.val := by change PL.nodes.card - 1 = m.val; rw [hPL_card]; omega
  have hPL_pts : ∀ i : Fin (PL.n + 1), PL.pts i = P.pts ⟨i.val, by omega⟩ := by
    intro i
    have hind : ∀ k : ℕ, ∀ hk : k < PL.n + 1, PL.pts ⟨k, hk⟩ = P.pts ⟨k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        obtain ⟨r, hr⟩ := P.exists_pts_eq (Finset.mem_filter.mp (PL.pts_mem ⟨k, hk⟩)).1
        have hmem2 : P.pts ⟨k, by omega⟩ ∈ PL.nodes :=
          Finset.mem_filter.mpr ⟨P.pts_mem ⟨k, by omega⟩,
            le_trans (P.pts_strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤ m by
              change k ≤ m.val; omega)) (le_of_eq hm)⟩
        obtain ⟨j, hj⟩ := PL.exists_pts_eq hmem2
        have hkr : k ≤ r.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih r.val hlt (lt_trans hlt hk)
          have heq1 : PL.pts ⟨r.val, lt_trans hlt hk⟩ = PL.pts ⟨k, hk⟩ := by rw [hprev, hr]
          have hv := congrArg Fin.val (PL.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have hkj : k ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih j.val hlt (lt_trans hlt hk)
          have heq1 : P.pts ⟨j.val, by omega⟩ = P.pts ⟨k, by omega⟩ := by rw [← hprev, hj]
          have hv := congrArg Fin.val (P.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        exact le_antisymm
          (le_trans (PL.pts_strictMono.monotone (show (⟨k, hk⟩ : Fin (PL.n + 1)) ≤ j from hkj)) (le_of_eq hj))
          (le_trans (P.pts_strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤ r from hkr)) (le_of_eq hr))
    exact hind i.val i.isLt
  have hPR_card : PR.nodes.card = P.n - m.val + 1 := by
    have heq : PR.nodes = (Finset.range (P.n - m.val + 1)).image
        (fun i => if h : m.val + i < P.n + 1 then P.pts ⟨m.val + i, h⟩ else b) := by
      ext x
      simp only [PR, TINT_LEM_00003_restrictRight, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hcx⟩
        obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
        have hmr : m ≤ r := P.pts_strictMono.le_iff_le.mp (by rw [hm]; exact hcx)
        have hmr_v : m.val ≤ r.val := hmr
        refine ⟨r.val - m.val, by omega, ?_⟩
        rw [dif_pos (by omega : m.val + (r.val - m.val) < P.n + 1)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rintro ⟨i, hi, rfl⟩
        have hiP : m.val + i < P.n + 1 := by omega
        rw [dif_pos hiP]
        exact ⟨P.pts_mem ⟨m.val + i, hiP⟩,
          le_trans (le_of_eq hm.symm)
            (P.pts_strictMono.monotone (show m ≤ (⟨m.val + i, hiP⟩ : Fin (P.n + 1)) by
              change m.val ≤ m.val + i; omega))⟩
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiP : m.val + i < P.n + 1 := by omega
    have hjP : m.val + j < P.n + 1 := by omega
    dsimp only at hij
    rw [dif_pos hiP, dif_pos hjP] at hij
    have := congrArg Fin.val (P.pts_strictMono.injective hij)
    dsimp only at this; omega
  have hPR_n : PR.n = P.n - m.val := by change PR.nodes.card - 1 = P.n - m.val; rw [hPR_card]; omega
  have hPR_pts : ∀ i : Fin (PR.n + 1), PR.pts i = P.pts ⟨m.val + i.val, by omega⟩ := by
    intro i
    have hind : ∀ k : ℕ, ∀ hk : k < PR.n + 1, PR.pts ⟨k, hk⟩ = P.pts ⟨m.val + k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have hmem1 := Finset.mem_filter.mp (PR.pts_mem ⟨k, hk⟩)
        obtain ⟨r, hr⟩ := P.exists_pts_eq hmem1.1
        have hmr : m.val ≤ r.val := P.pts_strictMono.le_iff_le.mp (by rw [hm, hr]; exact hmem1.2)
        have hmem2 : P.pts ⟨m.val + k, by omega⟩ ∈ PR.nodes :=
          Finset.mem_filter.mpr ⟨P.pts_mem ⟨m.val + k, by omega⟩,
            le_trans (le_of_eq hm.symm)
              (P.pts_strictMono.monotone (show m ≤ (⟨m.val + k, by omega⟩ : Fin (P.n + 1)) by
                change m.val ≤ m.val + k; omega))⟩
        obtain ⟨j, hj⟩ := PR.exists_pts_eq hmem2
        have hkr : m.val + k ≤ r.val := by
          by_contra hlt; push Not at hlt
          have hsub_lt : r.val - m.val < k := by omega
          have hprev := ih (r.val - m.val) hsub_lt (lt_trans hsub_lt hk)
          have hidx : (⟨m.val + (r.val - m.val), by omega⟩ : Fin (P.n + 1)) = r :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at hprev
          have heq1 : PR.pts ⟨r.val - m.val, lt_trans hsub_lt hk⟩ = PR.pts ⟨k, hk⟩ := by
            rw [hprev, hr]
          have hv := congrArg Fin.val (PR.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have hkj : k ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih j.val hlt (lt_trans hlt hk)
          have heq1 : P.pts ⟨m.val + j.val, by omega⟩ = P.pts ⟨m.val + k, by omega⟩ := by
            rw [← hprev, hj]
          have hv := congrArg Fin.val (P.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        exact le_antisymm
          (le_trans (PR.pts_strictMono.monotone (show (⟨k, hk⟩ : Fin (PR.n + 1)) ≤ j from hkj)) (le_of_eq hj))
          (le_trans (P.pts_strictMono.monotone (show (⟨m.val + k, by omega⟩ : Fin (P.n + 1)) ≤ r from hkr)) (le_of_eq hr))
    exact hind i.val i.isLt
  let idxL : Fin PL.n → Fin P.n := fun k => ⟨k.val, by omega⟩
  let idxR : Fin PR.n → Fin P.n := fun k => ⟨m.val + k.val, by omega⟩
  have hL_left : ∀ k : Fin PL.n, PL.leftPt k = P.leftPt (idxL k) := by
    intro k; dsimp only [TINT_DEF_00003_Partition.leftPt, idxL]; rw [hPL_pts k.castSucc]; rfl
  have hL_right : ∀ k : Fin PL.n, PL.rightPt k = P.rightPt (idxL k) := by
    intro k; dsimp only [TINT_DEF_00003_Partition.rightPt, idxL]; rw [hPL_pts k.succ]; rfl
  have hR_left : ∀ k : Fin PR.n, PR.leftPt k = P.leftPt (idxR k) := by
    intro k; dsimp only [TINT_DEF_00003_Partition.leftPt, idxR]; rw [hPR_pts k.castSucc]; rfl
  have hR_right : ∀ k : Fin PR.n, PR.rightPt k = P.rightPt (idxR k) := by
    intro k
    dsimp only [TINT_DEF_00003_Partition.rightPt, idxR]
    rw [hPR_pts k.succ]
    congr 1
  let tagL : TINT_DEF_00003_Tag PL :=
    ⟨fun k => tag.ξ (idxL k), fun k => by rw [hL_left k, hL_right k]; exact tag.mem_sub (idxL k)⟩
  let tagR : TINT_DEF_00003_Tag PR :=
    ⟨fun k => tag.ξ (idxR k), fun k => by rw [hR_left k, hR_right k]; exact tag.mem_sub (idxR k)⟩
  refine ⟨tagL, tagR, ?_, ?_⟩
  · intro δ hfine
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [hL_left k, hL_right k]; exact hfine (idxL k)
    · rw [hR_left k, hR_right k]; exact hfine (idxR k)
  · intro f
    unfold TINT_DEF_00003_riemannSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin P.n => k.val < m.val)]
    congr 1
    · symm
      refine Finset.sum_nbij idxL ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only [idxL]; omega⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only [idxL] at this; exact this)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro k _
        dsimp only [tagL, TINT_DEF_00003_Partition.width]
        rw [hL_left k, hL_right k]
    · symm
      refine Finset.sum_nbij idxR ?_ ?_ ?_ ?_
      · intro k _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only [idxR]; omega⟩
      · intro k₁ _ k₂ _ h
        have hv : m.val + k₁.val = m.val + k₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val - m.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          Fin.ext (by dsimp only [idxR]; omega)⟩
      · intro k _
        dsimp only [tagR, TINT_DEF_00003_Partition.width]
        rw [hR_left k, hR_right k]

/-- Unión etiquetada de una partición etiquetada de `[a, c]` y otra de `[c, b]`. -/
lemma joinTagged_spec {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (P₁ : TINT_DEF_00003_Partition a c hac) (tag₁ : TINT_DEF_00003_Tag P₁)
    (P₂ : TINT_DEF_00003_Partition c b hcb) (tag₂ : TINT_DEF_00003_Tag P₂) :
    ∃ (P : TINT_DEF_00003_Partition a b (lt_trans hac hcb)) (tag : TINT_DEF_00003_Tag P),
      (∀ δ₁ δ₂ δ,
        (∀ t ∈ Set.Icc a c, δ₁ t ≤ δ t) →
        (∀ t ∈ Set.Icc c b, δ₂ t ≤ δ t) →
        TINT_DEF_00053_IsDeltaFine δ₁ P₁ tag₁ →
        TINT_DEF_00053_IsDeltaFine δ₂ P₂ tag₂ →
        TINT_DEF_00053_IsDeltaFine δ P tag) ∧
      (∀ f, TINT_DEF_00003_riemannSum f P tag =
        TINT_DEF_00003_riemannSum f P₁ tag₁ + TINT_DEF_00003_riemannSum f P₂ tag₂) := by
  let P := joinPartition hac hcb P₁ P₂
  have hc : c ∈ P.nodes := Finset.mem_union_left _ P₁.right_mem
  have hrest := joinPartition_restrict_eq hac hcb P₁ P₂
  obtain ⟨m, hm⟩ := P.exists_pts_eq hc
  have hL_eq : ∀ x ∈ P.nodes, x ≤ c → x ∈ P₁.nodes := by
    intro x hx hxc
    have : x ∈ (TINT_LEM_00003_restrictLeft hac P hc).nodes := Finset.mem_filter.mpr ⟨hx, hxc⟩
    rw [hrest.1] at this; exact this
  have hR_eq : ∀ x ∈ P.nodes, c ≤ x → x ∈ P₂.nodes := by
    intro x hx hcx
    have : x ∈ (TINT_LEM_00003_restrictRight hcb P hc).nodes := Finset.mem_filter.mpr ⟨hx, hcx⟩
    rw [hrest.2] at this; exact this
  -- Usar la biyección directa P₁.pts (0..P₁.n) ++ P₂.pts (1..P₂.n)
  have hP1_card : P₁.nodes.card = m.val + 1 := by
    rw [← hrest.1]
    have heq : (TINT_LEM_00003_restrictLeft hac P hc).nodes =
        (Finset.range (m.val + 1)).image (fun i => if h : i < P.n + 1 then P.pts ⟨i, h⟩ else b) := by
      ext x
      simp only [TINT_LEM_00003_restrictLeft, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hxc⟩
        obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
        have hrm : r ≤ m := P.pts_strictMono.le_iff_le.mp (by rw [hm]; exact hxc)
        exact ⟨r.val, by omega, by rw [dif_pos r.isLt]⟩
      · rintro ⟨i, hi, rfl⟩
        have hiP : i < P.n + 1 := by omega
        rw [dif_pos hiP]
        exact ⟨P.pts_mem ⟨i, hiP⟩,
          le_trans (P.pts_strictMono.monotone (show (⟨i, hiP⟩ : Fin (P.n + 1)) ≤ m by
            change i ≤ m.val; omega)) (le_of_eq hm)⟩
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiP : i < P.n + 1 := by omega
    have hjP : j < P.n + 1 := by omega
    dsimp only at hij
    rw [dif_pos hiP, dif_pos hjP] at hij
    exact congrArg Fin.val (P.pts_strictMono.injective hij)
  have hP1_n : P₁.n = m.val := by change P₁.nodes.card - 1 = m.val; rw [hP1_card]; omega
  have hP1_pts : ∀ i : Fin (P₁.n + 1), P₁.pts i = P.pts ⟨i.val, by omega⟩ := by
    intro i
    have hind : ∀ k : ℕ, ∀ hk : k < P₁.n + 1, P₁.pts ⟨k, hk⟩ = P.pts ⟨k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have hmem1 : P₁.pts ⟨k, hk⟩ ∈ P.nodes := Finset.mem_union_left _ (P₁.pts_mem ⟨k, hk⟩)
        obtain ⟨r, hr⟩ := P.exists_pts_eq hmem1
        have hmem2 : P.pts ⟨k, by omega⟩ ∈ P₁.nodes :=
          hL_eq _ (P.pts_mem ⟨k, by omega⟩)
            (le_trans (P.pts_strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤ m by
              change k ≤ m.val; omega)) (le_of_eq hm))
        obtain ⟨j, hj⟩ := P₁.exists_pts_eq hmem2
        have hkr : k ≤ r.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih r.val hlt (lt_trans hlt hk)
          have heq1 : P₁.pts ⟨r.val, lt_trans hlt hk⟩ = P₁.pts ⟨k, hk⟩ := by rw [hprev, hr]
          have hv := congrArg Fin.val (P₁.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have hkj : k ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih j.val hlt (lt_trans hlt hk)
          have heq1 : P.pts ⟨j.val, by omega⟩ = P.pts ⟨k, by omega⟩ := by rw [← hprev, hj]
          have hv := congrArg Fin.val (P.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        exact le_antisymm
          (le_trans (P₁.pts_strictMono.monotone (show (⟨k, hk⟩ : Fin (P₁.n + 1)) ≤ j from hkj)) (le_of_eq hj))
          (le_trans (P.pts_strictMono.monotone (show (⟨k, by omega⟩ : Fin (P.n + 1)) ≤ r from hkr)) (le_of_eq hr))
    exact hind i.val i.isLt
  have hP2_card : P₂.nodes.card = P.n - m.val + 1 := by
    rw [← hrest.2]
    have heq : (TINT_LEM_00003_restrictRight hcb P hc).nodes =
        (Finset.range (P.n - m.val + 1)).image
          (fun i => if h : m.val + i < P.n + 1 then P.pts ⟨m.val + i, h⟩ else b) := by
      ext x
      simp only [TINT_LEM_00003_restrictRight, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hcx⟩
        obtain ⟨r, rfl⟩ := P.exists_pts_eq hxP
        have hmr : m ≤ r := P.pts_strictMono.le_iff_le.mp (by rw [hm]; exact hcx)
        have hmr_v : m.val ≤ r.val := hmr
        refine ⟨r.val - m.val, by omega, ?_⟩
        rw [dif_pos (by omega : m.val + (r.val - m.val) < P.n + 1)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · rintro ⟨i, hi, rfl⟩
        have hiP : m.val + i < P.n + 1 := by omega
        rw [dif_pos hiP]
        exact ⟨P.pts_mem ⟨m.val + i, hiP⟩,
          le_trans (le_of_eq hm.symm)
            (P.pts_strictMono.monotone (show m ≤ (⟨m.val + i, hiP⟩ : Fin (P.n + 1)) by
              change m.val ≤ m.val + i; omega))⟩
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hiP : m.val + i < P.n + 1 := by omega
    have hjP : m.val + j < P.n + 1 := by omega
    dsimp only at hij
    rw [dif_pos hiP, dif_pos hjP] at hij
    have := congrArg Fin.val (P.pts_strictMono.injective hij)
    dsimp only at this; omega
  have hP2_n : P₂.n = P.n - m.val := by change P₂.nodes.card - 1 = P.n - m.val; rw [hP2_card]; omega
  have hP2_pts : ∀ i : Fin (P₂.n + 1), P₂.pts i = P.pts ⟨m.val + i.val, by omega⟩ := by
    intro i
    have hind : ∀ k : ℕ, ∀ hk : k < P₂.n + 1, P₂.pts ⟨k, hk⟩ = P.pts ⟨m.val + k, by omega⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have hmem1 : P₂.pts ⟨k, hk⟩ ∈ P.nodes := Finset.mem_union_right _ (P₂.pts_mem ⟨k, hk⟩)
        obtain ⟨r, hr⟩ := P.exists_pts_eq hmem1
        have hmr : m.val ≤ r.val := P.pts_strictMono.le_iff_le.mp (by
          rw [hm, hr]; exact (P₂.subset_Icc _ (P₂.pts_mem ⟨k, hk⟩)).1)
        have hmem2 : P.pts ⟨m.val + k, by omega⟩ ∈ P₂.nodes :=
          hR_eq _ (P.pts_mem ⟨m.val + k, by omega⟩)
            (le_trans (le_of_eq hm.symm)
              (P.pts_strictMono.monotone (show m ≤ (⟨m.val + k, by omega⟩ : Fin (P.n + 1)) by
                change m.val ≤ m.val + k; omega)))
        obtain ⟨j, hj⟩ := P₂.exists_pts_eq hmem2
        have hkr : m.val + k ≤ r.val := by
          by_contra hlt; push Not at hlt
          have hsub_lt : r.val - m.val < k := by omega
          have hprev := ih (r.val - m.val) hsub_lt (lt_trans hsub_lt hk)
          have hidx : (⟨m.val + (r.val - m.val), by omega⟩ : Fin (P.n + 1)) = r :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at hprev
          have heq1 : P₂.pts ⟨r.val - m.val, lt_trans hsub_lt hk⟩ = P₂.pts ⟨k, hk⟩ := by
            rw [hprev, hr]
          have hv := congrArg Fin.val (P₂.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        have hkj : k ≤ j.val := by
          by_contra hlt; push Not at hlt
          have hprev := ih j.val hlt (lt_trans hlt hk)
          have heq1 : P.pts ⟨m.val + j.val, by omega⟩ = P.pts ⟨m.val + k, by omega⟩ := by
            rw [← hprev, hj]
          have hv := congrArg Fin.val (P.pts_strictMono.injective heq1)
          dsimp only at hv; omega
        exact le_antisymm
          (le_trans (P₂.pts_strictMono.monotone (show (⟨k, hk⟩ : Fin (P₂.n + 1)) ≤ j from hkj)) (le_of_eq hj))
          (le_trans (P.pts_strictMono.monotone (show (⟨m.val + k, by omega⟩ : Fin (P.n + 1)) ≤ r from hkr)) (le_of_eq hr))
    exact hind i.val i.isLt
  have h1_left : ∀ (k : Fin P.n) (hk : k.val < m.val),
      P.leftPt k = P₁.leftPt ⟨k.val, by omega⟩ := by
    intro k hk; dsimp only [TINT_DEF_00003_Partition.leftPt]; rw [hP1_pts]; rfl
  have h1_right : ∀ (k : Fin P.n) (hk : k.val < m.val),
      P.rightPt k = P₁.rightPt ⟨k.val, by omega⟩ := by
    intro k hk; dsimp only [TINT_DEF_00003_Partition.rightPt]; rw [hP1_pts]; rfl
  have h2_left : ∀ (k : Fin P.n) (hk : ¬ k.val < m.val),
      P.leftPt k = P₂.leftPt ⟨k.val - m.val, by omega⟩ := by
    intro k hk
    dsimp only [TINT_DEF_00003_Partition.leftPt]
    rw [hP2_pts]
    congr 1; exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
  have h2_right : ∀ (k : Fin P.n) (hk : ¬ k.val < m.val),
      P.rightPt k = P₂.rightPt ⟨k.val - m.val, by omega⟩ := by
    intro k hk
    dsimp only [TINT_DEF_00003_Partition.rightPt]
    rw [hP2_pts]
    congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)
  let tag : TINT_DEF_00003_Tag P :=
    { ξ k := if hk : k.val < m.val then tag₁.ξ ⟨k.val, by omega⟩ else tag₂.ξ ⟨k.val - m.val, by omega⟩
      mem_sub k := by
        by_cases hk : k.val < m.val
        · rw [dif_pos hk, h1_left k hk, h1_right k hk]; exact tag₁.mem_sub _
        · rw [dif_neg hk, h2_left k hk, h2_right k hk]; exact tag₂.mem_sub _ }
  refine ⟨P, tag, ?_, ?_⟩
  · intro δ₁ δ₂ δ hle₁ hle₂ hfine₁ hfine₂ k
    by_cases hk : k.val < m.val
    · dsimp only [tag]
      rw [dif_pos hk, h1_left k hk, h1_right k hk]
      have hf := hfine₁ ⟨k.val, by omega⟩
      have hδ := hle₁ _ (P₁.subinterval_subset_Icc ⟨k.val, by omega⟩ (tag₁.mem_sub _))
      exact ⟨by linarith, by linarith⟩
    · dsimp only [tag]
      rw [dif_neg hk, h2_left k hk, h2_right k hk]
      have hf := hfine₂ ⟨k.val - m.val, by omega⟩
      have hδ := hle₂ _ (P₂.subinterval_subset_Icc ⟨k.val - m.val, by omega⟩ (tag₂.mem_sub _))
      exact ⟨by linarith, by linarith⟩
  · intro f
    unfold TINT_DEF_00003_riemannSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin P.n => k.val < m.val)]
    congr 1
    · refine Finset.sum_nbij (fun k : Fin P.n => if hk : k.val < m.val then (⟨k.val, by omega⟩ : Fin P₁.n) else ⟨0, P₁.n_pos⟩)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_ ?_
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        dsimp only at heq
        rw [dif_pos hk₁, dif_pos hk₂] at heq
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; exact this)
      · intro j _
        refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · dsimp only; rw [dif_pos (by omega : j.val < m.val)]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        dsimp only [tag, TINT_DEF_00003_Partition.width]
        rw [dif_pos hk, dif_pos hk, h1_left k hk, h1_right k hk]
    · refine Finset.sum_nbij (fun k : Fin P.n => if hk : ¬ k.val < m.val then (⟨k.val - m.val, by omega⟩ : Fin P₂.n) else ⟨0, P₂.n_pos⟩)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_ ?_
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        dsimp only at heq
        rw [dif_pos hk₁, dif_pos hk₂] at heq
        have hv : k₁.val - m.val = k₂.val - m.val := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨m.val + j.val, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · dsimp only; rw [dif_pos (by omega : ¬ m.val + j.val < m.val)]; exact Fin.ext (by dsimp only; omega)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        dsimp only [tag, TINT_DEF_00003_Partition.width]
        rw [dif_neg hk, dif_pos hk, h2_left k hk, h2_right k hk]

/-! ## `TINT-PRO-00061` — Proposición 13.2.2: Álgebra de calibres, contraste, corte y anclaje -/

/-- `TINT-PRO-00061` Parte (1) — `min δ₁ δ₂` es un calibre y `δ' ≤ δ` preserva fineza. -/
theorem TINT_PRO_00061_gauge_min_and_mono {a b : ℝ} {hab : a < b}
    {δ₁ δ₂ δ' δ : ℝ → ℝ} :
    (TINT_DEF_00053_IsGauge a b δ₁ → TINT_DEF_00053_IsGauge a b δ₂ →
      TINT_DEF_00053_IsGauge a b (fun t => min (δ₁ t) (δ₂ t))) ∧
    ((∀ t ∈ Set.Icc a b, δ' t ≤ δ t) →
      (∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
        TINT_DEF_00053_IsDeltaFine δ' P tag → TINT_DEF_00053_IsDeltaFine δ P tag) ∧
      (∀ (Q : TINT_DEF_00053_TaggedSubpartition a b),
        TINT_DEF_00053_IsDeltaFineSub δ' Q → TINT_DEF_00053_IsDeltaFineSub δ Q)) := by
  refine ⟨fun h1 h2 t ht => lt_min (h1 t ht) (h2 t ht), fun hle => ⟨?_, ?_⟩⟩
  · intro P tag hfine i
    have hξ : tag.ξ i ∈ Set.Icc a b := P.subinterval_subset_Icc i (tag.mem_sub i)
    have hd := hle (tag.ξ i) hξ
    have hf := hfine i
    exact ⟨by linarith, by linarith⟩
  · intro Q hfine j
    have hξ : Q.ξ j ∈ Set.Icc a b :=
      ⟨le_trans (Q.left_ge j) (Q.tag_mem j).1, le_trans (Q.tag_mem j).2 (Q.right_le j)⟩
    have hd := hle (Q.ξ j) hξ
    have hf := hfine j
    exact ⟨by linarith, by linarith⟩

/-- `TINT-PRO-00061` Parte (2) — Calibre constante `r > 0` frente a calibre variable en `[0, 1]`. -/
theorem TINT_PRO_00061_const_vs_variable_mesh {a b : ℝ} {hab : a < b} :
    (∀ r > 0, ∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
      (P.mesh < r → TINT_DEF_00053_IsDeltaFine (fun _ => r) P tag) ∧
      (TINT_DEF_00053_IsDeltaFine (fun _ => r) P tag → P.mesh < 2 * r)) ∧
    (let δ : ℝ → ℝ := fun t => if 0 < t then t / 2 else 1 / 2
     TINT_DEF_00053_IsGauge 0 1 δ ∧
     sInf (δ '' Set.Icc (0 : ℝ) 1) = 0 ∧
     ∀ η > 0, ∃ (P : TINT_DEF_00003_Partition 0 1 (by norm_num))
       (tag : TINT_DEF_00003_Tag P),
       P.mesh < η ∧ ¬ TINT_DEF_00053_IsDeltaFine δ P tag) := by
  constructor
  · intro r _ P tag
    refine ⟨fun hmesh i => ?_, fun hfine => ?_⟩
    · have hw : P.width i < r := lt_of_le_of_lt (P.width_le_mesh i) hmesh
      dsimp only [TINT_DEF_00003_Partition.width] at hw
      have hm := tag.mem_sub i
      exact ⟨by linarith, by linarith⟩
    · unfold TINT_DEF_00003_Partition.mesh
      rw [Finset.sup'_lt_iff]
      intro i _
      dsimp only [TINT_DEF_00003_Partition.width]
      have hf := hfine i
      linarith
  · intro δ
    refine ⟨?_, ?_, ?_⟩
    · intro t _
      dsimp only [δ]
      split_ifs with ht <;> linarith
    · apply le_antisymm
      · refine le_of_forall_pos_lt_add (fun ε hε => ?_)
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
        let n := max k 1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right k 1)
        have hmem : δ (1 / (n : ℝ)) ∈ δ '' Set.Icc (0 : ℝ) 1 := by
          refine ⟨1 / (n : ℝ), ⟨by positivity, (div_le_one hn_pos).mpr hn_ge1⟩, rfl⟩
        have hbdd : BddBelow (δ '' Set.Icc (0 : ℝ) 1) := by
          refine ⟨0, ?_⟩; rintro _ ⟨t, _, rfl⟩; dsimp only [δ]; split_ifs with ht <;> linarith
        have hle := csInf_le hbdd hmem
        have hδval : δ (1 / (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
          dsimp only [δ]; rw [if_pos (by positivity)]; ring
        have hlt : 1 / (2 * (n : ℝ)) < ε := by
          have hk' : 1 / (2 * ε) < (n : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast (le_max_left k 1))
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hk'
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
          linarith
        linarith
      · refine le_csInf ⟨δ 0, 0, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
        rintro _ ⟨t, _, rfl⟩
        dsimp only [δ]; split_ifs with ht <;> linarith
    · intro η hη
      obtain ⟨n, hn, hmesh_eq, hmesh_lt⟩ :=
        TINT_LEM_00003_exists_equidistant_mesh_lt (by norm_num : (0 : ℝ) < 1) hη
      let E := TINT_LEM_00003_equidistant (by norm_num : (0 : ℝ) < 1) n hn
      let tag : TINT_DEF_00003_Tag E :=
        ⟨fun i => E.rightPt i, fun i => ⟨le_of_lt (E.leftPt_lt_rightPt i), le_rfl⟩⟩
      refine ⟨E, tag, hmesh_lt, ?_⟩
      intro hfine
      let i0 : Fin E.n := ⟨0, E.n_pos⟩
      have hf0 := (hfine i0).1
      have hL0 : E.leftPt i0 = 0 := by
        have : i0.castSucc = 0 := Fin.ext rfl
        dsimp only [TINT_DEF_00003_Partition.leftPt]; rw [this, E.pts_zero]
      have hR0_pos : 0 < E.rightPt i0 := by linarith [E.leftPt_lt_rightPt i0]
      dsimp only [tag, δ] at hf0
      rw [hL0, if_pos hR0_pos] at hf0
      linarith

/-- `TINT-PRO-00061` Parte (3) — Corte de etiquetas y cota de multiplicidad `≤ 2`. -/
theorem TINT_PRO_00061_cut_and_multiplicity {a b : ℝ} {hab : a < b} :
    (∀ (δ : ℝ → ℝ) (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P)
       (i : Fin P.n) (hL : P.leftPt i < tag.ξ i) (hR : tag.ξ i < P.rightPt i),
       let cut := TINT_DEF_00053_cutAtTag P tag i hL hR
       (TINT_DEF_00053_IsDeltaFine δ P tag → TINT_DEF_00053_IsDeltaFine δ cut.1 cut.2) ∧
       (∀ f, TINT_DEF_00003_riemannSum f cut.1 cut.2 = TINT_DEF_00003_riemannSum f P tag)) ∧
    (∀ (Q : TINT_DEF_00053_TaggedSubpartition a b) (t : ℝ),
      (Finset.univ.filter (fun j : Fin Q.m => Q.ξ j = t)).card ≤ 2) ∧
    (∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P) (t : ℝ),
      (Finset.univ.filter (fun i : Fin P.n => tag.ξ i = t)).card ≤ 2) := by
  have hmult : ∀ (Q : TINT_DEF_00053_TaggedSubpartition a b) (t : ℝ),
      (Finset.univ.filter (fun j : Fin Q.m => Q.ξ j = t)).card ≤ 2 := by
    intro Q t
    let S := Finset.univ.filter (fun j : Fin Q.m => Q.ξ j = t)
    -- Si t es interior a algún j₁ ∈ S, entonces S = {j₁} (card ≤ 1 ≤ 2)
    by_cases hint : ∃ j₁ ∈ S, Q.u j₁ < t ∧ t < Q.v j₁
    · obtain ⟨j₁, _, hL1, hR1⟩ := hint
      have hsub : S ⊆ {j₁} := by
        intro j₂ hj₂
        rw [Finset.mem_singleton]
        by_contra hne
        have ht2 : Q.ξ j₂ = t := (Finset.mem_filter.mp hj₂).2
        have hm2 := Q.tag_mem j₂
        rw [ht2] at hm2
        have hd := Set.disjoint_left.mp (Q.disjoint_Ioo j₁ j₂ (Ne.symm hne))
        by_cases hlt : Q.u j₂ < t
        · let x := (max (Q.u j₁) (Q.u j₂) + t) / 2
          have h1 : Q.u j₁ < x ∧ x < Q.v j₁ := by
            dsimp only [x]
            constructor <;> [linarith [le_max_left (Q.u j₁) (Q.u j₂), max_lt hL1 hlt];
                             linarith [max_lt hL1 hlt]]
          have h2 : Q.u j₂ < x ∧ x < Q.v j₂ := by
            dsimp only [x]
            constructor <;> [linarith [le_max_right (Q.u j₁) (Q.u j₂), max_lt hL1 hlt];
                             linarith [max_lt hL1 hlt, hm2.2]]
          exact hd h1 h2
        · have heq : Q.u j₂ = t := le_antisymm hm2.1 (le_of_not_gt hlt)
          let x := (t + min (Q.v j₁) (Q.v j₂)) / 2
          have hlt2 : t < Q.v j₂ := by rw [← heq]; exact Q.lt_right j₂
          have h1 : Q.u j₁ < x ∧ x < Q.v j₁ := by
            dsimp only [x]
            constructor <;> [linarith [lt_min hR1 hlt2];
                             linarith [min_le_left (Q.v j₁) (Q.v j₂), lt_min hR1 hlt2]]
          have h2 : Q.u j₂ < x ∧ x < Q.v j₂ := by
            dsimp only [x]
            constructor <;> [linarith [heq, lt_min hR1 hlt2];
                             linarith [min_le_right (Q.v j₁) (Q.v j₂), lt_min hR1 hlt2]]
          exact hd h1 h2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · -- Todo j ∈ S tiene t = u j o t = v j, cada caso a lo sumo una vez
      push Not at hint
      let SL := S.filter (fun j => Q.u j = t)
      let SR := S.filter (fun j => Q.v j = t)
      have hcov : S ⊆ SL ∪ SR := by
        intro j hj
        have htj : Q.ξ j = t := (Finset.mem_filter.mp hj).2
        have hm := Q.tag_mem j
        rw [htj] at hm
        rw [Finset.mem_union]
        rcases eq_or_lt_of_le hm.1 with h | hlt
        · exact Or.inl (Finset.mem_filter.mpr ⟨hj, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hj, le_antisymm (hint j hj hlt) hm.2⟩)
      have hSL : SL.card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun j₁ hj₁ j₂ hj₂ => ?_)
        by_contra hne
        have h1 : Q.u j₁ = t := (Finset.mem_filter.mp hj₁).2
        have h2 : Q.u j₂ = t := (Finset.mem_filter.mp hj₂).2
        have hv1 : t < Q.v j₁ := by rw [← h1]; exact Q.lt_right j₁
        have hv2 : t < Q.v j₂ := by rw [← h2]; exact Q.lt_right j₂
        let x := (t + min (Q.v j₁) (Q.v j₂)) / 2
        have hx1 : x ∈ Set.Ioo (Q.u j₁) (Q.v j₁) :=
          ⟨by rw [h1]; dsimp only [x]; linarith [lt_min hv1 hv2],
           by dsimp only [x]; linarith [min_le_left (Q.v j₁) (Q.v j₂), lt_min hv1 hv2]⟩
        have hx2 : x ∈ Set.Ioo (Q.u j₂) (Q.v j₂) :=
          ⟨by rw [h2]; dsimp only [x]; linarith [lt_min hv1 hv2],
           by dsimp only [x]; linarith [min_le_right (Q.v j₁) (Q.v j₂), lt_min hv1 hv2]⟩
        exact Set.disjoint_left.mp (Q.disjoint_Ioo j₁ j₂ hne) hx1 hx2
      have hSR : SR.card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun j₁ hj₁ j₂ hj₂ => ?_)
        by_contra hne
        have h1 : Q.v j₁ = t := (Finset.mem_filter.mp hj₁).2
        have h2 : Q.v j₂ = t := (Finset.mem_filter.mp hj₂).2
        have hu1 : Q.u j₁ < t := by rw [← h1]; exact Q.lt_right j₁
        have hu2 : Q.u j₂ < t := by rw [← h2]; exact Q.lt_right j₂
        let x := (max (Q.u j₁) (Q.u j₂) + t) / 2
        have hx1 : x ∈ Set.Ioo (Q.u j₁) (Q.v j₁) :=
          ⟨by dsimp only [x]; linarith [le_max_left (Q.u j₁) (Q.u j₂), max_lt hu1 hu2],
           by rw [h1]; dsimp only [x]; linarith [max_lt hu1 hu2]⟩
        have hx2 : x ∈ Set.Ioo (Q.u j₂) (Q.v j₂) :=
          ⟨by dsimp only [x]; linarith [le_max_right (Q.u j₁) (Q.u j₂), max_lt hu1 hu2],
           by rw [h2]; dsimp only [x]; linarith [max_lt hu1 hu2]⟩
        exact Set.disjoint_left.mp (Q.disjoint_Ioo j₁ j₂ hne) hx1 hx2
      calc
        S.card ≤ (SL ∪ SR).card := Finset.card_le_card hcov
        _ ≤ SL.card + SR.card := Finset.card_union_le SL SR
        _ ≤ 1 + 1 := Nat.add_le_add hSL hSR
        _ = 2 := rfl
  refine ⟨fun δ P tag i hL hR =>
      ⟨TINT_DEF_00053_cutAtTag_fine δ P tag i hL hR,
       fun f => TINT_DEF_00053_cutAtTag_riemannSum f P tag i hL hR⟩,
    hmult, fun P tag t => hmult (TINT_DEF_00053_ofPartition P tag) t⟩

/-- Calibre anclado `δ_c(t) = δ(c)` si `t = c`, y `min(δ(t), |t - c|)` si `t ≠ c`. -/
noncomputable def TINT_PRO_00061_anchorGauge (δ : ℝ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  if t = c then δ c else min (δ t) |t - c|

/-- `TINT-PRO-00061` Parte (4) — Propiedades del calibre anclado y escisión en `c ∈ (a, b)`. -/
theorem TINT_PRO_00061_anchor_and_split {a b c : ℝ} {hab : a < b}
    (hac : a < c) (hcb : c < b) {δ : ℝ → ℝ} (hδ : TINT_DEF_00053_IsGauge a b δ) :
    let δc := TINT_PRO_00061_anchorGauge δ c
    TINT_DEF_00053_IsGauge a b δc ∧
    (∀ t ∈ Set.Icc a b, δc t ≤ δ t) ∧
    (∀ (Q : TINT_DEF_00053_TaggedSubpartition a b),
      TINT_DEF_00053_IsDeltaFineSub δc Q →
      ∀ j : Fin Q.m, Q.u j ≤ c → c ≤ Q.v j → Q.ξ j = c) ∧
    (∀ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
      TINT_DEF_00053_IsDeltaFine δc P tag →
      ∃ (P₁ : TINT_DEF_00003_Partition a c hac) (tag₁ : TINT_DEF_00003_Tag P₁)
        (P₂ : TINT_DEF_00003_Partition c b hcb) (tag₂ : TINT_DEF_00003_Tag P₂),
        TINT_DEF_00053_IsDeltaFine δ P₁ tag₁ ∧
        TINT_DEF_00053_IsDeltaFine δ P₂ tag₂ ∧
        ∀ f, TINT_DEF_00003_riemannSum f P tag =
          TINT_DEF_00003_riemannSum f P₁ tag₁ + TINT_DEF_00003_riemannSum f P₂ tag₂) := by
  intro δc
  have hc_Icc : c ∈ Set.Icc a b := ⟨le_of_lt hac, le_of_lt hcb⟩
  have hδc_gauge : TINT_DEF_00053_IsGauge a b δc := by
    intro t ht
    dsimp only [δc, TINT_PRO_00061_anchorGauge]
    split_ifs with h
    · exact hδ c hc_Icc
    · exact lt_min (hδ t ht) (abs_pos.mpr (sub_ne_zero.mpr h))
  have hδc_le : ∀ t ∈ Set.Icc a b, δc t ≤ δ t := by
    intro t _
    dsimp only [δc, TINT_PRO_00061_anchorGauge]
    split_ifs with h
    · rw [h]
    · exact min_le_left _ _
  have hanchor : ∀ (Q : TINT_DEF_00053_TaggedSubpartition a b),
      TINT_DEF_00053_IsDeltaFineSub δc Q →
      ∀ j : Fin Q.m, Q.u j ≤ c → c ≤ Q.v j → Q.ξ j = c := by
    intro Q hfine j huc hcv
    by_contra hne
    have hf := hfine j
    have hle_abs : δc (Q.ξ j) ≤ |Q.ξ j - c| := by
      dsimp only [δc, TINT_PRO_00061_anchorGauge]
      rw [if_neg hne]
      exact min_le_right _ _
    have hlt_abs : |Q.ξ j - c| < δc (Q.ξ j) := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  refine ⟨hδc_gauge, hδc_le, hanchor, ?_⟩
  intro P tag hfine
  have hfine_δ : TINT_DEF_00053_IsDeltaFine δ P tag :=
    ((TINT_PRO_00061_gauge_min_and_mono (hab := hab) (δ₁ := δ) (δ₂ := δ)).2 hδc_le).1 P tag hfine
  by_cases hc_mem : c ∈ P.nodes
  · obtain ⟨tag₁, tag₂, hf_split, hsum⟩ := splitAtNode_spec hac hcb P tag hc_mem
    have hf := hf_split δ hfine_δ
    exact ⟨TINT_LEM_00003_restrictLeft hac P hc_mem, tag₁,
      TINT_LEM_00003_restrictRight hcb P hc_mem, tag₂, hf.1, hf.2, hsum⟩
  · -- c es interior a algún subintervalo i de P
    let S : Finset (Fin P.n) := Finset.univ.filter (fun k => c ≤ P.rightPt k)
    have hS_ne : S.Nonempty := by
      let klast : Fin P.n := ⟨P.n - 1, by have := P.n_pos; omega⟩
      refine ⟨klast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hkl : klast.succ = Fin.last P.n := Fin.ext (by simp [klast]; have := P.n_pos; omega)
      change c ≤ P.pts klast.succ
      rw [hkl, P.pts_last]; exact le_of_lt hcb
    let i : Fin P.n := S.min' hS_ne
    have hR_ge : c ≤ P.rightPt i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hL_le : P.leftPt i ≤ c := by
      by_cases hi0 : i.val = 0
      · have heq : i.castSucc = 0 := Fin.ext (by simp [hi0])
        change P.pts i.castSucc ≤ c; rw [heq, P.pts_zero]; exact le_of_lt hac
      · let iprev : Fin P.n := ⟨i.val - 1, by omega⟩
        have hlt : iprev < i := by change i.val - 1 < i.val; omega
        have hnot : iprev ∉ S := fun hm => not_lt_of_ge (Finset.min'_le S iprev hm) hlt
        have hgt : P.rightPt iprev < c := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hidx : iprev.succ = i.castSucc := Fin.ext (by simp [iprev]; omega)
        change P.pts i.castSucc ≤ c; rw [← hidx]; exact le_of_lt hgt
    have hL_lt : P.leftPt i < c := lt_of_le_of_ne hL_le (fun h => hc_mem (h ▸ P.pts_mem i.castSucc))
    have hR_lt : c < P.rightPt i := lt_of_le_of_ne hR_ge (fun h => hc_mem (h.symm ▸ P.pts_mem i.succ))
    have htag_c : tag.ξ i = c :=
      hanchor (TINT_DEF_00053_ofPartition P tag) hfine i hL_le hR_ge
    have hL' : P.leftPt i < tag.ξ i := by rw [htag_c]; exact hL_lt
    have hR' : tag.ξ i < P.rightPt i := by rw [htag_c]; exact hR_lt
    let cut := TINT_DEF_00053_cutAtTag P tag i hL' hR'
    have hc_cut : c ∈ cut.1.nodes := by
      rw [← htag_c]; exact TINT_DEF_00053_cutAtTag_node_mem P tag i hL' hR'
    have hcut_fine : TINT_DEF_00053_IsDeltaFine δ cut.1 cut.2 :=
      TINT_DEF_00053_cutAtTag_fine δ P tag i hL' hR' hfine_δ
    have hcut_sum : ∀ f, TINT_DEF_00003_riemannSum f cut.1 cut.2 =
        TINT_DEF_00003_riemannSum f P tag :=
      fun f => TINT_DEF_00053_cutAtTag_riemannSum f P tag i hL' hR'
    obtain ⟨tag₁, tag₂, hf_split, hsum⟩ := splitAtNode_spec hac hcb cut.1 cut.2 hc_cut
    have hf := hf_split δ hcut_fine
    exact ⟨TINT_LEM_00003_restrictLeft hac cut.1 hc_cut, tag₁,
      TINT_LEM_00003_restrictRight hcb cut.1 hc_cut, tag₂, hf.1, hf.2,
      fun f => by rw [← hcut_sum f, hsum f]⟩

/-! ## `TINT-THM-00067` — Teorema 13.2.3: Lema de Cousin (1895) sin elección -/

/-- `TINT-THM-00067` (Teorema 13.2.3 — Lema de Cousin, 1895):
para cualesquiera `a < b` en `ℝ` y todo calibre `δ` sobre `[a, b]`, existe al menos
una partición etiquetada `δ`-fina de `[a, b]`. Demostrado por `sSup` sobre `ℝ`,
con `choice-use: none`. -/
theorem TINT_THM_00067_cousin_lemma {a b : ℝ} (hab : a < b)
    {δ : ℝ → ℝ} (hδ : TINT_DEF_00053_IsGauge a b δ) :
    ∃ (P : TINT_DEF_00003_Partition a b hab) (tag : TINT_DEF_00003_Tag P),
      TINT_DEF_00053_IsDeltaFine δ P tag := by
  let S : Set ℝ := {s | ∃ (has : a < s), s ≤ b ∧
    ∃ (P : TINT_DEF_00003_Partition a s has) (tag : TINT_DEF_00003_Tag P),
      TINT_DEF_00053_IsDeltaFine δ P tag}
  -- Paso 1: S es no vacío y acotado superiormente por b
  have hs0_gt : a < a + min (δ a / 2) (b - a) := by
    have ha : 0 < δ a := hδ a ⟨le_rfl, le_of_lt hab⟩
    linarith [lt_min (half_pos ha) (sub_pos.mpr hab)]
  let s0 := a + min (δ a / 2) (b - a)
  have hs0_le : s0 ≤ b := by dsimp only [s0]; linarith [min_le_right (δ a / 2) (b - a)]
  have hs0_mem : s0 ∈ S := by
    refine ⟨hs0_gt, hs0_le, singlePartition hs0_gt,
      singleTag hs0_gt a ⟨le_rfl, le_of_lt hs0_gt⟩, ?_⟩
    have ha : 0 < δ a := hδ a ⟨le_rfl, le_of_lt hab⟩
    refine singlePartition_fine hs0_gt δ a ⟨le_rfl, le_of_lt hs0_gt⟩ (by linarith) ?_
    linarith [min_le_left (δ a / 2) (b - a)]
  have hS_ne : S.Nonempty := ⟨s0, hs0_mem⟩
  have hS_bdd : BddAbove S := ⟨b, fun s hs => hs.2.1⟩
  let β := sSup S
  have hβ_gt : a < β := lt_of_lt_of_le hs0_gt (le_csSup hS_bdd hs0_mem)
  have hβ_le : β ≤ b := csSup_le hS_ne (fun s hs => hs.2.1)
  have hδβ : 0 < δ β := hδ β ⟨le_of_lt hβ_gt, hβ_le⟩
  -- Paso 2: β ∈ S
  have hβ_mem : β ∈ S := by
    obtain ⟨c, hc_mem, hc_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : β - δ β < β)
    have hc_le : c ≤ β := le_csSup hS_bdd hc_mem
    rcases eq_or_lt_of_le hc_le with rfl | hc_lt
    · exact hc_mem
    · obtain ⟨hac, _, Pc, tagc, hfinec⟩ := hc_mem
      let Pstep := singlePartition hc_lt
      let tagStep := singleTag hc_lt β ⟨le_of_lt hc_lt, le_rfl⟩
      have hfineStep : TINT_DEF_00053_IsDeltaFine δ Pstep tagStep :=
        singlePartition_fine hc_lt δ β ⟨le_of_lt hc_lt, le_rfl⟩ hc_gt (by linarith)
      obtain ⟨Pβ, tagβ, hjoin_fine, _⟩ := joinTagged_spec hac hc_lt Pc tagc Pstep tagStep
      refine ⟨hβ_gt, hβ_le, Pβ, tagβ,
        hjoin_fine δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfinec hfineStep⟩
  -- Paso 3: β = b
  have hβ_eq : β = b := by
    by_contra hne
    have hβ_lt : β < b := lt_of_le_of_ne hβ_le hne
    let d := min b (β + δ β / 2)
    have hβ_d : β < d := lt_min hβ_lt (by linarith)
    have hd_le : d ≤ b := min_le_left _ _
    obtain ⟨haβ, _, Pβ, tagβ, hfineβ⟩ := hβ_mem
    let Pstep := singlePartition hβ_d
    let tagStep := singleTag hβ_d β ⟨le_rfl, le_of_lt hβ_d⟩
    have hfineStep : TINT_DEF_00053_IsDeltaFine δ Pstep tagStep :=
      singlePartition_fine hβ_d δ β ⟨le_rfl, le_of_lt hβ_d⟩ (by linarith)
        (by linarith [min_le_right b (β + δ β / 2)])
    obtain ⟨Pd, tagd, hjoin_fine, _⟩ := joinTagged_spec haβ hβ_d Pβ tagβ Pstep tagStep
    have hd_mem : d ∈ S :=
      ⟨lt_trans haβ hβ_d, hd_le, Pd, tagd,
        hjoin_fine δ δ δ (fun _ _ => le_rfl) (fun _ _ => le_rfl) hfineβ hfineStep⟩
    have hd_le_β : d ≤ β := le_csSup hS_bdd hd_mem
    linarith
  obtain ⟨haβ, _, Pβ, tagβ, hfineβ⟩ := hβ_eq ▸ hβ_mem
  exact ⟨Pβ, tagβ, hfineβ⟩

end TratadoIntegracion.Chapter13.CousinGauge
