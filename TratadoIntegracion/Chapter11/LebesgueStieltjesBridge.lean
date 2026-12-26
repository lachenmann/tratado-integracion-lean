import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter7.ExtensionCompletion
import TratadoIntegracion.Chapter9.MonotoneDifferentiation
import TratadoIntegracion.Chapter10.BoundedVariationLebesgue
import TratadoIntegracion.Chapter10.CantorStaircase
import TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
import TratadoIntegracion.Chapter10.LebesgueFTC
import TratadoIntegracion.Chapter10.LebesgueDecompositionBV
import TratadoIntegracion.Chapter11.SignedMeasuresHahn
import TratadoIntegracion.Chapter11.JordanBanachComplex
import TratadoIntegracion.Chapter11.RadonNikodym

/-!
# Capítulo 11 (§11.6): Medidas de Lebesgue–Stieltjes, `BV([a, b])` y diccionario de la Parte III

Este módulo es el **único** puente de `Chapter11/` que importa `Chapter9/` y `Chapter10/`
(en estricto cumplimiento de `DQA-16`: los módulos abstractos de §§11.2–11.5 no dependen
de los Capítulos 9 ni 10). Además mantiene aislamiento fundacional completo (`DQA-18`:
cero elección plena y cero `DC`).

Contenido:
- `TINT-THM-00064` (Teorema 11.6.1):
  1. Correspondencia de Lebesgue–Stieltjes entre funciones `F : [a, b] → ℝ` monótonas
     continuas por la derecha en `[a, b)` y medidas positivas finitas de Borel `μ_F`
     sobre `([a, b], ℬ([a, b]))`; extensión a `F ∈ BV([a, b])` continua por la derecha
     como `ν_F := μ_{P_F} - μ_{N_F}` con `ν_F⁺ = μ_{P_F}`, `ν_F⁻ = μ_{N_F}`,
     `μ_{P_F} ⊥ μ_{N_F}`, `|ν_F| = μ_{T_F}` y `‖ν_F‖_TV = V_a^b(F)`.
  2. Diccionario exacto de la Parte III (para `F ∈ BV([a, b])` continua por la derecha
     con `F(a) = 0`):
     - (a) `F ∈ AC([a, b]) ↔ ν_F ≪ λ₁`, con `dν_F/dλ₁ = F'` `λ₁`-c.t.p.;
     - (b) `F` singular en `BV([a, b]) ↔ ν_F ⊥ λ₁`, y la escalera de Cantor–Lebesgue `c`
       induce una medida de probabilidad de Borel sin átomos `μ_c` con `μ_c(C) = 1` y `μ_c ⊥ λ₁`;
     - (c) la descomposición canónica `F = F_ac + F_s` del Teorema 10.6.2 coincide con
       `ν_F = ν_a + ν_s`, y para `λ₁`-c.t.p. `x ∈ (a, b)`:
       `lim_{r → 0⁺} ν_F(B(x, r)) / λ₁(B(x, r)) = F'(x) = (dν_a/dλ₁)(x)`.
-/

open Filter Topology
open scoped Classical
open TratadoIntegracion.Chapter2.Partitions
open TratadoIntegracion.Chapter3
open TratadoIntegracion.Chapter3.RiemannStieltjes
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter7.ExtensionCompletion
open TratadoIntegracion.Chapter9.MonotoneDifferentiation
open TratadoIntegracion.Chapter10.BoundedVariationLebesgue
open TratadoIntegracion.Chapter10.CantorStaircase
open TratadoIntegracion.Chapter10.AbsoluteContinuityBanachZarecki
open TratadoIntegracion.Chapter10.LebesgueFTC
open TratadoIntegracion.Chapter10.LebesgueDecompositionBV
open TratadoIntegracion.Chapter11.SignedMeasuresHahn
open TratadoIntegracion.Chapter11.JordanBanachComplex
open TratadoIntegracion.Chapter11.RadonNikodym

namespace TratadoIntegracion.Chapter11.LebesgueStieltjesBridge

open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal

/-! ### Infraestructura elemental: `σ`-álgebra de Borel sobre `[a, b]` y rejillas finitas -/

/-- Intervalo `(u, v]` visto como subconjunto de `[a, b]`. -/
def iocSub (a b u v : ℝ) : Set (Set.Icc a b) :=
  { x | u < x.1 ∧ x.1 ≤ v }

/-- El punto `{a}` visto como subconjunto de `[a, b]`. -/
def leftAtom (a b : ℝ) (hab : a < b) : Set (Set.Icc a b) :=
  { ⟨a, ⟨le_rfl, le_of_lt hab⟩⟩ }

/-- Sistema `π` generador `𝒫 := {∅, {a}} ∪ {(u, v] : a ≤ u < v ≤ b}`. -/
def stieltjesPiSystem (a b : ℝ) (hab : a < b) : Set (Set (Set.Icc a b)) :=
  {∅, leftAtom a b hab} ∪ { S | ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ S = iocSub a b u v }

/-- `σ`-álgebra de Borel restringida a `[a, b]`, definida como `σ(𝒫)`. -/
def borelSigmaIcc (a b : ℝ) (hab : a < b) : TINT_DEF_00017_SigmaAlgebra (Set.Icc a b) :=
  TINT_DEF_00017_generateSigmaAlgebra (stieltjesPiSystem a b hab)

/-- `𝒫` es un sistema `π`. -/
lemma stieltjesPiSystem_isPi (a b : ℝ) (hab : a < b) :
    TINT_DEF_00029_IsPiSystem (stieltjesPiSystem a b hab) := by
  rintro A B hA hB
  rcases hA with (rfl | rfl) | ⟨u1, v1, hu1, huv1, hv1, rfl⟩
  · exact Or.inl (Or.inl (by simp))
  · rcases hB with (rfl | rfl) | ⟨u2, v2, hu2, _, _, rfl⟩
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · refine Or.inl (Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ => ?_))
      have : x.1 = a := congrArg Subtype.val hx1
      linarith [hx2.1]
  · rcases hB with (rfl | rfl) | ⟨u2, v2, hu2, huv2, hv2, rfl⟩
    · exact Or.inl (Or.inl (by simp))
    · refine Or.inl (Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ => ?_))
      have : x.1 = a := congrArg Subtype.val hx2
      linarith [hx1.1]
    · by_cases hlt : max u1 u2 < min v1 v2
      · refine Or.inr ⟨max u1 u2, min v1 v2, le_trans hu1 (le_max_left _ _), hlt,
          le_trans (min_le_left _ _) hv1, ?_⟩
        ext x; simp only [Set.mem_inter_iff, iocSub, Set.mem_setOf_eq, max_lt_iff, le_min_iff]
        tauto
      · refine Or.inl (Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ => hlt ?_))
        have h1 : max u1 u2 < x.1 := max_lt hx1.1 hx2.1
        have h2 : x.1 ≤ min v1 v2 := le_min hx1.2 hx2.2
        linarith

/-- Toda imagen por `Subtype.val` de un conjunto en `ℬ([a, b])` está en `ℬ(ℝ)` y en `ℒ(ℝ)`. -/
lemma borelIcc_image_mem_borelR {a b : ℝ} (hab : a < b) {E : Set (Set.Icc a b)}
    (hE : E ∈ (borelSigmaIcc a b hab).sets) :
    (Subtype.val '' E) ∈ TINT_DEF_00019_borelSigmaR.sets := by
  let S_pull : TINT_DEF_00017_SigmaAlgebra (Set.Icc a b) := {
    sets := { A | (Subtype.val '' A) ∈ TINT_DEF_00019_borelSigmaR.sets }
    univ_mem := by
      have hIcc : Set.Icc a b ∈ TINT_DEF_00019_borelSigmaR.sets := by
        have hco : (Set.Icc a b)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr isClosed_Icc.isOpen_compl)
        simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hco
      have heq : Subtype.val '' (Set.univ : Set (Set.Icc a b)) = Set.Icc a b := by ext t; simp
      simpa [heq] using hIcc
    compl_mem := fun {A} hA => by
      have hIcc : Set.Icc a b ∈ TINT_DEF_00019_borelSigmaR.sets := by
        have hcl : IsClosed (Set.Icc a b) := isClosed_Icc
        have hco : (Set.Icc a b)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
          fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
        simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hco
      have heq : Subtype.val '' Aᶜ = Set.Icc a b \ (Subtype.val '' A) := by
        ext t; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨⟨x, hx⟩, hnx, rfl⟩
          exact ⟨hx, fun ⟨⟨y, _⟩, hy, hxy⟩ => hnx (by have : x = y := hxy.symm; subst this; exact hy)⟩
        · rintro ⟨ht, hnt⟩
          exact ⟨⟨t, ht⟩, fun hm => hnt ⟨⟨t, ht⟩, hm, rfl⟩, rfl⟩
      change Subtype.val '' Aᶜ ∈ TINT_DEF_00019_borelSigmaR.sets
      rw [heq]; exact TINT_DEF_00019_borelSigmaR.sdiff_mem hIcc hA
    iUnion_mem := fun A hA => by
      change Subtype.val '' (⋃ n, A n) ∈ TINT_DEF_00019_borelSigmaR.sets
      rw [Set.image_iUnion]; exact TINT_DEF_00019_borelSigmaR.iUnion_mem _ hA
  }
  refine hE S_pull fun B hB => ?_
  rcases hB with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
  · change Subtype.val '' (∅ : Set (Set.Icc a b)) ∈ TINT_DEF_00019_borelSigmaR.sets
    rw [Set.image_empty]
    simpa [Set.compl_univ] using TINT_DEF_00019_borelSigmaR.compl_mem TINT_DEF_00019_borelSigmaR.univ_mem
  · have heq : Subtype.val '' leftAtom a b hab = ({a} : Set ℝ) := by
      ext t; simp [leftAtom]
    change Subtype.val '' leftAtom a b hab ∈ TINT_DEF_00019_borelSigmaR.sets
    rw [heq]
    have hcl : IsClosed ({a} : Set ℝ) := isClosed_singleton
    have hco : ({a} : Set ℝ)ᶜ ∈ TINT_DEF_00019_borelSigmaR.sets :=
      fun _ hM => hM (Set.mem_setOf_eq.mpr hcl.isOpen_compl)
    simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem hco
  · have heq : Subtype.val '' iocSub a b u v = Set.Ioc u v := by
      ext t; simp only [Set.mem_image, iocSub, Set.mem_setOf_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro ht; exact ⟨⟨t, ⟨le_trans hu (le_of_lt ht.1), le_trans ht.2 hv⟩⟩, ht, rfl⟩
    change Subtype.val '' iocSub a b u v ∈ TINT_DEF_00019_borelSigmaR.sets
    rw [heq]
    have heq2 : Set.Ioc u v = ⋂ n : ℕ, Set.Ioo u (v + 1 / ((n : ℝ) + 1)) := by
      ext t; simp only [Set.mem_Ioc, Set.mem_iInter, Set.mem_Ioo]; constructor
      · rintro ⟨h1, h2⟩ n; exact ⟨h1, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      · intro hall; refine ⟨(hall 0).1, le_of_not_gt fun hgt => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - v))
        have hlt := (hall n).2
        have h1 : 1 / ((n : ℝ) + 1) < t - v := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < t - v)).mp hn]
        linarith
    rw [heq2]
    exact TINT_DEF_00019_borelSigmaR.iInter_mem _ fun n _ hM =>
      hM (Set.mem_setOf_eq.mpr isOpen_Ioo)

/-- Toda preimagen por `Subtype.val` de un abierto de `ℝ` pertenece a `ℬ([a, b])`. -/
lemma open_preimage_mem_borelIcc {a b : ℝ} (hab : a < b) {U : Set ℝ} (hU : IsOpen U) :
    (Subtype.val ⁻¹' U) ∈ (borelSigmaIcc a b hab).sets := by
  let M := borelSigmaIcc a b hab
  have hmem_pi : ∀ S ∈ stieltjesPiSystem a b hab, S ∈ M.sets := fun S hS _ hM => hM hS
  have hioc_mem : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → iocSub a b u v ∈ M.sets := fun u v hu huv hv => by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · convert M.empty_mem using 1; ext x; simp [iocSub]
    · exact hmem_pi _ (Or.inr ⟨u, v, hu, hlt, hv, rfl⟩)
  have hioo_mem : ∀ p q : ℝ, (Subtype.val ⁻¹' Set.Ioo p q) ∈ M.sets := fun p q => by
    let p' := max a p; let q' := min b q
    by_cases hlt : p' < q'
    · have hEq2 : Subtype.val ⁻¹' Set.Ioo p q =
          (if a ∈ Set.Ioo p q then leftAtom a b hab else ∅) ∪
          (if b ∈ Set.Ioo p q then iocSub a b p' b else
            ⋃ n : ℕ, iocSub a b p' (max p' (q' - 1 / ((n : ℝ) + 1)))) := by
        ext ⟨t, hta, htb⟩
        simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_union]
        constructor
        · rintro ⟨hpt, htq⟩
          by_cases hta_eq : t = a
          · left; rw [if_pos (by exact ⟨by rwa [← hta_eq], by rwa [← hta_eq]⟩)]; exact Subtype.ext hta_eq
          · right; have hpt' : p' < t := max_lt (lt_of_le_of_ne hta (Ne.symm hta_eq)) hpt
            split_ifs with hb_in
            · exact ⟨hpt', htb⟩
            · have htb_ne : t ≠ b := fun he => hb_in (he ▸ ⟨hpt, htq⟩)
              have htq' : t < q' := lt_min (lt_of_le_of_ne htb htb_ne) htq
              refine Set.mem_iUnion.mpr ?_
              obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q' - t))
              refine ⟨n, hpt', le_trans ?_ (le_max_right _ _)⟩
              have h1 : 1 / ((n : ℝ) + 1) < q' - t := by
                rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < q' - t)).mp hn]
              linarith
        · rintro (hleft | hright)
          · split_ifs at hleft with hia
            · have : t = a := congrArg Subtype.val hleft; subst this; exact hia
            · exact False.elim hleft
          · split_ifs at hright with hb_in
            · exact ⟨lt_of_le_of_lt (le_max_right a p) hright.1,
                     lt_of_le_of_lt hright.2 hb_in.2⟩
            · obtain ⟨n, h1, h2⟩ := Set.mem_iUnion.mp hright
              have hm : max p' (q' - 1 / ((n : ℝ) + 1)) < q' :=
                max_lt hlt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
              exact ⟨lt_of_le_of_lt (le_max_right a p) h1,
                     lt_of_lt_of_le (lt_of_le_of_lt h2 hm) (min_le_right b q)⟩
      rw [hEq2]
      refine M.union_mem (by split_ifs; exact hmem_pi _ (Or.inl (Or.inr rfl)); exact M.empty_mem) ?_
      split_ifs with hb_in
      · exact hioc_mem p' b (le_max_left _ _) (le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))) le_rfl
      · exact M.iUnion_mem _ fun n =>
          hioc_mem p' _ (le_max_left _ _) (le_max_left _ _)
            (le_trans (max_le (le_of_lt hlt) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])) (min_le_left _ _))
    · have hEq_small : Subtype.val ⁻¹' Set.Ioo p q = if a ∈ Set.Ioo p q then leftAtom a b hab else ∅ := by
        ext ⟨t, hta, htb⟩; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor
        · rintro ⟨hpt, htq⟩
          have hta_eq : t = a := by
            by_contra hne
            have h1 : p' < t := max_lt (lt_of_le_of_ne hta (Ne.symm hne)) hpt
            have h2 : t ≤ q' := le_min htb (le_of_lt htq)
            exact hlt (lt_of_lt_of_le h1 h2)
          subst hta_eq; rw [if_pos ⟨hpt, htq⟩]; rfl
        · intro h; split_ifs at h with hia
          · have : t = a := congrArg Subtype.val h; subst this; exact hia
          · exact False.elim h
      rw [hEq_small]; split_ifs
      · exact hmem_pi _ (Or.inl (Or.inr rfl))
      · exact M.empty_mem
  have hEq_rat : (Subtype.val ⁻¹' U : Set (Set.Icc a b)) =
      ⋃ (r : ℚ × ℚ), if (r.1 : ℝ) < r.2 ∧ Set.Ioo (r.1 : ℝ) r.2 ⊆ U then
        (Subtype.val ⁻¹' Set.Ioo (r.1 : ℝ) r.2 : Set (Set.Icc a b)) else ∅ := by
    ext ⟨t, hta, htb⟩; simp only [Set.mem_preimage, Set.mem_iUnion]; constructor
    · intro ht
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU t ht
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - δ < t by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
      refine ⟨(p, q), ?_⟩
      rw [if_pos ⟨by exact_mod_cast lt_trans hp2 hq1, fun y hy => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩]
      exact ⟨hp2, hq1⟩
    · rintro ⟨r, hr⟩; split_ifs at hr with hc
      · exact hc.2 hr
      · exact False.elim hr
  rw [hEq_rat]
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  have hEq_nat : (⋃ (r : ℚ × ℚ), if (r.1 : ℝ) < r.2 ∧ Set.Ioo (r.1 : ℝ) r.2 ⊆ U then
        (Subtype.val ⁻¹' Set.Ioo (r.1 : ℝ) r.2 : Set (Set.Icc a b)) else ∅) =
      ⋃ n : ℕ, if ((e n).1 : ℝ) < (e n).2 ∧ Set.Ioo ((e n).1 : ℝ) (e n).2 ⊆ U then
        (Subtype.val ⁻¹' Set.Ioo ((e n).1 : ℝ) (e n).2 : Set (Set.Icc a b)) else ∅ := by
    ext x; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨r, hr⟩; obtain ⟨n, rfl⟩ := he r; exact ⟨n, hr⟩
    · rintro ⟨n, hn⟩; exact ⟨e n, hn⟩
  rw [hEq_nat]
  exact M.iUnion_mem _ fun n => by split_ifs; exact hioo_mem _ _; exact M.empty_mem

/-- Preimagen por `Subtype.val` de cualquier boreliano de `ℝ` pertenece a `ℬ([a, b])`. -/
lemma borelR_preimage_mem_borelIcc {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE : E ∈ TINT_DEF_00019_borelSigmaR.sets) :
    (Subtype.val ⁻¹' E) ∈ (borelSigmaIcc a b hab).sets := by
  let S_img : TINT_DEF_00017_SigmaAlgebra ℝ := {
    sets := { B | (Subtype.val ⁻¹' B) ∈ (borelSigmaIcc a b hab).sets }
    univ_mem := (borelSigmaIcc a b hab).univ_mem
    compl_mem := fun {B} hB => (borelSigmaIcc a b hab).compl_mem hB
    iUnion_mem := fun B hB => by
      change Subtype.val ⁻¹' (⋃ n, B n) ∈ (borelSigmaIcc a b hab).sets
      rw [Set.preimage_iUnion]; exact (borelSigmaIcc a b hab).iUnion_mem _ hB
  }
  exact hE S_img fun U hU => open_preimage_mem_borelIcc hab (Set.mem_setOf_eq.mp hU)

/-- Medida de Lebesgue `λ₁` restringida a `([a, b], ℬ([a, b]))`. -/
noncomputable def lebesgueIcc (a b : ℝ) (hab : a < b) :
    TINT_DEF_00020_Measure (borelSigmaIcc a b hab) where
  toFun E := TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E)
  empty := by simp [TINT_DEF_00022_lebesgueMeasure1D.empty]
  iUnion_disjoint E hE hd := by
    rw [Set.image_iUnion]
    exact TINT_DEF_00022_lebesgueMeasure1D.iUnion_disjoint (fun n => Subtype.val '' E n)
      (fun n => borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (hE n)))
      (fun i j hij => Set.disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ =>
        Set.disjoint_left.mp (hd hij) hx (Subtype.ext (hxe.trans hye.symm) ▸ hy))

lemma lebesgueIcc_isFinite (a b : ℝ) (hab : a < b) :
    TINT_DEF_00020_IsFinite (lebesgueIcc a b hab) := by
  have heq : Subtype.val '' (Set.univ : Set (Set.Icc a b)) = Set.Icc a b := by
    ext t; simp
  change TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' Set.univ) < posInf
  rw [heq, lebesgue1D_Icc_eq_rn (le_of_lt hab), ofReal_of_nonneg (by linarith)]
  exact finite_lt_posInf _ _

lemma lebesgueIcc_leftAtom (a b : ℝ) (hab : a < b) :
    lebesgueIcc a b hab (leftAtom a b hab) = 0 := by
  have heq : Subtype.val '' leftAtom a b hab = Set.Icc a a := by
    ext t; simp [leftAtom, le_antisymm_iff]
  change TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' leftAtom a b hab) = 0
  rw [heq, lebesgue1D_Icc_eq_rn le_rfl, sub_self, ofReal_zero_rn]

lemma lebesgueIcc_ioc (a b u v : ℝ) (hab : a < b) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    lebesgueIcc a b hab (iocSub a b u v) = ofReal (v - u) := by
  have heq : Subtype.val '' iocSub a b u v = Set.Ioc u v := by
    ext t; simp only [Set.mem_image, iocSub, Set.mem_setOf_eq, Set.mem_Ioc]
    exact ⟨fun ⟨⟨_, _⟩, h, e⟩ => e ▸ h, fun h => ⟨⟨t, ⟨le_trans hu (le_of_lt h.1), le_trans h.2 hv⟩⟩, h, rfl⟩⟩
  change TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' iocSub a b u v) = ofReal (v - u)
  rw [heq]
  have hdisj : Disjoint ({u} : Set ℝ) (Set.Ioc u v) := Set.disjoint_left.mpr fun t ht1 ht2 => by
    have : t = u := ht1; linarith [ht2.1]
  have hu_eq : ({u} : Set ℝ) ∪ Set.Ioc u v = Set.Icc u v := by
    ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro (rfl | ⟨h1, h2⟩); exact ⟨le_rfl, huv⟩; exact ⟨le_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt; exact Or.inl rfl; exact Or.inr ⟨hlt, h2⟩
  have hsing : TINT_DEF_00022_lebesgueMeasure1D {u} = 0 := by
    have : ({u} : Set ℝ) = Set.Icc u u := by ext t; simp [le_antisymm_iff]
    rw [this, lebesgue1D_Icc_eq_rn le_rfl, sub_self, ofReal_zero_rn]
  have hsing_m : ({u} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    have : ({u} : Set ℝ) = Set.Icc u u := by ext t; simp [le_antisymm_iff]
    rw [this]; exact (lebesgueMeasure1D_Icc le_rfl).1
  have hioc_m : Set.Ioc u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    have : Set.Ioc u v = Set.Icc u v \ {u} := by ext t; simp [lt_iff_le_and_ne]
    rw [this]; exact TINT_DEF_00022_lebesgueSigma1D.sdiff_mem (lebesgueMeasure1D_Icc huv).1 hsing_m
  have hadd := TINT_PRO_00026_union_disjoint TINT_DEF_00022_lebesgueMeasure1D hsing_m hioc_m hdisj
  rw [hu_eq, hsing, zero_add, lebesgue1D_Icc_eq_rn huv] at hadd
  exact hadd.symm

/-! ### Álgebra elemental de uniones finitas de `𝒫` y construcción de `μ_F` -/

/-- Función monótona en `[a, b]` y continua por la derecha en `[a, b)`. -/
def IsStieltjesGenerator (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  MonotoneOn F (Set.Icc a b) ∧
    ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))

/-- Extensión de `μ₀` sobre una rejilla finita `L : List ℝ` ordenada estrictamente en `[a, b]`. -/
def gridCells (a b : ℝ) : List ℝ → List (ℝ × ℝ)
  | x :: y :: rest => (x, y) :: gridCells a b (y :: rest)
  | _ => []

lemma gridCells_mem_bounds {a b : ℝ} {L : List ℝ} (hL : L.Pairwise (· < ·))
    (hb : ∀ x ∈ L, x ∈ Set.Icc a b) {p : ℝ × ℝ} (hp : p ∈ gridCells a b L) :
    a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
  induction L with
  | nil => cases hp
  | cons x rest ih =>
    cases rest with
    | nil => cases hp
    | cons y tail =>
      simp only [gridCells, List.mem_cons] at hp
      have hpw := List.pairwise_cons.mp hL
      rcases hp with rfl | hp'
      · exact ⟨(hb x (by simp)).1, hpw.1 y (by simp), (hb y (by simp)).2⟩
      · exact ih hpw.2 (fun z hz => hb z (by simp [hz])) hp'

lemma gridCells_disjoint {a b : ℝ} {L : List ℝ} (hL : L.Pairwise (· < ·)) :
    (gridCells a b L).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    cases rest with
    | nil => exact List.Pairwise.nil
    | cons y tail =>
      have hpw := List.pairwise_cons.mp hL
      simp only [gridCells]
      refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih hpw.2⟩
      left
      have hqy : y ≤ q.1 := by
        clear ih
        have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
            q ∈ gridCells a b (h :: M) → h ≤ q.1 := by
          intro h M; induction M generalizing h with
          | nil => intro _ hmem; cases hmem
          | cons w ts iht =>
            intro hpw' hmem
            simp only [gridCells, List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact le_rfl
            · exact le_trans (le_of_lt ((List.pairwise_cons.mp hpw').1 w (by simp)))
                (iht w (List.pairwise_cons.mp hpw').2 hmem')
        exact hge y tail hpw.2 hq
      exact hqy

/-- Conjunto representado por `hasA` y un subconjunto de celdas de una rejilla ordenada. -/
def setOfCells (a b : ℝ) (hab : a < b) (hasA : Bool) (cells : List (ℝ × ℝ)) : Set (Set.Icc a b) :=
  (if hasA then leftAtom a b hab else ∅) ∪ ⋃ p ∈ cells, iocSub a b p.1 p.2

/-- Álgebra elemental `𝒜` de uniones finitas disjuntas de elementos de `𝒫`. -/
def stieltjesAlgebra (a b : ℝ) (hab : a < b) : TINT_DEF_00017_SetAlgebra (Set.Icc a b) where
  sets := { S | ∃ (T : Finset ℝ), a ∈ T ∧ b ∈ T ∧ (∀ t ∈ T, t ∈ Set.Icc a b) ∧
    ∃ (hasA : Bool) (cells : List (ℝ × ℝ)),
      (∀ p ∈ cells, p ∈ gridCells a b (T.sort (· ≤ ·))) ∧
      S = setOfCells a b hab hasA cells }
  univ_mem := ⟨{a, b}, by simp, by simp, fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨le_rfl, le_of_lt hab⟩
    · rw [Finset.mem_singleton.mp ht']; exact ⟨le_of_lt hab, le_rfl⟩,
    true, [(a, b)], fun p hp => by
      have hsort : ({a, b} : Finset ℝ).sort (· ≤ ·) = [a, b] := by
        have hpw := (Finset.sortedLT_sort ({a, b} : Finset ℝ)).pairwise
        have hm1 : a ∈ ({a, b} : Finset ℝ).sort (· ≤ ·) := (Finset.mem_sort _).mpr (by simp)
        have hm2 : b ∈ ({a, b} : Finset ℝ).sort (· ≤ ·) := (Finset.mem_sort _).mpr (by simp)
        have hcard : (({a, b} : Finset ℝ).sort (· ≤ ·)).length = 2 := by
          rw [Finset.length_sort, Finset.card_pair (ne_of_lt hab)]
        cases hL : ({a, b} : Finset ℝ).sort (· ≤ ·) with
        | nil => simp [hL] at hcard
        | cons x rest =>
          cases rest with
          | nil => simp [hL] at hcard
          | cons y tail =>
            cases tail with
            | cons _ _ => simp [hL] at hcard
            | nil =>
              rw [hL] at hpw hm1 hm2
              have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (by simp)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
              rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> [linarith; rfl; linarith; linarith]
      rw [hsort]; simp [gridCells] at hp ⊢; exact hp, by
      ext ⟨t, hta, htb⟩
      simp only [Set.mem_univ, setOfCells, ↓reduceIte, Set.mem_union, leftAtom, Set.mem_singleton_iff,
        List.mem_singleton, Set.iUnion_iUnion_eq_left, iocSub, Set.mem_setOf_eq, true_iff]
      rcases eq_or_lt_of_le hta with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, htb⟩⟩
  compl_mem := fun {S} ⟨T, haT, hbT, hTI, hasA, cells, hsub, hSeq⟩ => by
    let G := gridCells a b (T.sort (· ≤ ·))
    let ccells := G.filter (fun p => p ∉ cells)
    refine ⟨T, haT, hbT, hTI, !hasA, ccells, fun p hp => (List.mem_filter.mp hp).1, ?_⟩
    have hcov : ∀ t : ℝ, a < t → t ≤ b → ∃! p ∈ G, p.1 < t ∧ t ≤ p.2 := by
      intro t hta htb
      have hpw_lt : (T.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort T).pairwise
      have hhead : ∃ tail, T.sort (· ≤ ·) = a :: tail := by
        cases hL : T.sort (· ≤ ·) with
        | nil =>
          have := (Finset.mem_sort (· ≤ ·)).mpr haT; simp [hL] at this
        | cons x xs =>
          refine ⟨xs, ?_⟩
          have hxa : x ≤ a := by
            have ha_mem : a ∈ x :: xs := hL ▸ (Finset.mem_sort (· ≤ ·)).mpr haT
            rcases List.mem_cons.mp ha_mem with rfl | hmem
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp (hL ▸ hpw_lt)).1 a hmem)
          have hax : a ≤ x := (hTI x ((Finset.mem_sort (· ≤ ·)).mp (hL ▸ List.mem_cons_self))).1
          rw [le_antisymm hxa hax]
      have hlast_ge : b ∈ T.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hbT
      have hex : ∃ p ∈ G, p.1 < t ∧ t ≤ p.2 := by
        have hstep : ∀ (L : List ℝ), L.Pairwise (· < ·) →
            ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
            ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
          intro L; induction L with
          | nil => intro _ x hx; cases hx
          | cons u rest ih =>
            cases rest with
            | nil =>
              intro _ x hx hxt y hy hty
              simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
            | cons v tail =>
              intro hpw' x hx hxt y hy hty
              have hpw_c := List.pairwise_cons.mp hpw'
              by_cases htv : t ≤ v
              · by_cases hut : u < t
                · exact ⟨(u, v), by simp [gridCells], hut, htv⟩
                · exfalso
                  have hxu : x ∈ u :: v :: tail := hx
                  rcases List.mem_cons.mp hxu with rfl | hxu'
                  · exact hut hxt
                  · linarith [hpw_c.1 x hxu']
              · push Not at htv
                have hyv : y ∈ v :: tail := by
                  rcases List.mem_cons.mp hy with rfl | h
                  · exfalso; linarith [hpw_c.1 v (by simp)]
                  · exact h
                obtain ⟨p, hp, hpt, htp⟩ := ih hpw_c.2 v (by simp) htv y hyv hty
                exact ⟨p, by simp [gridCells, hp], hpt, htp⟩
        exact hstep (T.sort (· ≤ ·)) hpw_lt a ((Finset.mem_sort (· ≤ ·)).mpr haT) hta b hlast_ge htb
      obtain ⟨p, hp, hpt, htp⟩ := hex
      refine ⟨p, ⟨hp, hpt, htp⟩, fun q ⟨hq, hqt, htq⟩ => ?_⟩
      by_contra hne
      have hdisj : p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
        have hsym : (∀ a₁ b₁, (fun r s : ℝ × ℝ => r.2 ≤ s.1 ∨ s.2 ≤ r.1) a₁ b₁ → (fun r s : ℝ × ℝ => r.2 ≤ s.1 ∨ s.2 ≤ r.1) b₁ a₁) :=
          fun _ _ h => h.symm
        have haux : ∀ (L : List (ℝ × ℝ)), L.Pairwise (fun r s => r.2 ≤ s.1 ∨ s.2 ≤ r.1) →
            p ∈ L → q ∈ L → p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
          intro L hL; induction hL with
          | nil => intro h1; cases h1
          | cons hr _ ih =>
            intro h1 h2 hne
            rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
            · exact absurd rfl hne
            · exact hr _ h2'
            · exact hsym _ _ (hr _ h1')
            · exact ih h1' h2' hne
        exact haux G (gridCells_disjoint hpw_lt) hp hq (Ne.symm hne)
      rcases hdisj with h1 | h2 <;> linarith
    ext ⟨t, hta, htb⟩; rw [hSeq]; simp only [setOfCells, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion]
    by_cases hta_eq : t = a
    · simp only [hta_eq]
      have hna : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p ∈ G) →
          ¬ ∃ p ∈ L, (⟨a, ⟨le_rfl, le_of_lt hab⟩⟩ : Set.Icc a b) ∈ iocSub a b p.1 p.2 := by
        intro L hL ⟨p, hp, hpa⟩
        have hb' := gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
          (fun z hz => hTI z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hL p hp)
        linarith [hpa.1]
      cases hasA <;> simp [leftAtom, hna cells hsub, hna ccells (fun p hp => (List.mem_filter.mp hp).1)]
    · have htgt : a < t := lt_of_le_of_ne hta (Ne.symm hta_eq)
      obtain ⟨p, ⟨hpG, hpt, htp⟩, huniq⟩ := hcov t htgt htb
      have hnotA : (⟨t, hta, htb⟩ : Set.Icc a b) ∉ leftAtom a b hab := fun h =>
        hta_eq (congrArg Subtype.val h)
      have hmem_iff : ∀ L : List (ℝ × ℝ), (∀ q ∈ L, q ∈ G) →
          ((∃ q, ∃ _ : q ∈ L, (⟨t, hta, htb⟩ : Set.Icc a b) ∈ iocSub a b q.1 q.2) ↔ p ∈ L) := by
        intro L hL; constructor
        · rintro ⟨q, hq, hqt, htq⟩; rwa [← huniq q ⟨hL q hq, hqt, htq⟩]
        · intro hpL; exact ⟨p, hpL, hpt, htp⟩
      have h1 : (⟨t, hta, htb⟩ : Set.Icc a b) ∈ (if !hasA then leftAtom a b hab else ∅) ↔ False := by
        split_ifs <;> simp [hnotA]
      have h2 : (⟨t, hta, htb⟩ : Set.Icc a b) ∈ (if hasA then leftAtom a b hab else ∅) ↔ False := by
        split_ifs <;> simp [hnotA]
      rw [h1, h2, false_or, false_or, hmem_iff ccells (fun q hq => (List.mem_filter.mp hq).1)]
      rw [hmem_iff cells hsub]
      constructor
      · intro hnc
        exact List.mem_filter.mpr ⟨hpG, by simpa using hnc⟩
      · intro hcc hp_in
        exact (show p ∉ cells by simpa [ccells] using (List.mem_filter.mp hcc).2) hp_in
  union_mem := fun {S1 S2} ⟨T1, ha1, hb1, hTI1, hA1, c1, hs1, hS1⟩ ⟨T2, ha2, hb2, hTI2, hA2, c2, hs2, hS2⟩ => by
    let T := T1 ∪ T2
    let G := gridCells a b (T.sort (· ≤ ·))
    let keep : List (ℝ × ℝ) := G.filter (fun p =>
      (∃ q ∈ c1, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (∃ q ∈ c2, q.1 ≤ p.1 ∧ p.2 ≤ q.2))
    refine ⟨T, Finset.mem_union_left _ ha1, Finset.mem_union_left _ hb1,
      fun t ht => (Finset.mem_union.mp ht).elim (hTI1 t) (hTI2 t),
      hA1 || hA2, keep, fun p hp => (List.mem_filter.mp hp).1, ?_⟩
    -- Every cell of `G` either lies inside a cell `q ∈ c_i` or is disjoint from `q`
    have hcell_dich : ∀ (Ti : Finset ℝ), Ti ⊆ T → ∀ q ∈ gridCells a b (Ti.sort (· ≤ ·)),
        ∀ p ∈ G, (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
      intro Ti hsub q hq p hp
      have hq_in : q.1 ∈ T ∧ q.2 ∈ T := by
        have hmem_pair : ∀ L : List ℝ, ∀ r ∈ gridCells a b L, r.1 ∈ L ∧ r.2 ∈ L := by
          intro L; induction L with
          | nil => intro _ hr; cases hr
          | cons x rest ih => cases rest with
            | nil => intro _ hr; cases hr
            | cons y tail => intro r hr; simp only [gridCells, List.mem_cons] at hr
                             rcases hr with rfl | hr'; exact ⟨by simp, by simp⟩
                             exact ⟨List.mem_cons_of_mem _ (ih r hr').1, List.mem_cons_of_mem _ (ih r hr').2⟩
        have h12 := hmem_pair _ q hq
        exact ⟨hsub ((Finset.mem_sort (· ≤ ·)).mp h12.1), hsub ((Finset.mem_sort (· ≤ ·)).mp h12.2)⟩
      have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
        have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L,
            ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
          intro L; induction L with
          | nil => intro _ _ hr; cases hr
          | cons x rest ih => cases rest with
            | nil => intro _ _ hr; cases hr
            | cons y tail =>
              intro hpw r hr z hz
              have hpw_c := List.pairwise_cons.mp hpw
              simp only [gridCells, List.mem_cons] at hr
              rcases hr with rfl | hr'
              · rcases List.mem_cons.mp hz with rfl | hz'
                · exact Or.inl le_rfl
                · rcases List.mem_cons.mp hz' with rfl | hz''
                  · exact Or.inr le_rfl
                  · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
              · rcases List.mem_cons.mp hz with rfl | hz'
                · left
                  have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                      r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                    intro h M; induction M generalizing h with
                    | nil => intro _ hm; cases hm
                    | cons w ts iht =>
                      intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                      rcases hm with rfl | hm'; exact le_rfl
                      exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                        (iht w (List.pairwise_cons.mp hp').2 hm')
                  exact le_trans (le_of_lt (hpw_c.1 y (by simp))) (hge y tail hpw_c.2 hr')
                · exact ih hpw_c.2 r hr' z hz'
        intro z hz; exact hstep _ ((Finset.sortedLT_sort T).pairwise) p hp z ((Finset.mem_sort (· ≤ ·)).mpr hz)
      have hp_lt := (gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
        (fun z hz => (Finset.mem_union.mp ((Finset.mem_sort (· ≤ ·)).mp hz)).elim (hTI1 z) (hTI2 z)) hp).2.1
      rcases hno_mid q.1 hq_in.1 with h1 | h1
      · rcases hno_mid q.2 hq_in.2 with h2 | h2
        · right; right; exact h2
        · left; exact ⟨h1, h2⟩
      · right; left; exact h1
    have hcov : ∀ t : ℝ, a < t → t ≤ b → ∃ p ∈ G, p.1 < t ∧ t ≤ p.2 := by
      intro t hta htb
      have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
          ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
        intro L; induction L with
        | nil => intro _ _ hx; cases hx
        | cons u rest ih => cases rest with
          | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
          | cons v tail =>
            intro hpw x hx hxt y hy hty
            have hpw_c := List.pairwise_cons.mp hpw
            by_cases htv : t ≤ v
            · by_cases hut : u < t
              · exact ⟨(u, v), by simp [gridCells], hut, htv⟩
              · exfalso; rcases List.mem_cons.mp hx with rfl | hx'
                · exact hut hxt
                · linarith [hpw_c.1 x hx']
            · push Not at htv
              have hyv : y ∈ v :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 v (by simp)) htv)); exact h
              obtain ⟨p, hp, hpt, htp⟩ := ih hpw_c.2 v (by simp) htv y hyv hty
              exact ⟨p, by simp [gridCells, hp], hpt, htp⟩
      exact hstep _ ((Finset.sortedLT_sort T).pairwise)
        a ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ ha1)) hta
        b ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hb1)) htb
    ext ⟨t, hta, htb⟩; rw [hS1, hS2]
    simp only [setOfCells, Set.mem_union, Set.mem_iUnion]
    by_cases hta_eq : t = a
    · simp only [hta_eq]
      have hna : ∀ (L : List (ℝ × ℝ)), (∀ q ∈ L, a ≤ q.1) →
          ¬ ∃ q ∈ L, (⟨a, ⟨le_rfl, le_of_lt hab⟩⟩ : Set.Icc a b) ∈ iocSub a b q.1 q.2 := by
        intro L hL ⟨q, hq, hqa⟩; linarith [hL q hq, hqa.1]
      have h1 := hna c1 fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T1).pairwise)
        (fun z hz => hTI1 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs1 q hq)).1
      have h2 := hna c2 fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T2).pairwise)
        (fun z hz => hTI2 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs2 q hq)).1
      have hk := hna keep fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
        (fun z hz => (Finset.mem_union.mp ((Finset.mem_sort (· ≤ ·)).mp hz)).elim (hTI1 z) (hTI2 z))
        (List.mem_filter.mp hq).1).1
      cases hA1 <;> cases hA2 <;> simp [leftAtom, h1, h2, hk]
    · have htgt : a < t := lt_of_le_of_ne hta (Ne.symm hta_eq)
      have hnotA : (⟨t, hta, htb⟩ : Set.Icc a b) ∉ leftAtom a b hab := fun h =>
        hta_eq (congrArg Subtype.val h)
      have ha_f : ∀ fl : Bool, (⟨t, hta, htb⟩ : Set.Icc a b) ∈ (if fl then leftAtom a b hab else ∅) ↔ False :=
        fun fl => by cases fl <;> simp [hnotA]
      simp only [ha_f, false_or]
      constructor
      · rintro (⟨q, hq, hqt, htq⟩ | ⟨q, hq, hqt, htq⟩)
        · obtain ⟨p, hpG, hpt, htp⟩ := hcov t htgt htb
          rcases hcell_dich T1 Finset.subset_union_left q (hs1 q hq) p hpG with hin | (hd | hd)
          · exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr (Or.inl ⟨q, hq, hin⟩)⟩, hpt, htp⟩
          · linarith
          · linarith
        · obtain ⟨p, hpG, hpt, htp⟩ := hcov t htgt htb
          rcases hcell_dich T2 Finset.subset_union_right q (hs2 q hq) p hpG with hin | (hd | hd)
          · exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr (Or.inr ⟨q, hq, hin⟩)⟩, hpt, htp⟩
          · linarith
          · linarith
      · rintro ⟨p, hpK, hpt, htp⟩
        rcases decide_eq_true_eq.mp (List.mem_filter.mp hpK).2 with ⟨q, hq, h1, h2⟩ | ⟨q, hq, h1, h2⟩
        · exact Or.inl ⟨q, hq, lt_of_le_of_lt h1 hpt, le_trans htp h2⟩
        · exact Or.inr ⟨q, hq, lt_of_le_of_lt h1 hpt, le_trans htp h2⟩

/-- `σ(𝒜) = ℬ([a, b])`. -/
lemma generateSigma_stieltjesAlgebra_eq (a b : ℝ) (hab : a < b) :
    TINT_DEF_00017_generateSigmaAlgebra (stieltjesAlgebra a b hab).sets = borelSigmaIcc a b hab := by
  apply TINT_DEF_00017_SigmaAlgebra.ext; ext E; constructor
  · intro hE
    refine hE (borelSigmaIcc a b hab) fun S ⟨T, _, _, hTI, hasA, cells, hs, hSeq⟩ => ?_
    rw [hSeq]
    refine (borelSigmaIcc a b hab).union_mem
      (by cases hasA
          · exact (borelSigmaIcc a b hab).empty_mem
          · exact fun _ hM => hM (Or.inl (Or.inr rfl))) ?_
    clear hSeq
    induction cells with
    | nil => simpa using (borelSigmaIcc a b hab).compl_mem (borelSigmaIcc a b hab).univ_mem
    | cons p ps ih =>
      have heq : (⋃ q ∈ p :: ps, iocSub a b q.1 q.2) = iocSub a b p.1 p.2 ∪ ⋃ q ∈ ps, iocSub a b q.1 q.2 := by
        ext x; simp
      rw [heq]
      have hb' := gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
        (fun z hz => hTI z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs p (by simp))
      exact (borelSigmaIcc a b hab).union_mem
        (fun _ hM => hM (Or.inr ⟨p.1, p.2, hb'.1, hb'.2.1, hb'.2.2, rfl⟩))
        (ih fun q hq => hs q (List.mem_cons_of_mem _ hq))
  · intro hE
    refine hE (TINT_DEF_00017_generateSigmaAlgebra (stieltjesAlgebra a b hab).sets) fun B hB _ hM => hM ?_
    rcases hB with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
    · simpa using (stieltjesAlgebra a b hab).compl_mem (stieltjesAlgebra a b hab).univ_mem
    · exact ⟨{a, b}, by simp, by simp, (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨le_rfl, le_of_lt hab⟩
        · exact ⟨le_of_lt hab, le_rfl⟩),
        true, [], (fun _ hp => nomatch hp), by simp [setOfCells]⟩
    · let T : Finset ℝ := {a, u, v, b}
      have haT : a ∈ T := by simp [T]
      have hbT : b ∈ T := by simp [T]
      have huT : u ∈ T := by simp [T]
      have hvT : v ∈ T := by simp [T]
      have hTI : ∀ t ∈ T, t ∈ Set.Icc a b := fun t ht => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨le_rfl, le_of_lt hab⟩
        · exact ⟨hu, le_trans (le_of_lt huv) hv⟩
        · exact ⟨le_trans hu (le_of_lt huv), hv⟩
        · exact ⟨le_of_lt hab, le_rfl⟩
      let G := gridCells a b (T.sort (· ≤ ·))
      let keep := G.filter (fun p => u ≤ p.1 ∧ p.2 ≤ v)
      refine ⟨T, haT, hbT, hTI, false, keep, fun p hp => (List.mem_filter.mp hp).1, ?_⟩
      -- Every `(u, v]` is the union of the sub-cells of `T = {a, u, v, b}` inside it
      ext ⟨t, hta, htb⟩; simp only [setOfCells, Bool.false_eq_true, ↓reduceIte, Set.empty_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hut, htv⟩
        have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
            ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
          intro L; induction L with
          | nil => intro _ _ hx; cases hx
          | cons p1 rest ih => cases rest with
            | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
            | cons p2 tail =>
              intro hpw x hx hxt y hy hty
              have hpw_c := List.pairwise_cons.mp hpw
              by_cases htp2 : t ≤ p2
              · by_cases hp1t : p1 < t
                · exact ⟨(p1, p2), by simp [gridCells], hp1t, htp2⟩
                · exfalso; rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hp1t hxt
                  · linarith [hpw_c.1 x hx']
              · push Not at htp2
                have hyp2 : y ∈ p2 :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 p2 (by simp)) htp2)); exact h
                obtain ⟨q, hq, hqt, htq⟩ := ih hpw_c.2 p2 (by simp) htp2 y hyp2 hty
                exact ⟨q, by simp [gridCells, hq], hqt, htq⟩
        obtain ⟨p, hpG, hpt, htp⟩ := hstep _ ((Finset.sortedLT_sort T).pairwise)
          u ((Finset.mem_sort (· ≤ ·)).mpr huT) hut
          v ((Finset.mem_sort (· ≤ ·)).mpr hvT) htv
        have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
          have hstep2 : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
            intro L; induction L with
            | nil => intro _ _ hr; cases hr
            | cons x rest ih => cases rest with
              | nil => intro _ _ hr; cases hr
              | cons y tail =>
                intro hpw r hr z hz
                have hpw_c := List.pairwise_cons.mp hpw
                simp only [gridCells, List.mem_cons] at hr
                rcases hr with rfl | hr'
                · rcases List.mem_cons.mp hz with rfl | hz'
                  · exact Or.inl le_rfl
                  · rcases List.mem_cons.mp hz' with rfl | hz''
                    · exact Or.inr le_rfl
                    · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
                · rcases List.mem_cons.mp hz with rfl | hz'
                  · left
                    have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                        r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                      intro h M; induction M generalizing h with
                      | nil => intro _ hm; cases hm
                      | cons w ts iht =>
                        intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                        rcases hm with rfl | hm'; exact le_rfl
                        exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                          (iht w (List.pairwise_cons.mp hp').2 hm')
                    exact le_trans (le_of_lt (hpw_c.1 y (by simp))) (hge y tail hpw_c.2 hr')
                  · exact ih hpw_c.2 r hr' z hz'
          intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T).pairwise) p hpG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
        have hup : u ≤ p.1 := (hno_mid u huT).resolve_right (by linarith)
        have hpv : p.2 ≤ v := (hno_mid v hvT).resolve_left (by linarith)
        exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr ⟨hup, hpv⟩⟩, hpt, htp⟩
      · rintro ⟨p, hpK, hpt, htp⟩
        have ⟨hup, hpv⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hpK).2
        exact ⟨lt_of_le_of_lt hup hpt, le_trans htp hpv⟩

/-- Telescópica: `∑_{p ∈ gridCells L} (F p.2 - F p.1) = F last - F head`. -/
private lemma sum_gridCells_telescope {a b : ℝ} (F : ℝ → ℝ) :
    ∀ (x : ℝ) (xs : List ℝ),
      ((gridCells a b (x :: xs)).map (fun p => F p.2 - F p.1)).sum =
        F ((x :: xs).getLast (List.cons_ne_nil x xs)) - F x := by
  intro x xs; induction xs generalizing x with
  | nil => simp [gridCells]
  | cons y tail ih =>
    simp only [gridCells, List.map_cons, List.sum_cons, List.getLast_cons (List.cons_ne_nil y tail)]
    rw [ih y]; ring

/-- Suma de incrementos `F(p.2) - F(p.1)` sobre una lista de intervalos. -/
def cellSum (F : ℝ → ℝ) (cells : List (ℝ × ℝ)) : ℝ :=
  (cells.map fun p => F p.2 - F p.1).sum

/-- Premedida `μ₀` sobre `stieltjesAlgebra` inducida por `F` monótona continua por la derecha. -/
noncomputable def stieltjesPreMeasureVal {a b : ℝ} (hab : a < b) (F : ℝ → ℝ)
    (S : Set (Set.Icc a b)) : TINT_DEF_00015_NNExtReal :=
  if h : ∃ (T : Finset ℝ), a ∈ T ∧ b ∈ T ∧ (∀ t ∈ T, t ∈ Set.Icc a b) ∧
      ∃ (hasA : Bool) (cells : List (ℝ × ℝ)),
        (∀ p ∈ cells, p ∈ gridCells a b (T.sort (· ≤ ·))) ∧
        S = setOfCells a b hab hasA cells
  then
    let cells := (h.choose_spec.2.2.2.choose_spec.choose).dedup
    ofReal (cellSum F cells)
  else 0

/-- Buena definición: la suma `cellSum F cells` no depende de la rejilla ni de la lista
sin duplicados elegida para representar `S`. -/
private lemma cellSum_congr_set {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    {T1 T2 : Finset ℝ} (_ : a ∈ T1) (_ : b ∈ T1) (hTI1 : ∀ t ∈ T1, t ∈ Set.Icc a b)
    (_ : a ∈ T2) (_ : b ∈ T2) (hTI2 : ∀ t ∈ T2, t ∈ Set.Icc a b)
    {hA1 hA2 : Bool} {c1 c2 : List (ℝ × ℝ)}
    (hs1 : ∀ p ∈ c1, p ∈ gridCells a b (T1.sort (· ≤ ·)))
    (hs2 : ∀ p ∈ c2, p ∈ gridCells a b (T2.sort (· ≤ ·)))
    (hd1 : c1.Nodup) (hd2 : c2.Nodup)
    (heq : setOfCells a b hab hA1 c1 = setOfCells a b hab hA2 c2) :
    cellSum F c1 = cellSum F c2 := by
  let T := T1 ∪ T2
  let G := gridCells a b (T.sort (· ≤ ·))
  -- Helper: refine any single interval `(u, v]` with `u, v ∈ T` onto `G`
  have hrefine_one : ∀ u v : ℝ, u ∈ T → v ∈ T → u < v →
      cellSum F (G.filter fun p => u ≤ p.1 ∧ p.2 ≤ v) = F v - F u := by
    intro u v huT hvT huv
    have hgen : ∀ (L : List ℝ), L.Pairwise (· < ·) → ∀ s t : ℝ, s ∈ L → t ∈ L → s ≤ t →
        cellSum F ((gridCells a b L).filter fun p => s ≤ p.1 ∧ p.2 ≤ t) = F t - F s := by
      intro L; induction L with
      | nil => intro _ _ _ hs; cases hs
      | cons x rest ih => cases rest with
        | nil => intro _ s t hs ht _; simp only [List.mem_singleton] at hs ht; subst hs; subst ht; simp [gridCells, cellSum]
        | cons y tail =>
          intro hpw s t hs ht hst
          have hpw_c := List.pairwise_cons.mp hpw
          simp only [gridCells, List.filter_cons]
          by_cases hsx : s = x
          · by_cases htx : t = s
            · have hxy : x < y := hpw_c.1 y (by simp)
              rw [htx, hsx]
              rw [if_neg (by simp only [decide_eq_true_eq, not_and, not_le]; intro _; exact hxy)]
              have hnil : (gridCells a b (y :: tail)).filter (fun p => decide (x ≤ p.1 ∧ p.2 ≤ x)) = [] :=
                List.filter_eq_nil_iff.mpr fun p hp => by
                  have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                      p ∈ gridCells a b (h :: M) → h ≤ p.1 := by
                    intro h M; induction M generalizing h with
                    | nil => intro _ hm; cases hm
                    | cons w ts iht =>
                      intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                      rcases hm with rfl | hm'; exact le_rfl
                      exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                        (iht w (List.pairwise_cons.mp hp').2 hm')
                  have hplt : ∀ (M : List ℝ), M.Pairwise (· < ·) → p ∈ gridCells a b M → p.1 < p.2 := by
                    intro M; induction M with
                    | nil => intro _ hm; cases hm
                    | cons u rs ihr => cases rs with
                      | nil => intro _ hm; cases hm
                      | cons w ts => intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                                     rcases hm with rfl | hm'; exact (List.pairwise_cons.mp hp').1 w (by simp)
                                     exact ihr (List.pairwise_cons.mp hp').2 hm'
                  simp only [decide_eq_true_eq, not_and, not_le]
                  intro _; linarith [hge y tail hpw_c.2 hp, hplt (y :: tail) hpw_c.2 hp]
              rw [hnil]; simp [cellSum]
            · subst hsx
              have hyt : y ≤ t := by
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact absurd rfl htx
                · rcases List.mem_cons.mp ht' with rfl | ht''
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 t ht'')
              have ht' : t ∈ y :: tail := by rcases List.mem_cons.mp ht with rfl | h; exact absurd rfl htx; exact h
              rw [if_pos (decide_eq_true_eq.mpr ⟨le_rfl, hyt⟩)]
              have hf_eq : (gridCells a b (y :: tail)).filter (fun p => s ≤ p.1 ∧ p.2 ≤ t) =
                  (gridCells a b (y :: tail)).filter (fun p => y ≤ p.1 ∧ p.2 ≤ t) :=
                List.filter_congr fun p hp => by
                  have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                      p ∈ gridCells a b (h :: M) → h ≤ p.1 := by
                    intro h M; induction M generalizing h with
                    | nil => intro _ hm; cases hm
                    | cons w ts iht =>
                      intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                      rcases hm with rfl | hm'; exact le_rfl
                      exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                        (iht w (List.pairwise_cons.mp hp').2 hm')
                  have hy1 := hge y tail hpw_c.2 hp
                  have hxy := hpw_c.1 y (by simp)
                  simp [show s ≤ p.1 by linarith, hy1]
              simp only [cellSum, List.map_cons, List.sum_cons, hf_eq]
              have hrec := ih hpw_c.2 y t (by simp) ht' hyt
              unfold cellSum at hrec; linarith
          · have hxs : x < s := by
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact absurd rfl hsx
              · exact hpw_c.1 s hs'
            have hs' : s ∈ y :: tail := by rcases List.mem_cons.mp hs with rfl | h; exact absurd rfl hsx; exact h
            have ht' : t ∈ y :: tail := by rcases List.mem_cons.mp ht with rfl | h; linarith; exact h
            rw [if_neg (by simp; intro h; linarith)]
            exact ih hpw_c.2 s t hs' ht' hst
    exact hgen _ ((Finset.sortedLT_sort T).pairwise) u v ((Finset.mem_sort (· ≤ ·)).mpr huT)
      ((Finset.mem_sort (· ≤ ·)).mpr hvT) (le_of_lt huv)
  -- Express both `cellSum F c1` and `cellSum F c2` as sums over the same filtered list of `G`!
  have hsum_ref : ∀ (Ti : Finset ℝ), Ti ⊆ T → (∀ t ∈ Ti, t ∈ Set.Icc a b) →
      ∀ (ci : List (ℝ × ℝ)), ci.Nodup → (∀ q ∈ ci, q ∈ gridCells a b (Ti.sort (· ≤ ·))) →
      cellSum F ci = cellSum F (G.filter fun p => ∃ q ∈ ci, q.1 ≤ p.1 ∧ p.2 ≤ q.2) := by
    intro Ti hsub hTIi ci hnd hci
    have hmem_pair : ∀ L : List ℝ, ∀ r ∈ gridCells a b L, r.1 ∈ L ∧ r.2 ∈ L := by
      intro L; induction L with
      | nil => intro _ hr; cases hr
      | cons x rest ih => cases rest with
        | nil => intro _ hr; cases hr
        | cons y tail => intro r hr; simp only [gridCells, List.mem_cons] at hr
                         rcases hr with rfl | hr'; exact ⟨by simp, by simp⟩
                         exact ⟨List.mem_cons_of_mem _ (ih r hr').1, List.mem_cons_of_mem _ (ih r hr').2⟩
    have hpw_ci : ci.Pairwise (fun q1 q2 => q1.2 ≤ q2.1 ∨ q2.2 ≤ q1.1) := by
      have hg := gridCells_disjoint (a := a) (b := b) ((Finset.sortedLT_sort Ti).pairwise)
      have hsym : (∀ a₁ b₁, (fun r s : ℝ × ℝ => r.2 ≤ s.1 ∨ s.2 ≤ r.1) a₁ b₁ → (fun r s : ℝ × ℝ => r.2 ≤ s.1 ∨ s.2 ≤ r.1) b₁ a₁) := fun _ _ h => h.symm
      have haux : ∀ (L : List (ℝ × ℝ)), L.Pairwise (fun r s => r.2 ≤ s.1 ∨ s.2 ≤ r.1) →
          ∀ {u v : ℝ × ℝ}, u ∈ L → v ∈ L → u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1 := by
        intro L hL; induction hL with
        | nil => intro _ _ h1; cases h1
        | cons hr _ ih =>
          intro u v h1 h2 hne
          rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hr _ h2'
          · exact hsym _ _ (hr _ h1')
          · exact ih h1' h2' hne
      exact hnd.pairwise_of_forall_ne fun x hx y hy hne => haux _ hg (hci x hx) (hci y hy) hne
    have hsum_fs : ∀ (cs : List (ℝ × ℝ)), cs.Nodup → (∀ q ∈ cs, q ∈ gridCells a b (Ti.sort (· ≤ ·))) →
        cellSum F cs = cellSum F (G.filter fun p => ∃ q ∈ cs, q.1 ≤ p.1 ∧ p.2 ≤ q.2) := by
      intro cs; induction cs with
      | nil => intro _ _; simp [cellSum]
      | cons q qs ih =>
        intro hnd_c hcs
        have ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd_c
        have hqG := hcs q (by simp)
        have hq_in := hmem_pair _ q hqG
        have hq_lt := (gridCells_mem_bounds ((Finset.sortedLT_sort Ti).pairwise)
          (fun z hz => hTIi z ((Finset.mem_sort (· ≤ ·)).mp hz)) hqG).2.1
        have h1 := hrefine_one q.1 q.2 (hsub ((Finset.mem_sort (· ≤ ·)).mp hq_in.1))
          (hsub ((Finset.mem_sort (· ≤ ·)).mp hq_in.2)) hq_lt
        have h2 := ih hqs_nd (fun r hr => hcs r (List.mem_cons_of_mem _ hr))
        have hdisj_G : ∀ p ∈ G, ¬ ((q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧ (∃ r ∈ qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2)) := by
          intro p hp ⟨⟨hq1, hq2⟩, r, hr, hr1, hr2⟩
          have hp_lt := (gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
            (fun z hz => (Finset.mem_union.mp ((Finset.mem_sort (· ≤ ·)).mp hz)).elim (hTI1 z) (hTI2 z)) hp).2.1
          have hqr_ne : q ≠ r := fun e => hq_not (e ▸ hr)
          have hsym : (∀ a₁ b₁, (fun u v : ℝ × ℝ => u.2 ≤ v.1 ∨ v.2 ≤ u.1) a₁ b₁ → (fun u v : ℝ × ℝ => u.2 ≤ v.1 ∨ v.2 ≤ u.1) b₁ a₁) := fun _ _ h => h.symm
          have haux : ∀ (L : List (ℝ × ℝ)), L.Pairwise (fun u v => u.2 ≤ v.1 ∨ v.2 ≤ u.1) →
              ∀ {u v : ℝ × ℝ}, u ∈ L → v ∈ L → u ≠ v → u.2 ≤ v.1 ∨ v.2 ≤ u.1 := by
            intro L hL; induction hL with
            | nil => intro _ _ h1; cases h1
            | cons hrr _ ih =>
              intro u v h1 h2 hne
              rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd rfl hne
              · exact hrr _ h2'
              · exact hsym _ _ (hrr _ h1')
              · exact ih h1' h2' hne
          rcases haux _ (gridCells_disjoint (a := a) (b := b) ((Finset.sortedLT_sort Ti).pairwise)) hqG (hcs r (List.mem_cons_of_mem _ hr)) hqr_ne with h | h <;> linarith
        have hfilt_add : ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p ∈ G) →
            cellSum F (L.filter fun p => (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ ∃ r ∈ qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2) =
            cellSum F (L.filter fun p => q.1 ≤ p.1 ∧ p.2 ≤ q.2) +
            cellSum F (L.filter fun p => ∃ r ∈ qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2) := by
          intro L; induction L with
          | nil => intro _; simp [cellSum]
          | cons p ps ihl =>
            intro hL
            have hrec := ihl (fun w hw => hL w (List.mem_cons_of_mem _ hw))
            simp only [List.filter_cons]
            by_cases hp1 : q.1 ≤ p.1 ∧ p.2 ≤ q.2
            · have hp2 : ¬ ∃ r ∈ qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2 := fun h => hdisj_G p (hL p (by simp)) ⟨hp1, h⟩
              simp only [hp1, hp2, or_false, and_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                cellSum, List.map_cons, List.sum_cons] at hrec ⊢
              rw [hrec]; ring
            · by_cases hp2 : ∃ r ∈ qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2
              · simp only [hp1, hp2, or_true, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                  cellSum, List.map_cons, List.sum_cons] at hrec ⊢; linarith
              · simp only [hp1, hp2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte] at hrec ⊢; exact hrec
        have hfa := hfilt_add G fun _ h => h
        have heq_f : (G.filter fun p => ∃ r ∈ q :: qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2) =
            G.filter fun p => (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ ∃ r ∈ qs, r.1 ≤ p.1 ∧ p.2 ≤ r.2 :=
          List.filter_congr fun p _ => by simp [List.mem_cons]
        rw [heq_f, hfa, h1, ← h2]
        simp [cellSum]
    exact hsum_fs ci hnd hci
  rw [hsum_ref T1 Finset.subset_union_left hTI1 c1 hd1 hs1,
      hsum_ref T2 Finset.subset_union_right hTI2 c2 hd2 hs2]
  congr 1; refine List.filter_congr fun p hp => ?_
  -- A cell `p ∈ G` is inside some `q ∈ c1` iff its right endpoint `p.2 ∈ (p.1, p.2]` is in `S`!
  have hp_b := gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
    (fun z hz => (Finset.mem_union.mp ((Finset.mem_sort (· ≤ ·)).mp hz)).elim (hTI1 z) (hTI2 z)) hp
  let x : Set.Icc a b := ⟨p.2, ⟨le_trans hp_b.1 (le_of_lt hp_b.2.1), hp_b.2.2⟩⟩
  have hx_notA : x ∉ leftAtom a b hab := fun h => by
    have : p.2 = a := congrArg Subtype.val h; linarith
  have hx_iff : ∀ (Ti : Finset ℝ) (hsub : Ti ⊆ T) (ci : List (ℝ × ℝ))
      (hsi : ∀ q ∈ ci, q ∈ gridCells a b (Ti.sort (· ≤ ·))) (hAi : Bool),
      (x ∈ setOfCells a b hab hAi ci) ↔ ∃ q ∈ ci, q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
    intro Ti hsub ci hsi hAi
    have hmem_pair : ∀ L : List ℝ, ∀ r ∈ gridCells a b L, r.1 ∈ L ∧ r.2 ∈ L := by
      intro L; induction L with
      | nil => intro _ hr; cases hr
      | cons u rest ih => cases rest with
        | nil => intro _ hr; cases hr
        | cons v tail => intro r hr; simp only [gridCells, List.mem_cons] at hr
                         rcases hr with rfl | hr'; exact ⟨by simp, by simp⟩
                         exact ⟨List.mem_cons_of_mem _ (ih r hr').1, List.mem_cons_of_mem _ (ih r hr').2⟩
    have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
      have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
        intro L; induction L with
        | nil => intro _ _ hr; cases hr
        | cons u rest ih => cases rest with
          | nil => intro _ _ hr; cases hr
          | cons v tail =>
            intro hpw r hr z hz
            have hpw_c := List.pairwise_cons.mp hpw
            simp only [gridCells, List.mem_cons] at hr
            rcases hr with rfl | hr'
            · rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inl le_rfl
              · rcases List.mem_cons.mp hz' with rfl | hz''
                · exact Or.inr le_rfl
                · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
            · rcases List.mem_cons.mp hz with rfl | hz'
              · left
                have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                    r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                  intro h M; induction M generalizing h with
                  | nil => intro _ hm; cases hm
                  | cons w ts iht =>
                    intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                    rcases hm with rfl | hm'; exact le_rfl
                    exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                      (iht w (List.pairwise_cons.mp hp').2 hm')
                exact le_trans (le_of_lt (hpw_c.1 v (by simp))) (hge v tail hpw_c.2 hr')
              · exact ih hpw_c.2 r hr' z hz'
      intro z hz; exact hstep _ ((Finset.sortedLT_sort T).pairwise) p hp z ((Finset.mem_sort (· ≤ ·)).mpr hz)
    simp only [setOfCells, Set.mem_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
    have hfl : x ∈ (if hAi then leftAtom a b hab else ∅) ↔ False := by cases hAi <;> simp [hx_notA]
    rw [hfl, false_or]; constructor
    · rintro ⟨q, hq, h1, h2⟩
      have hq_in := hmem_pair _ q (hsi q hq)
      have hq1 := hsub ((Finset.mem_sort (· ≤ ·)).mp hq_in.1)
      exact ⟨q, hq, (hno_mid q.1 hq1).resolve_right (by linarith), h2⟩
    · rintro ⟨q, hq, h1, h2⟩; exact ⟨q, hq, lt_of_le_of_lt h1 hp_b.2.1, h2⟩
  exact iff_of_eq (congrArg (fun S => (⟨p.2, ⟨le_trans hp_b.1 (le_of_lt hp_b.2.1), hp_b.2.2⟩⟩ : Set.Icc a b) ∈ S) heq) |> fun h => by
      rw [hx_iff T1 Finset.subset_union_left c1 hs1 hA1,
          hx_iff T2 Finset.subset_union_right c2 hs2 hA2] at h
      exact decide_eq_decide.mpr h

/-- Evaluación explícita de `stieltjesPreMeasureVal` sobre cualquier representación. -/
lemma stieltjesPreMeasureVal_eq {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    {T : Finset ℝ} (haT : a ∈ T) (hbT : b ∈ T) (hTI : ∀ t ∈ T, t ∈ Set.Icc a b)
    {hasA : Bool} {cells : List (ℝ × ℝ)}
    (hs : ∀ p ∈ cells, p ∈ gridCells a b (T.sort (· ≤ ·))) (hnd : cells.Nodup) :
    stieltjesPreMeasureVal hab F (setOfCells a b hab hasA cells) = ofReal (cellSum F cells) := by
  have hex : ∃ (T' : Finset ℝ), a ∈ T' ∧ b ∈ T' ∧ (∀ t ∈ T', t ∈ Set.Icc a b) ∧
      ∃ (hA' : Bool) (c' : List (ℝ × ℝ)),
        (∀ p ∈ c', p ∈ gridCells a b (T'.sort (· ≤ ·))) ∧
        setOfCells a b hab hasA cells = setOfCells a b hab hA' c' :=
    ⟨T, haT, hbT, hTI, hasA, cells, hs, rfl⟩
  unfold stieltjesPreMeasureVal
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  have hcspec := hspec.2.2.2.choose_spec.choose_spec
  have heq_set : setOfCells a b hab hspec.2.2.2.choose hspec.2.2.2.choose_spec.choose.dedup = setOfCells a b hab hasA cells := by
    have hbase := hcspec.2
    refine (by ext x; simp [setOfCells, List.mem_dedup] :
      setOfCells a b hab hspec.2.2.2.choose hspec.2.2.2.choose_spec.choose.dedup =
      setOfCells a b hab hspec.2.2.2.choose hspec.2.2.2.choose_spec.choose).trans hbase.symm
  have heq_sum := @cellSum_congr_set a b hab F _ T hspec.1 hspec.2.1 hspec.2.2.1 haT hbT hTI
    _ hasA _ cells (fun p hp => hcspec.1 p (List.mem_dedup.mp hp)) hs
    (List.nodup_dedup _) hnd heq_set
  exact congrArg ofReal heq_sum

/-- `cellSum F` es no negativa cuando `F` es no decreciente. -/
private lemma cellSum_nonneg {a b : ℝ} {F : ℝ → ℝ} (hmono : MonotoneOn F (Set.Icc a b))
    {T : Finset ℝ} (hTI : ∀ t ∈ T, t ∈ Set.Icc a b) {cells : List (ℝ × ℝ)}
    (hs : ∀ p ∈ cells, p ∈ gridCells a b (T.sort (· ≤ ·))) : 0 ≤ cellSum F cells := by
  induction cells with
  | nil => simp [cellSum]
  | cons p ps ih =>
    have hb' := gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
      (fun z hz => hTI z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs p (by simp))
    have hp_nn : 0 ≤ F p.2 - F p.1 := sub_nonneg.mpr
      (hmono ⟨hb'.1, le_trans (le_of_lt hb'.2.1) hb'.2.2⟩ ⟨le_trans hb'.1 (le_of_lt hb'.2.1), hb'.2.2⟩ (le_of_lt hb'.2.1))
    have hps_nn := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simp only [cellSum, List.map_cons, List.sum_cons] at hps_nn ⊢; linarith

/-- Subaditividad finita de incrementos `F(v) - F(u)` ante un cubrimiento por intervalos abiertos. -/
private lemma finite_open_cover_bound {a b : ℝ} {F : ℝ → ℝ} (hmono : MonotoneOn F (Set.Icc a b))
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
    (I : List (ℝ × ℝ)) (hI : ∀ p ∈ I, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b)
    (hcov : ∀ t ∈ Set.Icc u v, ∃ p ∈ I, p.1 < t ∧ (t < p.2 ∨ (p.2 = b ∧ t = b))) :
    F v - F u ≤ cellSum F I := by
  have h_no_double : ∀ (m : ℕ) (L : List (ℝ × ℝ)) (t : ℝ),
      (∀ q ∈ L, a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b) →
      (∀ x ∈ Set.Icc t v, ∃ q ∈ L, q.1 < x ∧ (x < q.2 ∨ (q.2 = b ∧ x = b))) →
      u ≤ t → t ≤ v → L.length ≤ m → F v - F t ≤ cellSum F L := by
    intro m; induction m with
    | zero =>
      intro L t hL hc hut htv hl
      have hLn : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
      subst hLn; obtain ⟨q, hq, _⟩ := hc t ⟨le_rfl, htv⟩; cases hq
    | succ m ihm =>
      intro L t hL hc hut htv hl
      rcases eq_or_lt_of_le htv with rfl | htv_lt
      · simp only [sub_self]
        clear ihm hc hl; induction L with
        | nil => simp [cellSum]
        | cons q qs ihq =>
          have hq := hL q (by simp)
          have h1 : 0 ≤ F q.2 - F q.1 := sub_nonneg.mpr (hmono ⟨hq.1, le_trans hq.2.1 hq.2.2⟩ ⟨le_trans hq.1 hq.2.1, hq.2.2⟩ hq.2.1)
          have h2 := ihq fun w hw => hL w (List.mem_cons_of_mem _ hw)
          simp only [cellSum, List.map_cons, List.sum_cons] at h2 ⊢; linarith
      · obtain ⟨q, hq, hqt, hq2⟩ := hc t ⟨le_rfl, htv⟩
        have hqb := hL q hq
        have htq : t < q.2 := hq2.elim id fun ⟨hb, ht⟩ => by
          have : t < b := lt_of_lt_of_le htv_lt hv; linarith
        have her_sum : cellSum F L = (F q.2 - F q.1) + cellSum F (L.erase q) := by
          have haux : ∀ (M : List (ℝ × ℝ)), q ∈ M → cellSum F M = (F q.2 - F q.1) + cellSum F (M.erase q) := by
            intro M; induction M with
            | nil => intro hm; cases hm
            | cons w ws ihw =>
              intro hm; by_cases hqw : w = q
              · subst hqw; simp [cellSum, List.erase_cons_head]
              · have hm' : q ∈ ws := (List.mem_cons.mp hm).resolve_left (Ne.symm hqw)
                have hne_b : (w == q) = false := beq_false_of_ne hqw
                have her_t : (w :: ws).erase q = w :: ws.erase q := by
                  simp [hne_b]
                rw [her_t]
                simp only [cellSum, List.map_cons, List.sum_cons] at ihw ⊢
                linarith [ihw hm']
          exact haux L hq
        by_cases hvq : v ≤ q.2
        · have h1 := hmono ⟨le_trans hu (le_trans hut htv), hv⟩ ⟨le_trans hqb.1 hqb.2.1, hqb.2.2⟩ hvq
          have h2 := hmono ⟨hqb.1, le_trans hqb.2.1 hqb.2.2⟩ ⟨le_trans hu hut, le_trans htv hv⟩ (le_of_lt hqt)
          have h1' : F v ≤ F q.2 := h1
          have h2' : F q.1 ≤ F t := h2
          have her_nn : 0 ≤ cellSum F (L.erase q) := by
            have hsum_nn : ∀ M : List (ℝ × ℝ), (∀ w ∈ M, a ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ b) → 0 ≤ cellSum F M := by
              intro M; induction M with
              | nil => intro _; simp [cellSum]
              | cons w ws ih =>
                intro hM
                have hw := hM w (by simp)
                have h1'' : 0 ≤ F w.2 - F w.1 := sub_nonneg.mpr (hmono ⟨hw.1, le_trans hw.2.1 hw.2.2⟩ ⟨le_trans hw.1 hw.2.1, hw.2.2⟩ hw.2.1)
                have h2'' := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
                simp only [cellSum, List.map_cons, List.sum_cons] at h2'' ⊢; linarith
            exact hsum_nn (L.erase q) fun w hw => hL w (List.mem_of_mem_erase (b := q) hw)
          linarith
        · push Not at hvq
          have hcov' : ∀ x ∈ Set.Icc q.2 v, ∃ r ∈ L.erase q, r.1 < x ∧ (x < r.2 ∨ (r.2 = b ∧ x = b)) := by
            intro x hx
            obtain ⟨r, hr, hrx, hxr⟩ := hc x ⟨le_trans (le_of_lt htq) hx.1, hx.2⟩
            have hne : r ≠ q := fun e => by
              subst e; rcases hxr with hlt | ⟨_, hxb⟩ <;> linarith [hx.1, hx.2]
            exact ⟨r, (List.mem_erase_of_ne hne).mpr hr, hrx, hxr⟩
          have hlen_er : (L.erase q).length ≤ m := by
            have := List.length_erase_of_mem hq; omega
          have hrec' := ihm (L.erase q) q.2 (fun w hw => hL w (List.mem_of_mem_erase hw))
            hcov' (le_trans hut (le_of_lt htq)) (le_of_lt hvq) hlen_er
          have hft : F q.2 - F t ≤ F q.2 - F q.1 := by
            linarith [hmono ⟨hqb.1, le_trans hqb.2.1 hqb.2.2⟩ ⟨le_trans hu hut, le_trans htv hv⟩ (le_of_lt hqt)]
          linarith
  exact h_no_double I.length I u hI hcov le_rfl huv le_rfl

/-- Premedida `μ₀` de Lebesgue–Stieltjes sobre `stieltjesAlgebra a b hab`. -/
noncomputable def stieltjesPreMeasure {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : IsStieltjesGenerator a b F) : TINT_DEF_00029_PreMeasure (stieltjesAlgebra a b hab) where
  toFun := stieltjesPreMeasureVal hab F
  empty := by
    have h := stieltjesPreMeasureVal_eq (F := F) hab (T := {a, b}) (by simp) (by simp)
      (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨le_rfl, le_of_lt hab⟩
        · rw [Finset.mem_singleton.mp ht']; exact ⟨le_of_lt hab, le_rfl⟩)
      (hasA := false) (cells := []) (fun _ hp => by cases hp) List.nodup_nil
    simpa [setOfCells, cellSum, ofReal_zero_rn, zero_def] using h
  iUnion_disjoint E hE hd hU := by
    have hadd_two : ∀ A B : Set (Set.Icc a b), A ∈ (stieltjesAlgebra a b hab).sets →
        B ∈ (stieltjesAlgebra a b hab).sets → Disjoint A B →
        stieltjesPreMeasureVal hab F (A ∪ B) = stieltjesPreMeasureVal hab F A + stieltjesPreMeasureVal hab F B := by
      rintro A B ⟨T1, ha1, hb1, hTI1, hA1, c1, hs1, rfl⟩ ⟨T2, ha2, hb2, hTI2, hA2, c2, hs2, rfl⟩ hdisj
      let T := T1 ∪ T2
      let G := gridCells a b (T.sort (· ≤ ·))
      let f1 := G.filter fun p => ∃ q ∈ c1.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2
      let f2 := G.filter fun p => ∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2
      let f12 := G.filter fun p => (∃ q ∈ c1.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2)
      have hG_nd : G.Nodup := by
        have haux : ∀ L : List ℝ, L.Pairwise (· < ·) → (gridCells a b L).Nodup := by
          intro L; induction L with
          | nil => intro _; exact List.nodup_nil
          | cons u rest ih => cases rest with
            | nil => intro _; exact List.nodup_nil
            | cons v tail =>
              intro hpw; have hpw_c := List.pairwise_cons.mp hpw
              refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hpw_c.2⟩
              have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                  (u, v) ∈ gridCells a b (h :: M) → h ≤ u := by
                intro h M; induction M generalizing h with
                | nil => intro _ hm'; cases hm'
                | cons w ts iht =>
                  intro hp' hm'; simp only [gridCells, List.mem_cons] at hm'
                  rcases hm' with heq | hm''
                  · exact (congrArg Prod.fst heq).symm.le
                  · exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                      (iht w (List.pairwise_cons.mp hp').2 hm'')
              linarith [hpw_c.1 v (by simp), hge v tail hpw_c.2 hm]
        exact haux _ ((Finset.sortedLT_sort T).pairwise)
      have hTI : ∀ t ∈ T, t ∈ Set.Icc a b := fun t ht => (Finset.mem_union.mp ht).elim (hTI1 t) (hTI2 t)
      have h1_eq : setOfCells a b hab hA1 c1 = setOfCells a b hab hA1 f1 := by
        ext ⟨t, hta, htb⟩; simp only [setOfCells, Set.mem_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
        by_cases hta_eq : t = a
        · simp only [hta_eq]
          have hna : ∀ L : List (ℝ × ℝ), (∀ q ∈ L, a ≤ q.1) →
              ¬ ∃ q ∈ L, (⟨a, ⟨le_rfl, le_of_lt hab⟩⟩ : Set.Icc a b) ∈ iocSub a b q.1 q.2 :=
            fun L hL ⟨q, hq, hqa⟩ => by linarith [hL q hq, hqa.1]
          have hna_ex : ∀ L : List (ℝ × ℝ), (∀ q ∈ L, a ≤ q.1) →
              ¬ ∃ u < a, ∃ v, (u, v) ∈ L ∧ a ≤ v := fun L hL ⟨u, hu, v, hmem, _⟩ => by linarith [hL (u, v) hmem]
          cases hA1 <;> simp [leftAtom,
            hna_ex c1 fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T1).pairwise) (fun z hz => hTI1 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs1 q hq)).1,
            hna_ex f1 fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise) (fun z hz => hTI z ((Finset.mem_sort (· ≤ ·)).mp hz)) (List.mem_filter.mp hq).1).1]
        · have htgt : a < t := lt_of_le_of_ne hta (Ne.symm hta_eq)
          have hnotA : (⟨t, hta, htb⟩ : Set.Icc a b) ∉ leftAtom a b hab := fun h => hta_eq (congrArg Subtype.val h)
          cases hA1 <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_empty_iff_false, hnotA, false_or]
          · constructor
            · rintro ⟨q, hq, hqt, htq⟩
              have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
                  ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
                intro L; induction L with
                | nil => intro _ _ hx; cases hx
                | cons u rest ih => cases rest with
                  | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
                  | cons v tail =>
                    intro hpw x hx hxt y hy hty; have hpw_c := List.pairwise_cons.mp hpw
                    by_cases htv : t ≤ v
                    · by_cases hut : u < t; exact ⟨(u, v), by simp [gridCells], hut, htv⟩
                      · exfalso; rcases List.mem_cons.mp hx with rfl | hx'; exact hut hxt; linarith [hpw_c.1 x hx']
                    · push Not at htv
                      have hyv : y ∈ v :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 v (by simp)) htv)); exact h
                      obtain ⟨p, hp, hpt, htp⟩ := ih hpw_c.2 v (by simp) htv y hyv hty
                      exact ⟨p, by simp [gridCells, hp], hpt, htp⟩
              obtain ⟨p, hpG, hpt, htp⟩ := hstep _ ((Finset.sortedLT_sort T).pairwise)
                a ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ ha1)) htgt
                b ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hb1)) htb
              have hmem_pair : ∀ L : List ℝ, ∀ r ∈ gridCells a b L, r.1 ∈ L ∧ r.2 ∈ L := by
                intro L; induction L with
                | nil => intro _ hr; cases hr
                | cons u rest ih => cases rest with
                  | nil => intro _ hr; cases hr
                  | cons v tail => intro r hr; simp only [gridCells, List.mem_cons] at hr
                                   rcases hr with rfl | hr'; exact ⟨by simp, by simp⟩
                                   exact ⟨List.mem_cons_of_mem _ (ih r hr').1, List.mem_cons_of_mem _ (ih r hr').2⟩
              have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
                have hstep2 : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
                  intro L; induction L with
                  | nil => intro _ _ hr; cases hr
                  | cons u rest ih => cases rest with
                    | nil => intro _ _ hr; cases hr
                    | cons v tail =>
                      intro hpw r hr z hz; have hpw_c := List.pairwise_cons.mp hpw
                      simp only [gridCells, List.mem_cons] at hr
                      rcases hr with rfl | hr'
                      · rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inl le_rfl
                        · rcases List.mem_cons.mp hz' with rfl | hz''; exact Or.inr le_rfl
                          exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
                      · rcases List.mem_cons.mp hz with rfl | hz'
                        · left
                          have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                              r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                            intro h M; induction M generalizing h with
                            | nil => intro _ hm; cases hm
                            | cons w ts iht =>
                              intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                              rcases hm with rfl | hm'; exact le_rfl
                              exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                                (iht w (List.pairwise_cons.mp hp').2 hm')
                          exact le_trans (le_of_lt (hpw_c.1 v (by simp))) (hge v tail hpw_c.2 hr')
                        · exact ih hpw_c.2 r hr' z hz'
                intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T).pairwise) p hpG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
              have hq12 := hmem_pair _ q (hs1 q hq)
              exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr ⟨q, List.mem_dedup.mpr hq,
                (hno_mid q.1 (Finset.mem_union_left _ ((Finset.mem_sort (· ≤ ·)).mp hq12.1))).resolve_right (by linarith),
                (hno_mid q.2 (Finset.mem_union_left _ ((Finset.mem_sort (· ≤ ·)).mp hq12.2))).resolve_left (by linarith)⟩⟩, hpt, htp⟩
            · rintro ⟨p, hp, hpt, htp⟩
              obtain ⟨q, hq, h1, h2⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
              exact ⟨q, List.mem_dedup.mp hq, lt_of_le_of_lt h1 hpt, le_trans htp h2⟩
          · constructor
            · rintro ⟨q, hq, hqt, htq⟩
              have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
                  ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
                intro L; induction L with
                | nil => intro _ _ hx; cases hx
                | cons u rest ih => cases rest with
                  | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
                  | cons v tail =>
                    intro hpw x hx hxt y hy hty; have hpw_c := List.pairwise_cons.mp hpw
                    by_cases htv : t ≤ v
                    · by_cases hut : u < t; exact ⟨(u, v), by simp [gridCells], hut, htv⟩
                      · exfalso; rcases List.mem_cons.mp hx with rfl | hx'; exact hut hxt; linarith [hpw_c.1 x hx']
                    · push Not at htv
                      have hyv : y ∈ v :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 v (by simp)) htv)); exact h
                      obtain ⟨p, hp, hpt, htp⟩ := ih hpw_c.2 v (by simp) htv y hyv hty
                      exact ⟨p, by simp [gridCells, hp], hpt, htp⟩
              obtain ⟨p, hpG, hpt, htp⟩ := hstep _ ((Finset.sortedLT_sort T).pairwise)
                a ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ ha1)) htgt
                b ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hb1)) htb
              have hmem_pair : ∀ L : List ℝ, ∀ r ∈ gridCells a b L, r.1 ∈ L ∧ r.2 ∈ L := by
                intro L; induction L with
                | nil => intro _ hr; cases hr
                | cons u rest ih => cases rest with
                  | nil => intro _ hr; cases hr
                  | cons v tail => intro r hr; simp only [gridCells, List.mem_cons] at hr
                                   rcases hr with rfl | hr'; exact ⟨by simp, by simp⟩
                                   exact ⟨List.mem_cons_of_mem _ (ih r hr').1, List.mem_cons_of_mem _ (ih r hr').2⟩
              have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
                have hstep2 : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
                  intro L; induction L with
                  | nil => intro _ _ hr; cases hr
                  | cons u rest ih => cases rest with
                    | nil => intro _ _ hr; cases hr
                    | cons v tail =>
                      intro hpw r hr z hz; have hpw_c := List.pairwise_cons.mp hpw
                      simp only [gridCells, List.mem_cons] at hr
                      rcases hr with rfl | hr'
                      · rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inl le_rfl
                        · rcases List.mem_cons.mp hz' with rfl | hz''; exact Or.inr le_rfl
                          exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
                      · rcases List.mem_cons.mp hz with rfl | hz'
                        · left
                          have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                              r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                            intro h M; induction M generalizing h with
                            | nil => intro _ hm; cases hm
                            | cons w ts iht =>
                              intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                              rcases hm with rfl | hm'; exact le_rfl
                              exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                                (iht w (List.pairwise_cons.mp hp').2 hm')
                          exact le_trans (le_of_lt (hpw_c.1 v (by simp))) (hge v tail hpw_c.2 hr')
                        · exact ih hpw_c.2 r hr' z hz'
                intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T).pairwise) p hpG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
              have hq12 := hmem_pair _ q (hs1 q hq)
              exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr ⟨q, List.mem_dedup.mpr hq,
                (hno_mid q.1 (Finset.mem_union_left _ ((Finset.mem_sort (· ≤ ·)).mp hq12.1))).resolve_right (by linarith),
                (hno_mid q.2 (Finset.mem_union_left _ ((Finset.mem_sort (· ≤ ·)).mp hq12.2))).resolve_left (by linarith)⟩⟩, hpt, htp⟩
            · rintro ⟨p, hp, hpt, htp⟩
              obtain ⟨q, hq, h1, h2⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
              exact ⟨q, List.mem_dedup.mp hq, lt_of_le_of_lt h1 hpt, le_trans htp h2⟩
      have h2_eq : setOfCells a b hab hA2 c2 = setOfCells a b hab hA2 f2 := by
        ext ⟨t, hta, htb⟩; simp only [setOfCells, Set.mem_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
        by_cases hta_eq : t = a
        · simp only [hta_eq]
          have hna_ex : ∀ L : List (ℝ × ℝ), (∀ q ∈ L, a ≤ q.1) →
              ¬ ∃ u < a, ∃ v, (u, v) ∈ L ∧ a ≤ v := fun L hL ⟨u, hu, v, hmem, _⟩ => by linarith [hL (u, v) hmem]
          cases hA2 <;> simp [leftAtom,
            hna_ex c2 fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T2).pairwise) (fun z hz => hTI2 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs2 q hq)).1,
            hna_ex f2 fun q hq => (gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise) (fun z hz => hTI z ((Finset.mem_sort (· ≤ ·)).mp hz)) (List.mem_filter.mp hq).1).1]
        · have htgt : a < t := lt_of_le_of_ne hta (Ne.symm hta_eq)
          have hnotA : (⟨t, hta, htb⟩ : Set.Icc a b) ∉ leftAtom a b hab := fun h => hta_eq (congrArg Subtype.val h)
          cases hA2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false, hnotA, false_or]
          all_goals
            constructor
            · rintro ⟨q, hq, hqt, htq⟩
              have hqb := gridCells_mem_bounds ((Finset.sortedLT_sort T2).pairwise) (fun z hz => hTI2 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs2 q hq)
              have hex_p : ∃ p ∈ gridCells a b (T.sort (· ≤ ·)), p.1 < t ∧ t ≤ p.2 := by
                have hstep : ∀ (L : List ℝ), L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
                    ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
                  intro L; induction L with
                  | nil => intro _ _ hx; cases hx
                  | cons u rest ih =>
                    cases rest with
                    | nil => intro _ x hx hxt y hy hty; simp at hx hy; subst hx; subst hy; linarith
                    | cons v tail =>
                      intro hpw x hx hxt y hy hty
                      have hpw_c := List.pairwise_cons.mp hpw
                      by_cases htv : t ≤ v
                      · by_cases hut : u < t
                        · exact ⟨(u, v), by simp [gridCells], hut, htv⟩
                        · exfalso; rcases List.mem_cons.mp hx with rfl | hx'; exact hut hxt; linarith [hpw_c.1 x hx']
                      · push Not at htv
                        have hyv : y ∈ v :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 v (by simp)) htv)); exact h
                        obtain ⟨p, hp, hpt, htp⟩ := ih hpw_c.2 v (by simp) htv y hyv hty
                        exact ⟨p, by simp [gridCells, hp], hpt, htp⟩
                exact hstep _ ((Finset.sortedLT_sort T).pairwise) a ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ ha1)) htgt
                  b ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hb1)) htb
              obtain ⟨p, hpG, hpt, htp⟩ := hex_p
              have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
                have hstep2 : ∀ (L : List ℝ), L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
                  intro L; induction L with
                  | nil => intro _ _ hr; cases hr
                  | cons u rest ih =>
                    cases rest with
                    | nil => intro _ _ hr; cases hr
                    | cons v tail =>
                      intro hpw r hr z hz
                      have hpw_c := List.pairwise_cons.mp hpw
                      simp only [gridCells, List.mem_cons] at hr
                      rcases hr with rfl | hr'
                      · rcases List.mem_cons.mp hz with rfl | hz'
                        · exact Or.inl le_rfl
                        · rcases List.mem_cons.mp hz' with rfl | hz''
                          · exact Or.inr le_rfl
                          · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
                      · rcases List.mem_cons.mp hz with rfl | hz'
                        · have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) → r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                            intro h M; induction M generalizing h with
                            | nil => intro _ hm; cases hm
                            | cons w ts iht =>
                              intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                              rcases hm with heq | hm'
                              · exact (congrArg Prod.fst heq).symm.le
                              · exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                                  (iht w (List.pairwise_cons.mp hp').2 hm')
                          exact Or.inl (le_of_lt (lt_of_lt_of_le (hpw_c.1 v (by simp)) (hge v tail hpw_c.2 hr')))
                        · exact ih hpw_c.2 r hr' z hz'
                intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T).pairwise) p hpG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
              have hmem_pair : ∀ (L : List ℝ) (r : ℝ × ℝ), r ∈ gridCells a b L → r.1 ∈ L ∧ r.2 ∈ L := by
                intro L; induction L with
                | nil => intro _ hr; cases hr
                | cons u rest ih => cases rest with
                  | nil => intro _ hr; cases hr
                  | cons v tail =>
                    intro r hr; simp only [gridCells, List.mem_cons] at hr
                    rcases hr with rfl | hr'; exact ⟨by simp, by simp⟩
                    have := ih r hr'; exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
              have hq12 := hmem_pair _ q (hs2 q hq)
              exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr ⟨q, List.mem_dedup.mpr hq,
                (hno_mid q.1 (Finset.mem_union_right _ ((Finset.mem_sort (· ≤ ·)).mp hq12.1))).resolve_right (by linarith),
                (hno_mid q.2 (Finset.mem_union_right _ ((Finset.mem_sort (· ≤ ·)).mp hq12.2))).resolve_left (by linarith)⟩⟩, hpt, htp⟩
            · rintro ⟨p, hp, hpt, htp⟩
              obtain ⟨q, hq, h1, h2⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
              exact ⟨q, List.mem_dedup.mp hq, lt_of_le_of_lt h1 hpt, le_trans htp h2⟩
      have hunion_eq : setOfCells a b hab hA1 c1 ∪ setOfCells a b hab hA2 c2 =
          setOfCells a b hab (hA1 || hA2) f12 := by
        rw [h1_eq, h2_eq]
        ext x; simp only [setOfCells, Set.mem_union, Set.mem_iUnion, f1, f2, f12, List.mem_filter, decide_eq_true_eq]
        cases hA1 <;> cases hA2 <;> simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
          Set.mem_empty_iff_false, false_or]
        · constructor
          · rintro (⟨p, ⟨hp, h1⟩, hx⟩ | ⟨p, ⟨hp, h2⟩, hx⟩)
            · exact ⟨p, ⟨hp, Or.inl h1⟩, hx⟩
            · exact ⟨p, ⟨hp, Or.inr h2⟩, hx⟩
          · rintro ⟨p, ⟨hp, h1 | h2⟩, hx⟩
            · exact Or.inl ⟨p, ⟨hp, h1⟩, hx⟩
            · exact Or.inr ⟨p, ⟨hp, h2⟩, hx⟩
        · constructor
          · rintro (⟨p, ⟨hp, h1⟩, hx⟩ | hxA | ⟨p, ⟨hp, h2⟩, hx⟩)
            · exact Or.inr ⟨p, ⟨hp, Or.inl h1⟩, hx⟩
            · exact Or.inl hxA
            · exact Or.inr ⟨p, ⟨hp, Or.inr h2⟩, hx⟩
          · rintro (hxA | ⟨p, ⟨hp, h1 | h2⟩, hx⟩)
            · exact Or.inr (Or.inl hxA)
            · exact Or.inl ⟨p, ⟨hp, h1⟩, hx⟩
            · exact Or.inr (Or.inr ⟨p, ⟨hp, h2⟩, hx⟩)
        · constructor
          · rintro ((hxA | ⟨p, ⟨hp, h1⟩, hx⟩) | ⟨p, ⟨hp, h2⟩, hx⟩)
            · exact Or.inl hxA
            · exact Or.inr ⟨p, ⟨hp, Or.inl h1⟩, hx⟩
            · exact Or.inr ⟨p, ⟨hp, Or.inr h2⟩, hx⟩
          · rintro (hxA | ⟨p, ⟨hp, h1 | h2⟩, hx⟩)
            · exact Or.inl (Or.inl hxA)
            · exact Or.inl (Or.inr ⟨p, ⟨hp, h1⟩, hx⟩)
            · exact Or.inr ⟨p, ⟨hp, h2⟩, hx⟩
        · constructor
          · rintro ((hxA | ⟨p, ⟨hp, h1⟩, hx⟩) | (hxA | ⟨p, ⟨hp, h2⟩, hx⟩))
            · exact Or.inl hxA
            · exact Or.inr ⟨p, ⟨hp, Or.inl h1⟩, hx⟩
            · exact Or.inl hxA
            · exact Or.inr ⟨p, ⟨hp, Or.inr h2⟩, hx⟩
          · rintro (hxA | ⟨p, ⟨hp, h1 | h2⟩, hx⟩)
            · exact Or.inl (Or.inl hxA)
            · exact Or.inl (Or.inr ⟨p, ⟨hp, h1⟩, hx⟩)
            · exact Or.inr (Or.inr ⟨p, ⟨hp, h2⟩, hx⟩)
      have hdisj_f : ∀ p ∈ G, ¬ ((∃ q ∈ c1.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧ (∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2)) := by
        intro p hp ⟨h1, h2⟩
        have hb' := gridCells_mem_bounds ((Finset.sortedLT_sort T).pairwise)
          (fun z hz => hTI z ((Finset.mem_sort (· ≤ ·)).mp hz)) hp
        let x : Set.Icc a b := ⟨p.2, ⟨le_trans hb'.1 (le_of_lt hb'.2.1), hb'.2.2⟩⟩
        have hx1 : x ∈ setOfCells a b hab hA1 f1 :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true_eq.mpr h1⟩, ⟨hb'.2.1, le_rfl⟩⟩)
        have hx2 : x ∈ setOfCells a b hab hA2 f2 :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true_eq.mpr h2⟩, ⟨hb'.2.1, le_rfl⟩⟩)
        rw [← h1_eq] at hx1; rw [← h2_eq] at hx2
        exact Set.disjoint_left.mp hdisj hx1 hx2
      have hsum_add : cellSum F f12 = cellSum F f1 + cellSum F f2 := by
        have haux : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p ∈ G) →
            cellSum F (L.filter fun p => (∃ q ∈ c1.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2)) =
            cellSum F (L.filter fun p => ∃ q ∈ c1.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2) +
            cellSum F (L.filter fun p => ∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2) := by
          intro L; induction L with
          | nil => intro _; simp [cellSum]
          | cons p ps ih =>
            intro hL; have hrec := ih fun w hw => hL w (List.mem_cons_of_mem _ hw)
            simp only [List.filter_cons]
            by_cases hp1 : ∃ q ∈ c1.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2
            · have hp2 : ¬ ∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2 := fun h => hdisj_f p (hL p (by simp)) ⟨hp1, h⟩
              simp only [hp1, hp2, or_false, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                cellSum, List.map_cons, List.sum_cons] at hrec ⊢; linarith [hrec]
            · by_cases hp2 : ∃ q ∈ c2.dedup, q.1 ≤ p.1 ∧ p.2 ≤ q.2
              · simp only [hp1, hp2, or_true, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                  cellSum, List.map_cons, List.sum_cons] at hrec ⊢; linarith
              · simp only [hp1, hp2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte] at hrec ⊢; exact hrec
        exact haux G fun _ h => h
      rw [hunion_eq, h1_eq, h2_eq,
          stieltjesPreMeasureVal_eq hab (Finset.mem_union_left _ ha1) (Finset.mem_union_left _ hb1) hTI
            (fun p hp => (List.mem_filter.mp hp).1) (hG_nd.filter _),
          stieltjesPreMeasureVal_eq hab (Finset.mem_union_left _ ha1) (Finset.mem_union_left _ hb1) hTI
            (fun p hp => (List.mem_filter.mp hp).1) (hG_nd.filter _),
          stieltjesPreMeasureVal_eq hab (Finset.mem_union_left _ ha1) (Finset.mem_union_left _ hb1) hTI
            (fun p hp => (List.mem_filter.mp hp).1) (hG_nd.filter _),
          hsum_add]
      have h1nn := cellSum_nonneg (cells := f1) hF.1 hTI fun p hp => (List.mem_filter.mp hp).1
      have h2nn := cellSum_nonneg (cells := f2) hF.1 hTI fun p hp => (List.mem_filter.mp hp).1
      rw [ofReal_of_nonneg (add_nonneg h1nn h2nn), ofReal_of_nonneg h1nn, ofReal_of_nonneg h2nn]
      rfl
    have hfin_add : ∀ s : Finset ℕ, (⋃ n ∈ s, E n) ∈ (stieltjesAlgebra a b hab).sets →
        stieltjesPreMeasureVal hab F (⋃ n ∈ s, E n) = ∑ n ∈ s, stieltjesPreMeasureVal hab F (E n) := fun s => by
      induction s using Finset.induction with
      | empty =>
        intro _; simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, Finset.sum_empty]
        have h := stieltjesPreMeasureVal_eq (F := F) hab (T := {a, b}) (by simp) (by simp)
          (fun t ht => by
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact ⟨le_rfl, le_of_lt hab⟩
            · rw [Finset.mem_singleton.mp ht']; exact ⟨le_of_lt hab, le_rfl⟩)
          (hasA := false) (cells := []) (fun _ hp => by cases hp) List.nodup_nil
        simpa [setOfCells, cellSum, ofReal_zero_rn, zero_def] using h
      | insert k s hk ih =>
        intro _
        have hU_eq : (⋃ n ∈ insert k s, E n) = E k ∪ ⋃ n ∈ s, E n := by ext x; simp
        have hsm : (⋃ n ∈ s, E n) ∈ (stieltjesAlgebra a b hab).sets := by
          have hall : ∀ t : Finset ℕ, (⋃ n ∈ t, E n) ∈ (stieltjesAlgebra a b hab).sets := fun t => by
            induction t using Finset.induction with
            | empty => simpa using (stieltjesAlgebra a b hab).compl_mem (stieltjesAlgebra a b hab).univ_mem
            | insert j t _ iht =>
              have : (⋃ n ∈ insert j t, E n) = E j ∪ ⋃ n ∈ t, E n := by ext x; simp
              rw [this]; exact (stieltjesAlgebra a b hab).union_mem (hE j) iht
          exact hall s
        have hds : Disjoint (E k) (⋃ n ∈ s, E n) := Set.disjoint_left.mpr fun x hxk hxs => by
          obtain ⟨j, hjs, hxj⟩ := Set.mem_iUnion₂.mp hxs
          exact Set.disjoint_left.mp (hd (show k ≠ j from fun e => hk (e ▸ hjs))) hxk hxj
        rw [hU_eq, hadd_two _ _ (hE k) hsm hds, ih hsm, Finset.sum_insert hk]
    have hmono_alg : ∀ A B : Set (Set.Icc a b), A ∈ (stieltjesAlgebra a b hab).sets →
        B ∈ (stieltjesAlgebra a b hab).sets → A ⊆ B →
        stieltjesPreMeasureVal hab F A ≤ stieltjesPreMeasureVal hab F B := by
      intro A B hA hB hAB
      have hBA : B \ A ∈ (stieltjesAlgebra a b hab).sets := by
        have heq : B \ A = (Bᶜ ∪ A)ᶜ := by ext x; simp [and_comm]
        rw [heq]; exact (stieltjesAlgebra a b hab).compl_mem ((stieltjesAlgebra a b hab).union_mem ((stieltjesAlgebra a b hab).compl_mem hB) hA)
      have hsp := hadd_two A (B \ A) hA hBA disjoint_sdiff_self_right
      rw [Set.union_sdiff_cancel hAB] at hsp
      rw [hsp]; exact nn_le_add_right_rn _ _
    have hle_dir : TINT_DEF_00016_extSeries (fun n => stieltjesPreMeasureVal hab F (E n)) ≤
        stieltjesPreMeasureVal hab F (⋃ n, E n) := by
      refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
      have hFm : (⋃ n ∈ Finset.range (N + 1), E n) ∈ (stieltjesAlgebra a b hab).sets := by
        induction N with
        | zero => simpa using hE 0
        | succ m ihm =>
          have : (⋃ n ∈ Finset.range (m + 2), E n) = (⋃ n ∈ Finset.range (m + 1), E n) ∪ E (m + 1) := by
            ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]; constructor
            · rintro ⟨i, hi, hxi⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | he
              exact Or.inl ⟨i, hl, hxi⟩; exact Or.inr (he ▸ hxi)
            · rintro (⟨i, hi, hxi⟩ | hx); exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩; exact ⟨m + 1, Nat.lt_succ_self _, hx⟩
          rw [this]; exact (stieltjesAlgebra a b hab).union_mem ihm (hE (m + 1))
      have hsub : (⋃ n ∈ Finset.range (N + 1), E n) ⊆ ⋃ n, E n := fun x hx =>
        let ⟨n, _, hxn⟩ := Set.mem_iUnion₂.mp hx; Set.mem_iUnion.mpr ⟨n, hxn⟩
      unfold TINT_DEF_00016_partialSum
      rw [← hfin_add (Finset.range (N + 1)) hFm]
      exact hmono_alg _ _ hFm hU hsub
    have hge_dir : stieltjesPreMeasureVal hab F (⋃ n, E n) ≤
        TINT_DEF_00016_extSeries (fun n => stieltjesPreMeasureVal hab F (E n)) := by
      -- Descomponer `⋃ n, E n` en sus finitas celdas `(u, v] ∈ c0.dedup`, intersectar `E k` con cada celda y sumar!
      obtain ⟨T0, ha0, hb0, hTI0, hA0, c0, hs0, hUeq⟩ := hU
      have hU_eq_d : setOfCells a b hab hA0 c0 = setOfCells a b hab hA0 c0.dedup := by
        ext x; simp [setOfCells, List.mem_dedup]
      have hval_U := stieltjesPreMeasureVal_eq (F := F) hab ha0 hb0 hTI0 (hasA := hA0)
        (fun p hp => hs0 p (List.mem_dedup.mp hp)) (List.nodup_dedup _)
      have hcell_sub : ∀ (p : ℝ × ℝ), p ∈ c0.dedup →
          ofReal (F p.2 - F p.1) ≤
            TINT_DEF_00016_extSeries (fun k => stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2)) := by
        intro p hp
        have hpb := gridCells_mem_bounds ((Finset.sortedLT_sort T0).pairwise)
          (fun z hz => hTI0 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs0 p (List.mem_dedup.mp hp))
        have hpos_p : 0 ≤ F p.2 - F p.1 := sub_nonneg.mpr
          (hF.1 ⟨hpb.1, le_trans (le_of_lt hpb.2.1) hpb.2.2⟩ ⟨le_trans hpb.1 (le_of_lt hpb.2.1), hpb.2.2⟩ (le_of_lt hpb.2.1))
        have hcov_p : iocSub a b p.1 p.2 ⊆ ⋃ k, (E k ∩ iocSub a b p.1 p.2) := fun x hx => by
          have hxU : x ∈ ⋃ k, E k := hUeq.symm ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨p, List.mem_dedup.mp hp, hx⟩)
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
          exact Set.mem_iUnion.mpr ⟨k, hxk, hx⟩
        have hpi_alg : iocSub a b p.1 p.2 ∈ (stieltjesAlgebra a b hab).sets := by
          have hmem : iocSub a b p.1 p.2 ∈ (TINT_DEF_00017_generateSigmaAlgebra (stieltjesAlgebra a b hab).sets).sets := by
            rw [generateSigma_stieltjesAlgebra_eq]; exact fun _ hM => hM (Or.inr ⟨p.1, p.2, hpb.1, hpb.2.1, hpb.2.2, rfl⟩)
          let T' : Finset ℝ := {a, p.1, p.2, b}
          have hTI' : ∀ t ∈ T', t ∈ Set.Icc a b := fun t ht => by
            simp only [T', Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl
            · exact ⟨le_rfl, le_of_lt hab⟩
            · exact ⟨hpb.1, le_trans (le_of_lt hpb.2.1) hpb.2.2⟩
            · exact ⟨le_trans hpb.1 (le_of_lt hpb.2.1), hpb.2.2⟩
            · exact ⟨le_of_lt hab, le_rfl⟩
          let G' := gridCells a b (T'.sort (· ≤ ·))
          refine ⟨T', by simp [T'], by simp [T'], hTI', false, G'.filter (fun q => p.1 ≤ q.1 ∧ q.2 ≤ p.2),
            fun q hq => (List.mem_filter.mp hq).1, ?_⟩
          ext ⟨t, hta, htb⟩
          simp only [setOfCells, Bool.false_eq_true, ↓reduceIte, Set.empty_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2⟩
            have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
                ∃ q ∈ gridCells a b L, q.1 < t ∧ t ≤ q.2 := by
              intro L; induction L with
              | nil => intro _ _ hx; cases hx
              | cons u rest ih => cases rest with
                | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
                | cons v tail =>
                  intro hpw x hx hxt y hy hty; have hpw_c := List.pairwise_cons.mp hpw
                  by_cases htv : t ≤ v
                  · by_cases hut : u < t; exact ⟨(u, v), by simp [gridCells], hut, htv⟩
                    · exfalso; rcases List.mem_cons.mp hx with rfl | hx'; exact hut hxt; linarith [hpw_c.1 x hx']
                  · push Not at htv
                    have hyv : y ∈ v :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 v (by simp)) htv)); exact h
                    obtain ⟨q, hq, hqt, htq⟩ := ih hpw_c.2 v (by simp) htv y hyv hty
                    exact ⟨q, by simp [gridCells, hq], hqt, htq⟩
            obtain ⟨q, hqG, hqt, htq⟩ := hstep _ ((Finset.sortedLT_sort T').pairwise)
              p.1 ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T'])) h1
              p.2 ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T'])) h2
            have hno_mid : ∀ z ∈ T', z ≤ q.1 ∨ q.2 ≤ z := by
              have hstep2 : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
                intro L; induction L with
                | nil => intro _ _ hr; cases hr
                | cons u rest ih => cases rest with
                  | nil => intro _ _ hr; cases hr
                  | cons v tail =>
                    intro hpw r hr z hz; have hpw_c := List.pairwise_cons.mp hpw
                    simp only [gridCells, List.mem_cons] at hr
                    rcases hr with rfl | hr'
                    · rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inl le_rfl
                      · rcases List.mem_cons.mp hz' with rfl | hz''; exact Or.inr le_rfl
                        exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
                    · rcases List.mem_cons.mp hz with rfl | hz'
                      · left
                        have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                            r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                          intro h M; induction M generalizing h with
                          | nil => intro _ hm; cases hm
                          | cons w ts iht =>
                            intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                            rcases hm with rfl | hm'; exact le_rfl
                            exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                              (iht w (List.pairwise_cons.mp hp').2 hm')
                        exact le_trans (le_of_lt (hpw_c.1 v (by simp))) (hge v tail hpw_c.2 hr')
                      · exact ih hpw_c.2 r hr' z hz'
              intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T').pairwise) q hqG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
            exact ⟨q, List.mem_filter.mpr ⟨hqG, decide_eq_true_eq.mpr
              ⟨(hno_mid p.1 (by simp [T'])).resolve_right (by linarith),
               (hno_mid p.2 (by simp [T'])).resolve_left (by linarith)⟩⟩, hqt, htq⟩
          · rintro ⟨q, hq, h1, h2⟩
            have ⟨h3, h4⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hq).2
            exact ⟨lt_of_le_of_lt h3 h1, le_trans h2 h4⟩
        let Fk : ℕ → Set (Set.Icc a b) := fun k => E k ∩ iocSub a b p.1 p.2
        have hFk_alg : ∀ k, Fk k ∈ (stieltjesAlgebra a b hab).sets := fun k => by
          have heq : Fk k = ((E k)ᶜ ∪ (iocSub a b p.1 p.2)ᶜ)ᶜ := by ext x; simp [Fk]
          rw [heq]; exact (stieltjesAlgebra a b hab).compl_mem ((stieltjesAlgebra a b hab).union_mem
            ((stieltjesAlgebra a b hab).compl_mem (hE k)) ((stieltjesAlgebra a b hab).compl_mem hpi_alg))
        rw [ofReal_of_nonneg hpos_p]
        rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun k => stieltjesPreMeasureVal hab F (Fk k)))) with hlt | hinf
        · obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
          rw [hLeq]; show F p.2 - F p.1 ≤ L
          have hfin_k : ∀ k, stieltjesPreMeasureVal hab F (Fk k) < posInf := fun k => by
            obtain ⟨Tk, hak, hbk, hTIk, hAk, ck, hsk, hEqk⟩ := hFk_alg k
            rw [hEqk, show setOfCells a b hab hAk ck = setOfCells a b hab hAk ck.dedup by ext x; simp [setOfCells, List.mem_dedup],
                stieltjesPreMeasureVal_eq hab hak hbk hTIk (fun q hq => hsk q (List.mem_dedup.mp hq)) (List.nodup_dedup _),
                ofReal_of_nonneg (cellSum_nonneg hF.1 hTIk fun q hq => hsk q (List.mem_dedup.mp hq))]
            exact finite_lt_posInf _ _
          have hsm : Summable (fun k => (stieltjesPreMeasureVal hab F (Fk k)).toReal) :=
            summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) (c := L) fun N => by
              cases N with
              | zero => simp [hL]
              | succ N =>
                have hle := TINT_DEF_00016_partialSum_le_extSeries (fun k => stieltjesPreMeasureVal hab F (Fk k)) N
                rw [hLeq] at hle
                have hfeq : (fun k => stieltjesPreMeasureVal hab F (Fk k)) =
                    fun k => finite (stieltjesPreMeasureVal hab F (Fk k)).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) :=
                  funext fun k => by obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_k k); simp [hr]
                rw [hfeq, partialSum_fin_eq (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) N] at hle; exact hle
          have htsum_eq : ∑' k, (stieltjesPreMeasureVal hab F (Fk k)).toReal = L := by
            have hfeq : (fun k => stieltjesPreMeasureVal hab F (Fk k)) =
                fun k => finite (stieltjesPreMeasureVal hab F (Fk k)).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) :=
              funext fun k => by obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_k k); simp [hr]
            have h1 := extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) hsm.hasSum
            rw [← hfeq, hLeq] at h1
            exact (congrArg TINT_DEF_00015_NNExtReal.toReal h1).symm
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨δ0, hδ0, hδ0p⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF.2 p.1 ⟨hpb.1, lt_of_lt_of_le hpb.2.1 hpb.2.2⟩) (ε / 2) (by linarith)
          let δ := min (δ0 / 2) ((p.2 - p.1) / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          have hδ_lt : p.1 + δ < p.2 := by linarith [min_le_right (δ0 / 2) ((p.2 - p.1) / 2)]
          have hFδ : F (p.1 + δ) - F p.1 < ε / 2 := by
            have hd := hδ0p (show p.1 + δ ∈ Set.Ioi p.1 by simp [hδ_pos]) (by
              rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos hδ_pos]
              linarith [min_le_left (δ0 / 2) ((p.2 - p.1) / 2)])
            rw [Real.dist_eq] at hd; linarith [le_abs_self (F (p.1 + δ) - F p.1)]
          -- Elegir una única representación sin duplicados para cada `F_k`
          choose Tk hak hbk hTIk hAk ck hsk hEqk using hFk_alg
          let csk : ℕ → List (ℝ × ℝ) := fun k => (ck k).dedup
          have hcsk_bd : ∀ k (q : ℝ × ℝ), q ∈ csk k → a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b := fun k q hq =>
            gridCells_mem_bounds ((Finset.sortedLT_sort (Tk k)).pairwise)
              (fun z hz => hTIk k z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hsk k q (List.mem_dedup.mp hq))
          have hcsk_sum : ∀ k, cellSum F (csk k) = (stieltjesPreMeasureVal hab F (Fk k)).toReal := fun k => by
            have h1 := stieltjesPreMeasureVal_eq (F := F) hab (hak k) (hbk k) (hTIk k) (hasA := hAk k)
              (fun q hq => hsk k q (List.mem_dedup.mp hq)) (List.nodup_dedup _)
            have h2 : setOfCells a b hab (hAk k) (csk k) = Fk k := by
              rw [hEqk k]; ext x; simp [setOfCells, csk, List.mem_dedup]
            rw [h2, ofReal_of_nonneg (cellSum_nonneg hF.1 (hTIk k) fun q hq => hsk k q (List.mem_dedup.mp hq))] at h1
            exact (congrArg TINT_DEF_00015_NNExtReal.toReal h1).symm
          have hw_ex : ∀ (k : ℕ) (j : Fin (csk k).length),
              let q := (csk k).get j
              ∃ w : ℝ, q.2 ≤ w ∧ w ≤ b ∧ (q.2 < b → q.2 < w) ∧
                F w - F q.2 < ε / ((2 : ℝ) ^ (k + 2) * ((csk k).length + 1 : ℝ)) := fun k j => by
            let q := (csk k).get j
            have hq := hcsk_bd k q (List.get_mem _ _)
            by_cases hqb : q.2 < b
            · obtain ⟨η, hη, hηp⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF.2 q.2 ⟨le_trans hq.1 (le_of_lt hq.2.1), hqb⟩)
                (ε / ((2 : ℝ) ^ (k + 2) * ((csk k).length + 1 : ℝ))) (by positivity)
              let w := min b (q.2 + η / 2)
              have hqw : q.2 < w := lt_min hqb (by linarith)
              refine ⟨w, le_of_lt hqw, min_le_left _ _, fun _ => hqw, ?_⟩
              have hd := hηp (show w ∈ Set.Ioi q.2 from hqw) (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqw)]; linarith [min_le_right b (q.2 + η / 2)])
              rw [Real.dist_eq] at hd; linarith [le_abs_self (F w - F q.2)]
            · have hqeq : q.2 = b := le_antisymm hq.2.2 (le_of_not_gt hqb)
              exact ⟨b, le_of_eq hqeq, le_rfl, fun h => absurd h hqb, by rw [hqeq, sub_self]; positivity⟩
          choose wk hwk_ge hwk_le hwk_lt hwk_bd using hw_ex
          let ι := Σ k : ℕ, Fin (csk k).length
          let openOf : ι → Set ℝ := fun ⟨k, j⟩ =>
            let q := (csk k).get j
            if q.2 < b then Set.Ioo q.1 (wk k j) else Set.Ioo q.1 (b + 1)
          have hcov_Icc : Set.Icc (p.1 + δ) p.2 ⊆ ⋃ i : ι, openOf i := fun t ht => by
            have ht_in := hcov_p (show (⟨t, ⟨le_trans hpb.1 (by linarith [ht.1]), le_trans ht.2 hpb.2.2⟩⟩ : Set.Icc a b) ∈ iocSub a b p.1 p.2 from
              ⟨lt_of_lt_of_le (lt_add_of_pos_right p.1 hδ_pos) ht.1, ht.2⟩)
            obtain ⟨k, htk⟩ := Set.mem_iUnion.mp ht_in
            have htk' : (⟨t, ⟨le_trans hpb.1 (by linarith [ht.1]), le_trans ht.2 hpb.2.2⟩⟩ : Set.Icc a b) ∈ Fk k := htk
            rw [hEqk k] at htk'
            have ht_ne_a : t ≠ a := by linarith [ht.1, hpb.1]
            have hnotA : (⟨t, ⟨le_trans hpb.1 (by linarith [ht.1]), le_trans ht.2 hpb.2.2⟩⟩ : Set.Icc a b) ∉ leftAtom a b hab :=
              fun h => ht_ne_a (congrArg Subtype.val h)
            have hmem_c : ∃ q ∈ csk k, q.1 < t ∧ t ≤ q.2 := by
              rcases htk' with hl | hr
              · cases hAk k <;> simp_all
              · obtain ⟨q, hq, hqt, htq⟩ := Set.mem_iUnion₂.mp hr
                exact ⟨q, List.mem_dedup.mpr hq, hqt, htq⟩
            obtain ⟨q, hq, hqt, htq⟩ := hmem_c
            obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
            refine Set.mem_iUnion.mpr ⟨⟨k, j⟩, ?_⟩
            dsimp only [openOf]
            split_ifs with hqb
            · exact ⟨hqt, lt_of_le_of_lt htq (hwk_lt k j hqb)⟩
            · exact ⟨hqt, by linarith [ht.2, hpb.2.2]⟩
          obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover openOf
            (fun ⟨k, j⟩ => by dsimp only [openOf]; split_ifs <;> exact isOpen_Ioo) hcov_Icc
          let Ilist : List (ℝ × ℝ) := S.toList.map fun i => ((csk i.1).get i.2 |>.1, wk i.1 i.2)
          have hI_bd : ∀ q ∈ Ilist, a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b := by
            intro q hq; obtain ⟨⟨k, j⟩, _, rfl⟩ := List.mem_map.mp hq
            have h := hcsk_bd k ((csk k).get j) (List.get_mem (csk k) j)
            exact ⟨h.1, le_trans (le_of_lt h.2.1) (hwk_ge k j), hwk_le k j⟩
          have hI_cov : ∀ t ∈ Set.Icc (p.1 + δ) p.2, ∃ q ∈ Ilist, q.1 < t ∧ (t < q.2 ∨ (q.2 = b ∧ t = b)) := by
            intro t ht
            obtain ⟨⟨k, j⟩, hiS, hti⟩ := Set.mem_iUnion₂.mp (hS_cov ht)
            refine ⟨((csk k).get j |>.1, wk k j), List.mem_map.mpr ⟨⟨k, j⟩, Finset.mem_toList.mpr hiS, rfl⟩, ?_⟩
            dsimp only [openOf] at hti
            split_ifs at hti with hqb
            · exact ⟨hti.1, Or.inl hti.2⟩
            · have hqeq : ((csk k).get j).2 = b := le_antisymm (hcsk_bd k _ (List.get_mem _ _)).2.2 (le_of_not_gt hqb)
              have hweq : wk k j = b := le_antisymm (hwk_le k j) (hqeq ▸ hwk_ge k j)
              refine ⟨hti.1, ?_⟩
              rcases lt_or_eq_of_le (le_trans ht.2 hpb.2.2) with hlt' | heq'
              · exact Or.inl (hweq ▸ hlt')
              · exact Or.inr ⟨hweq, heq'⟩
          have hhb := finite_open_cover_bound hF.1 (le_trans hpb.1 (le_of_lt (by linarith)))
            (le_of_lt hδ_lt) hpb.2.2 Ilist hI_bd hI_cov
          -- Acotar `cellSum F Ilist` por `∑_{k ∈ K} (cellSum F (csk k) + ε/2^{k+2}) ≤ L + ε/2`
          let K : Finset ℕ := S.image Sigma.fst
          have hI_sum_eq : cellSum F Ilist = ∑ i ∈ S, (F (wk i.1 i.2) - F ((csk i.1).get i.2).1) := by
            simp [cellSum, Ilist, List.map_map]
          have hle_split : ∑ i ∈ S, (F (wk i.1 i.2) - F ((csk i.1).get i.2).1) ≤
              ∑ k ∈ K, ((stieltjesPreMeasureVal hab F (Fk k)).toReal + ε / (2 : ℝ) ^ (k + 2)) := by
            calc ∑ i ∈ S, (F (wk i.1 i.2) - F ((csk i.1).get i.2).1)
                ≤ ∑ k ∈ K, ∑ j : Fin (csk k).length, (F (wk k j) - F ((csk k).get j).1) := by
                  have hsub : S ⊆ K.sigma (fun k => (Finset.univ : Finset (Fin (csk k).length))) :=
                    fun ⟨k, j⟩ hi => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ j⟩
                  rw [← Finset.sum_sigma K (fun k => (Finset.univ : Finset (Fin (csk k).length)))
                    (fun i => F (wk i.1 i.2) - F ((csk i.1).get i.2).1)]
                  have hnn_term : ∀ (k : ℕ) (j : Fin (csk k).length), 0 ≤ F (wk k j) - F ((csk k).get j).1 :=
                    fun k j =>
                      let h := hcsk_bd k _ (List.get_mem _ _)
                      let hle1 : ((csk k).get j).1 ≤ wk k j := le_trans (le_of_lt h.2.1) (hwk_ge k j)
                      sub_nonneg.mpr (hF.1 ⟨h.1, le_trans (le_of_lt h.2.1) h.2.2⟩ ⟨le_trans h.1 hle1, hwk_le k j⟩ hle1)
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn_term i.1 i.2
              _ ≤ ∑ k ∈ K, ((stieltjesPreMeasureVal hab F (Fk k)).toReal + ε / (2 : ℝ) ^ (k + 2)) :=
                  Finset.sum_le_sum fun k _ => by
                    have h1 : ∑ j : Fin (csk k).length, (F (wk k j) - F ((csk k).get j).1) =
                        (∑ j : Fin (csk k).length, (F ((csk k).get j).2 - F ((csk k).get j).1)) +
                        ∑ j : Fin (csk k).length, (F (wk k j) - F ((csk k).get j).2) := by
                      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
                    have h2 : ∑ j : Fin (csk k).length, (F ((csk k).get j).2 - F ((csk k).get j).1) =
                        cellSum F (csk k) := by
                      rw [cellSum, ← List.sum_ofFn]; congr 1
                      exact List.ext_get (by simp) fun j _ _ => by simp
                    have h3 : ∑ j : Fin (csk k).length, (F (wk k j) - F ((csk k).get j).2) ≤
                        ε / (2 : ℝ) ^ (k + 2) := by
                      calc ∑ j : Fin (csk k).length, (F (wk k j) - F ((csk k).get j).2)
                          ≤ ∑ _j : Fin (csk k).length, ε / ((2 : ℝ) ^ (k + 2) * ((csk k).length + 1 : ℝ)) :=
                            Finset.sum_le_sum fun j _ => le_of_lt (hwk_bd k j)
                        _ = ((csk k).length : ℝ) * (ε / ((2 : ℝ) ^ (k + 2) * ((csk k).length + 1 : ℝ))) := by
                            simp
                        _ ≤ ε / (2 : ℝ) ^ (k + 2) := by
                            have hd_pos : 0 < (2 : ℝ) ^ (k + 2) * ((csk k).length + 1 : ℝ) := by positivity
                            rw [mul_div_assoc', div_le_div_iff₀ hd_pos (by positivity)]
                            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 2) by positivity]
                    rw [h1, h2, hcsk_sum k]; linarith
          have hK_bd : ∑ k ∈ K, ((stieltjesPreMeasureVal hab F (Fk k)).toReal + ε / (2 : ℝ) ^ (k + 2)) ≤ L + ε / 2 := by
            rw [Finset.sum_add_distrib]
            have h1 : ∑ k ∈ K, (stieltjesPreMeasureVal hab F (Fk k)).toReal ≤ L :=
              htsum_eq ▸ hsm.sum_le_tsum K (fun _ _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _)
            have hg : HasSum (fun k : ℕ => ε / (2 : ℝ) ^ (k + 2)) (ε / 2) := by
              have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (ε / 4)
              have hv : ε / 4 * (1 - 1 / 2)⁻¹ = ε / 2 := by ring
              rw [hv] at h0
              exact h0.congr_fun fun k => by rw [pow_add, one_div_pow]; ring
            have h2 : ∑ k ∈ K, ε / (2 : ℝ) ^ (k + 2) ≤ ε / 2 :=
              hg.tsum_eq ▸ hg.summable.sum_le_tsum K (fun _ _ => by positivity)
            linarith
          linarith
        · rw [hinf]; exact le_posInf _
      -- Sumar `hcell_sub` sobre las finitas celdas disjuntas `p ∈ c0.dedup`
      rw [hUeq, hU_eq_d, hval_U]
      have hcell_sum_le : ofReal (cellSum F c0.dedup) ≤
          ∑ p ∈ c0.dedup.toFinset, TINT_DEF_00016_extSeries (fun k => stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2)) := by
        have h1 : ofReal (cellSum F c0.dedup) = ∑ p ∈ c0.dedup.toFinset, ofReal (F p.2 - F p.1) := by
          have haux : ∀ (L : List (ℝ × ℝ)), L.Nodup → (∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) →
              ofReal (cellSum F L) = ∑ p ∈ L.toFinset, ofReal (F p.2 - F p.1) := by
            intro L; induction L with
            | nil => intro _ _; simp [cellSum, zero_def]
            | cons q qs ih =>
              intro hnd hL
              obtain ⟨hnot, hqnd⟩ := List.nodup_cons.mp hnd
              have hq := hL q (by simp)
              have hq_nn : 0 ≤ F q.2 - F q.1 := sub_nonneg.mpr
                (hF.1 ⟨hq.1, le_trans (le_of_lt hq.2.1) hq.2.2⟩ ⟨le_trans hq.1 (le_of_lt hq.2.1), hq.2.2⟩ (le_of_lt hq.2.1))
              have hqs_nn : 0 ≤ cellSum F qs := by
                clear ih hnd hnot hqnd; induction qs with
                | nil => simp [cellSum]
                | cons r rs ihr =>
                  have hr := hL r (by simp)
                  have h1' : 0 ≤ F r.2 - F r.1 := sub_nonneg.mpr (hF.1 ⟨hr.1, le_trans (le_of_lt hr.2.1) hr.2.2⟩ ⟨le_trans hr.1 (le_of_lt hr.2.1), hr.2.2⟩ (le_of_lt hr.2.1))
                  have h2' := ihr (fun w hw => hL w (by simp at hw ⊢; rcases hw with rfl | h'; exact Or.inl rfl; exact Or.inr (Or.inr h')))
                  simp only [cellSum, List.map_cons, List.sum_cons] at h2' ⊢; linarith
              rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnot),
                  ← ih hqnd (fun w hw => hL w (List.mem_cons_of_mem _ hw))]
              simp only [cellSum, List.map_cons, List.sum_cons,
                ofReal_of_nonneg hq_nn]
              exact ext_finite (by dsimp only [cellSum] at hq_nn hqs_nn; rw [max_eq_left (add_nonneg hq_nn hqs_nn), max_eq_left hqs_nn])
          exact haux c0.dedup (List.nodup_dedup _) fun p hp =>
            gridCells_mem_bounds ((Finset.sortedLT_sort T0).pairwise) (fun z hz => hTI0 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs0 p (List.mem_dedup.mp hp))
        rw [h1]
        have hsum_mono_nn : ∀ {α : Type} (s : Finset α) (f g : α → TINT_DEF_00015_NNExtReal),
            (∀ x ∈ s, f x ≤ g x) → ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
          intro α s f g hfg; classical
          induction s using Finset.induction with
          | empty => simp
          | insert x xs hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            have h1' := hfg x (Finset.mem_insert_self x xs)
            have h2' := ih fun y hy => hfg y (Finset.mem_insert_of_mem hy)
            cases hf1 : f x with
            | posInf => rw [hf1] at h1'; rw [le_antisymm (le_posInf _) h1']; change posInf + _ ≤ posInf + _; rw [show posInf + ∑ y ∈ xs, g y = posInf by cases (∑ y ∈ xs, g y) <;> rfl]; exact le_posInf _
            | finite rf hrf =>
              cases hg1 : g x with
              | posInf => change _ ≤ posInf + _; rw [show posInf + ∑ y ∈ xs, g y = posInf by cases (∑ y ∈ xs, g y) <;> rfl]; exact le_posInf _
              | finite rg hrg =>
                cases hf2 : ∑ y ∈ xs, f y with
                | posInf => rw [hf2] at h2'; rw [le_antisymm (le_posInf _) h2']; change _ + posInf ≤ _ + posInf; rw [show finite rg hrg + posInf = posInf by rfl]; exact le_posInf _
                | finite sf hsf =>
                  cases hg2 : ∑ y ∈ xs, g y with
                  | posInf => change _ ≤ _ + posInf; rw [show finite rg hrg + posInf = posInf by rfl]; exact le_posInf _
                  | finite sg hsg =>
                    rw [hf1, hg1] at h1'; rw [hf2, hg2] at h2'
                    show rf + sf ≤ rg + sg; linarith [show rf ≤ rg from h1', show sf ≤ sg from h2']
        exact hsum_mono_nn (α := ℝ × ℝ) c0.dedup.toFinset
          (fun (p : ℝ × ℝ) => ofReal (F p.2 - F p.1))
          (fun (p : ℝ × ℝ) => TINT_DEF_00016_extSeries fun k => stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2))
          (fun p hp => hcell_sub p (List.mem_toFinset.mp hp))
      have hswap : ∑ p ∈ c0.dedup.toFinset,
          TINT_DEF_00016_extSeries (fun k => stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2)) ≤
          TINT_DEF_00016_extSeries (fun k => stieltjesPreMeasureVal hab F (E k)) := by
        -- Por intercambio de suma finita y supremo monótono (partialSum)
        have hpart_le : ∀ k : ℕ,
            ∑ p ∈ c0.dedup.toFinset, stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2) ≤
              stieltjesPreMeasureVal hab F (E k) := fun k => by
          have hdisj_c0 : (c0.dedup).Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) := by
            have hg := gridCells_disjoint (a := a) (b := b) ((Finset.sortedLT_sort T0).pairwise)
            have hpw_mem : ∀ {L : List (ℝ × ℝ)} {R : ℝ × ℝ → ℝ × ℝ → Prop},
                L.Pairwise R → (∀ a₁ b₁, R a₁ b₁ → R b₁ a₁) → ∀ {x y : ℝ × ℝ}, x ∈ L → y ∈ L → x ≠ y → R x y := by
              intro L R hL hs; induction hL with
              | nil => intro _ _ hx; cases hx
              | cons ha _ ih =>
                intro x y hx hy hne
                rcases List.mem_cons.mp hx with rfl | hx'
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact absurd rfl hne
                  · exact ha y hy'
                · rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hs _ _ (ha x hx')
                  · exact ih hx' hy' hne
            have hsym : (∀ a₁ b₁, (fun r s : ℝ × ℝ => r.2 ≤ s.1 ∨ s.2 ≤ r.1) a₁ b₁ → (fun r s : ℝ × ℝ => r.2 ≤ s.1 ∨ s.2 ≤ r.1) b₁ a₁) := fun _ _ h => h.symm
            exact (List.nodup_dedup c0).pairwise_of_forall_ne fun {x} hx {y} hy hne =>
              hpw_mem hg hsym (hs0 x (List.mem_dedup.mp hx)) (hs0 y (List.mem_dedup.mp hy)) hne
          have haux : ∀ (s : Finset (ℝ × ℝ)), s ⊆ c0.dedup.toFinset →
              (⋃ p ∈ s, (E k ∩ iocSub a b p.1 p.2)) ∈ (stieltjesAlgebra a b hab).sets ∧
              ∑ p ∈ s, stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2) =
                stieltjesPreMeasureVal hab F (⋃ p ∈ s, (E k ∩ iocSub a b p.1 p.2)) := by
            intro s; induction s using Finset.induction with
            | empty =>
              intro _; refine ⟨by simpa using (stieltjesAlgebra a b hab).compl_mem (stieltjesAlgebra a b hab).univ_mem, ?_⟩
              have h := stieltjesPreMeasureVal_eq (F := F) hab (T := {a, b}) (by simp) (by simp)
                (fun t ht => by
                  rcases Finset.mem_insert.mp ht with rfl | ht'
                  · exact ⟨le_rfl, le_of_lt hab⟩
                  · rw [Finset.mem_singleton.mp ht']; exact ⟨le_of_lt hab, le_rfl⟩)
                (hasA := false) (cells := []) (fun _ hp => by cases hp) List.nodup_nil
              simpa [setOfCells, cellSum, ofReal_zero_rn, zero_def] using h.symm
            | insert q s hq ih =>
              intro hsub
              obtain ⟨hsm, hseq⟩ := ih (Finset.Subset.trans (Finset.subset_insert q s) hsub)
              have hq_mem : q ∈ c0.dedup := List.mem_toFinset.mp (hsub (Finset.mem_insert_self q s))
              have hqb := gridCells_mem_bounds ((Finset.sortedLT_sort T0).pairwise)
                (fun z hz => hTI0 z ((Finset.mem_sort (· ≤ ·)).mp hz)) (hs0 q (List.mem_dedup.mp hq_mem))
              have hqi_alg : (E k ∩ iocSub a b q.1 q.2) ∈ (stieltjesAlgebra a b hab).sets := by
                have : iocSub a b q.1 q.2 ∈ (stieltjesAlgebra a b hab).sets := by
                  let T' : Finset ℝ := {a, q.1, q.2, b}
                  have hTI' : ∀ t ∈ T', t ∈ Set.Icc a b := fun t ht => by
                    simp only [T', Finset.mem_insert, Finset.mem_singleton] at ht
                    rcases ht with rfl | rfl | rfl | rfl
                    · exact ⟨le_rfl, le_of_lt hab⟩
                    · exact ⟨hqb.1, le_trans (le_of_lt hqb.2.1) hqb.2.2⟩
                    · exact ⟨le_trans hqb.1 (le_of_lt hqb.2.1), hqb.2.2⟩
                    · exact ⟨le_of_lt hab, le_rfl⟩
                  refine ⟨T', by simp [T'], by simp [T'], hTI', false,
                    (gridCells a b (T'.sort (· ≤ ·))).filter (fun r => q.1 ≤ r.1 ∧ r.2 ≤ q.2),
                    fun r hr => (List.mem_filter.mp hr).1, ?_⟩
                  ext ⟨t, hta, htb⟩; simp only [setOfCells, Bool.false_eq_true, ↓reduceIte, Set.empty_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
                  constructor
                  · rintro ⟨h1, h2⟩
                    have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
                        ∃ r ∈ gridCells a b L, r.1 < t ∧ t ≤ r.2 := by
                      intro L; induction L with
                      | nil => intro _ _ hx; cases hx
                      | cons u rest ihr => cases rest with
                        | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
                        | cons v tail =>
                          intro hpw x hx hxt y hy hty; have hpw_c := List.pairwise_cons.mp hpw
                          by_cases htv : t ≤ v
                          · by_cases hut : u < t; exact ⟨(u, v), by simp [gridCells], hut, htv⟩
                            · exfalso; rcases List.mem_cons.mp hx with rfl | hx'; exact hut hxt; linarith [hpw_c.1 x hx']
                          · push Not at htv
                            have hyv : y ∈ v :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 v (by simp)) htv)); exact h
                            obtain ⟨r, hr, hrt, htr⟩ := ihr hpw_c.2 v (by simp) htv y hyv hty
                            exact ⟨r, by simp [gridCells, hr], hrt, htr⟩
                    obtain ⟨r, hrG, hrt, htr⟩ := hstep _ ((Finset.sortedLT_sort T').pairwise)
                      q.1 ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T'])) h1
                      q.2 ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T'])) h2
                    have hno_mid : ∀ z ∈ T', z ≤ r.1 ∨ r.2 ≤ z := by
                      have hstep2 : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ w ∈ gridCells a b L, ∀ z ∈ L, z ≤ w.1 ∨ w.2 ≤ z := by
                        intro L; induction L with
                        | nil => intro _ _ hw; cases hw
                        | cons u rest ihr => cases rest with
                          | nil => intro _ _ hw; cases hw
                          | cons v tail =>
                            intro hpw w hw z hz; have hpw_c := List.pairwise_cons.mp hpw
                            simp only [gridCells, List.mem_cons] at hw
                            rcases hw with rfl | hw'
                            · rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inl le_rfl
                              · rcases List.mem_cons.mp hz' with rfl | hz''; exact Or.inr le_rfl
                                exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
                            · rcases List.mem_cons.mp hz with rfl | hz'
                              · left
                                have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                                    w ∈ gridCells a b (h :: M) → h ≤ w.1 := by
                                  intro h M; induction M generalizing h with
                                  | nil => intro _ hm; cases hm
                                  | cons u' ts iht =>
                                    intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                                    rcases hm with rfl | hm'; exact le_rfl
                                    exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 u' (by simp)))
                                      (iht u' (List.pairwise_cons.mp hp').2 hm')
                                exact le_trans (le_of_lt (hpw_c.1 v (by simp))) (hge v tail hpw_c.2 hw')
                              · exact ihr hpw_c.2 w hw' z hz'
                      intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T').pairwise) r hrG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
                    exact ⟨r, List.mem_filter.mpr ⟨hrG, decide_eq_true_eq.mpr
                      ⟨(hno_mid q.1 (by simp [T'])).resolve_right (by linarith),
                       (hno_mid q.2 (by simp [T'])).resolve_left (by linarith)⟩⟩, hrt, htr⟩
                  · rintro ⟨r, hr, h1, h2⟩
                    have ⟨h3, h4⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hr).2
                    exact ⟨lt_of_le_of_lt h3 h1, le_trans h2 h4⟩
                have heq : E k ∩ iocSub a b q.1 q.2 = ((E k)ᶜ ∪ (iocSub a b q.1 q.2)ᶜ)ᶜ := by ext x; simp
                rw [heq]; exact (stieltjesAlgebra a b hab).compl_mem ((stieltjesAlgebra a b hab).union_mem
                  ((stieltjesAlgebra a b hab).compl_mem (hE k)) ((stieltjesAlgebra a b hab).compl_mem this))
              have hU_eq : (⋃ p ∈ insert q s, (E k ∩ iocSub a b p.1 p.2)) =
                  (E k ∩ iocSub a b q.1 q.2) ∪ ⋃ p ∈ s, (E k ∩ iocSub a b p.1 p.2) := by ext x; simp
              have hds : Disjoint (E k ∩ iocSub a b q.1 q.2) (⋃ p ∈ s, (E k ∩ iocSub a b p.1 p.2)) :=
                Set.disjoint_left.mpr fun x ⟨_, hxq⟩ hxs => by
                  obtain ⟨p, hps, _, hxp⟩ := Set.mem_iUnion₂.mp hxs
                  have hne : q ≠ p := fun e => hq (e ▸ hps)
                  have hpw_mem : ∀ {L : List (ℝ × ℝ)} {R : ℝ × ℝ → ℝ × ℝ → Prop},
                      L.Pairwise R → (∀ a₁ b₁, R a₁ b₁ → R b₁ a₁) → ∀ {x y : ℝ × ℝ}, x ∈ L → y ∈ L → x ≠ y → R x y := by
                    intro L R hL hs; induction hL with
                    | nil => intro _ _ hx; cases hx
                    | cons ha _ ih =>
                      intro x y hx hy hne
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · rcases List.mem_cons.mp hy with rfl | hy'
                        · exact absurd rfl hne
                        · exact ha y hy'
                      · rcases List.mem_cons.mp hy with rfl | hy'
                        · exact hs _ _ (ha x hx')
                        · exact ih hx' hy' hne
                  have hsym : (∀ a₁ b₁, (fun r t : ℝ × ℝ => r.2 ≤ t.1 ∨ t.2 ≤ r.1) a₁ b₁ → (fun r t : ℝ × ℝ => r.2 ≤ t.1 ∨ t.2 ≤ r.1) b₁ a₁) := fun _ _ h => h.symm
                  rcases hpw_mem hdisj_c0 hsym hq_mem (List.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hps))) hne with h | h <;> linarith [hxq.1, hxq.2, hxp.1, hxp.2]
              rw [hU_eq]; refine ⟨(stieltjesAlgebra a b hab).union_mem hqi_alg hsm, ?_⟩
              rw [Finset.sum_insert hq, hseq, hadd_two _ _ hqi_alg hsm hds]
          obtain ⟨hUm, hUeq_s⟩ := haux c0.dedup.toFinset (Finset.Subset.refl _)
          rw [hUeq_s]
          exact hmono_alg _ _ hUm (hE k) fun x hx =>
            let ⟨_, _, hxk, _⟩ := Set.mem_iUnion₂.mp hx; hxk
        have hfin_sum_ext : ∀ (s : Finset (ℝ × ℝ)),
            ∑ p ∈ s, TINT_DEF_00016_extSeries (fun k => stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2)) =
              TINT_DEF_00016_extSeries (fun k => ∑ p ∈ s, stieltjesPreMeasureVal hab F (E k ∩ iocSub a b p.1 p.2)) := by
          intro s; induction s using Finset.induction with
          | empty => simp [TINT_DEF_00016_extSeries_zero]
          | insert q s hq ih =>
            rw [Finset.sum_insert hq, ih]
            simp_rw [Finset.sum_insert hq]
            refine le_antisymm ?_ ?_
            · have h_add : ∀ a b : ℕ → TINT_DEF_00015_NNExtReal,
                  TINT_DEF_00016_extSeries a + TINT_DEF_00016_extSeries b ≤
                    TINT_DEF_00016_extSeries (fun k => a k + b k) := fun fa fb => by
                have hsingle_le : ∀ (t : Finset ℕ) (g : ℕ → TINT_DEF_00015_NNExtReal) (k : ℕ),
                    k ∈ t → g k ≤ ∑ j ∈ t, g j := fun t g k => by
                  induction t using Finset.induction with
                  | empty => intro h; cases h
                  | insert j s hj ih =>
                    intro hm; rw [Finset.sum_insert hj]
                    rcases Finset.mem_insert.mp hm with rfl | hm'
                    · exact nn_le_add_right_rn _ _
                    · exact le_trans (ih hm') (nn_le_add_left_rn _ _)
                have hsum_le : ∀ (t : Finset ℕ) (g1 g2 : ℕ → TINT_DEF_00015_NNExtReal),
                    (∀ k ∈ t, g1 k ≤ g2 k) → ∑ k ∈ t, g1 k ≤ ∑ k ∈ t, g2 k := fun t g1 g2 => by
                  induction t using Finset.induction with
                  | empty => intro _; exact le_rfl
                  | insert j s hj ih =>
                    intro hle; rw [Finset.sum_insert hj, Finset.sum_insert hj]
                    exact add_le_add' (hle j (Finset.mem_insert_self j s))
                      (ih fun k hk => hle k (Finset.mem_insert_of_mem hk))
                cases ha : TINT_DEF_00016_extSeries fa with
                | posInf =>
                  rw [posInf_add]
                  rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun k => fa k + fb k))) with hlt | hinf
                  · exfalso; obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
                    have : TINT_DEF_00016_extSeries fa ≤ finite L hL := nnSup_le fun _ ⟨N, hN⟩ =>
                      hN ▸ le_trans (hsum_le _ fa (fun k => fa k + fb k) fun k _ => nn_le_add_right_rn (fa k) (fb k))
                        (hLeq ▸ TINT_DEF_00016_partialSum_le_extSeries (fun k => fa k + fb k) N)
                    rw [ha] at this; exact False.elim this
                  · rw [hinf]
                | finite ra hra =>
                  cases hb : TINT_DEF_00016_extSeries fb with
                  | posInf =>
                    rw [add_posInf]
                    rcases lt_or_eq_of_le (le_posInf (TINT_DEF_00016_extSeries (fun k => fa k + fb k))) with hlt | hinf
                    · exfalso; obtain ⟨L, hL, hLeq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
                      have : TINT_DEF_00016_extSeries fb ≤ finite L hL := nnSup_le fun _ ⟨N, hN⟩ =>
                        hN ▸ le_trans (hsum_le _ fb (fun k => fa k + fb k) fun k _ => nn_le_add_left_rn (fa k) (fb k))
                          (hLeq ▸ TINT_DEF_00016_partialSum_le_extSeries (fun k => fa k + fb k) N)
                      rw [hb] at this; exact False.elim this
                    · rw [hinf]
                  | finite rb hrb =>
                    have hfa_f : ∀ k, fa k < posInf := fun k =>
                      lt_of_le_of_lt (le_trans (hsingle_le _ fa k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
                        (TINT_DEF_00016_partialSum_le_extSeries fa k)) (by rw [ha]; exact finite_lt_posInf ra hra)
                    have hfb_f : ∀ k, fb k < posInf := fun k =>
                      lt_of_le_of_lt (le_trans (hsingle_le _ fb k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
                        (TINT_DEF_00016_partialSum_le_extSeries fb k)) (by rw [hb]; exact finite_lt_posInf rb hrb)
                    have h1s : Summable (fun k => (fa k).toReal) := summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) (c := ra) fun N => by
                      cases N with
                      | zero => simp [hra]
                      | succ N =>
                        have hle := TINT_DEF_00016_partialSum_le_extSeries fa N
                        rw [ha, show fa = fun k => finite (fa k).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) from funext fun k => by
                          obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp (hfa_f k); simp [hr],
                          partialSum_fin_eq (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) N] at hle; exact hle
                    have h2s : Summable (fun k => (fb k).toReal) := summable_of_sum_range_le (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) (c := rb) fun N => by
                      cases N with
                      | zero => simp [hrb]
                      | succ N =>
                        have hle := TINT_DEF_00016_partialSum_le_extSeries fb N
                        rw [hb, show fb = fun k => finite (fb k).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _) from funext fun k => by
                          obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp (hfb_f k); simp [hr],
                          partialSum_fin_eq (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) N] at hle; exact hle
                    have heq_a : ∑' k, (fa k).toReal = ra := by
                      have h := extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) h1s.hasSum
                      rw [show (fun k => finite (fa k).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) = fa from funext fun k => by
                        obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp (hfa_f k); simp [hr], ha] at h
                      exact (congrArg TINT_DEF_00015_NNExtReal.toReal h).symm
                    have heq_b : ∑' k, (fb k).toReal = rb := by
                      have h := extSeries_hasSum_nn (fun _ => TINT_DEF_00015_NNExtReal.toReal_nonneg _) h2s.hasSum
                      rw [show (fun k => finite (fb k).toReal (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) = fb from funext fun k => by
                        obtain ⟨r, _, hr⟩ := (lt_posInf_iff_exists_finite _).mp (hfb_f k); simp [hr], hb] at h
                      exact (congrArg TINT_DEF_00015_NNExtReal.toReal h).symm
                    have hsum_ab := extSeries_hasSum_nn (fun k => add_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg (fa k)) (TINT_DEF_00015_NNExtReal.toReal_nonneg (fb k))) (h1s.hasSum.add h2s.hasSum)
                    have hfeq_ab : (fun k => fa k + fb k) = fun k => finite ((fa k).toReal + (fb k).toReal) (add_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg _) (TINT_DEF_00015_NNExtReal.toReal_nonneg _)) :=
                      funext fun k => by
                        obtain ⟨r1, _, h1⟩ := (lt_posInf_iff_exists_finite _).mp (hfa_f k)
                        obtain ⟨r2, _, h2⟩ := (lt_posInf_iff_exists_finite _).mp (hfb_f k)
                        simp [h1, h2]
                    rw [hfeq_ab, hsum_ab]
                    exact le_of_eq (ext_finite (by rw [heq_a, heq_b]))
              exact h_add _ _
            · refine nnSup_le ?_; rintro _ ⟨N, rfl⟩
              unfold TINT_DEF_00016_partialSum
              rw [Finset.sum_add_distrib]
              exact add_le_add' (TINT_DEF_00016_partialSum_le_extSeries _ N) (TINT_DEF_00016_partialSum_le_extSeries _ N)
        rw [hfin_sum_ext]; exact TINT_THM_00022_mono hpart_le
      exact le_trans hcell_sum_le hswap
    exact le_antisymm hge_dir hle_dir

/-- Medida positiva finita de Borel `μ_F` sobre `([a, b], ℬ([a, b]))` generada por `F`. -/
noncomputable def stieltjesMeasure {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : IsStieltjesGenerator a b F) : TINT_DEF_00020_Measure (borelSigmaIcc a b hab) where
  toFun := (TINT_THM_00035_extendedMeasure (stieltjesPreMeasure hab hF)).toFun
  empty := (TINT_THM_00035_extendedMeasure (stieltjesPreMeasure hab hF)).empty
  iUnion_disjoint E hE hd :=
    (TINT_THM_00035_extendedMeasure (stieltjesPreMeasure hab hF)).iUnion_disjoint E
      (fun n => (generateSigma_stieltjesAlgebra_eq a b hab).symm ▸ hE n) hd

lemma stieltjesMeasure_leftAtom {a b : ℝ} (hab : a < b) {F : ℝ → ℝ} (hF : IsStieltjesGenerator a b F) :
    stieltjesMeasure hab hF (leftAtom a b hab) = 0 := by
  have hmem : leftAtom a b hab ∈ (stieltjesAlgebra a b hab).sets :=
    ⟨{a, b}, by simp, by simp, (fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, le_of_lt hab⟩
      · exact ⟨le_of_lt hab, le_rfl⟩),
      true, [], (fun _ hp => nomatch hp), by simp [setOfCells]⟩
  change TINT_THM_00035_extendedMeasure (stieltjesPreMeasure hab hF) (leftAtom a b hab) = 0
  rw [(TINT_THM_00035_caratheodory_hahn (stieltjesPreMeasure hab hF)).2.1 _ hmem]
  have h := stieltjesPreMeasureVal_eq (F := F) hab (T := {a, b}) (by simp) (by simp)
    (fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, le_of_lt hab⟩
      · exact ⟨le_of_lt hab, le_rfl⟩)
    (hasA := true) (cells := []) (fun _ hp => nomatch hp) List.nodup_nil
  rw [show setOfCells a b hab true [] = leftAtom a b hab by simp [setOfCells]] at h
  dsimp only [stieltjesPreMeasure]
  rw [h]; simp [cellSum, zero_def]

lemma stieltjesMeasure_ioc {a b u v : ℝ} (hab : a < b) {F : ℝ → ℝ} (hF : IsStieltjesGenerator a b F)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    stieltjesMeasure hab hF (iocSub a b u v) = ofReal (F v - F u) := by
  let T : Finset ℝ := {a, u, v, b}
  have hTI : ∀ t ∈ T, t ∈ Set.Icc a b := fun t ht => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, le_of_lt hab⟩
    · exact ⟨hu, le_trans (le_of_lt huv) hv⟩
    · exact ⟨le_trans hu (le_of_lt huv), hv⟩
    · exact ⟨le_of_lt hab, le_rfl⟩
  let G := gridCells a b (T.sort (· ≤ ·))
  let keep := G.filter fun p => u ≤ p.1 ∧ p.2 ≤ v
  have hset_eq : iocSub a b u v = setOfCells a b hab false keep := by
    ext ⟨t, hta, htb⟩; simp only [setOfCells, Bool.false_eq_true, ↓reduceIte, Set.empty_union, Set.mem_iUnion, iocSub, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hut, htv⟩
      have hstep : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ x ∈ L, x < t → ∀ y ∈ L, t ≤ y →
          ∃ p ∈ gridCells a b L, p.1 < t ∧ t ≤ p.2 := by
        intro L; induction L with
        | nil => intro _ _ hx; cases hx
        | cons r rest ih => cases rest with
          | nil => intro _ x hx hxt y hy hty; simp only [List.mem_singleton] at hx hy; subst hx; subst hy; linarith
          | cons s tail =>
            intro hpw x hx hxt y hy hty; have hpw_c := List.pairwise_cons.mp hpw
            by_cases hts : t ≤ s
            · by_cases hrt : r < t; exact ⟨(r, s), by simp [gridCells], hrt, hts⟩
              · exfalso; rcases List.mem_cons.mp hx with rfl | hx'; exact hrt hxt; linarith [hpw_c.1 x hx']
            · push Not at hts
              have hys : y ∈ s :: tail := by rcases List.mem_cons.mp hy with rfl | h; exact absurd hty (not_le_of_gt (lt_trans (hpw_c.1 s (by simp)) hts)); exact h
              obtain ⟨p, hp, hpt, htp⟩ := ih hpw_c.2 s (by simp) hts y hys hty
              exact ⟨p, by simp [gridCells, hp], hpt, htp⟩
      obtain ⟨p, hpG, hpt, htp⟩ := hstep _ ((Finset.sortedLT_sort T).pairwise)
        u ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T])) hut
        v ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T])) htv
      have hno_mid : ∀ z ∈ T, z ≤ p.1 ∨ p.2 ≤ z := by
        have hstep2 : ∀ L : List ℝ, L.Pairwise (· < ·) → ∀ r ∈ gridCells a b L, ∀ z ∈ L, z ≤ r.1 ∨ r.2 ≤ z := by
          intro L; induction L with
          | nil => intro _ _ hr; cases hr
          | cons r0 rest ih => cases rest with
            | nil => intro _ _ hr; cases hr
            | cons s0 tail =>
              intro hpw r hr z hz; have hpw_c := List.pairwise_cons.mp hpw
              simp only [gridCells, List.mem_cons] at hr
              rcases hr with rfl | hr'
              · rcases List.mem_cons.mp hz with rfl | hz'; exact Or.inl le_rfl
                · rcases List.mem_cons.mp hz' with rfl | hz''; exact Or.inr le_rfl
                  exact Or.inr (le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 z hz''))
              · rcases List.mem_cons.mp hz with rfl | hz'
                · left
                  have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                      r ∈ gridCells a b (h :: M) → h ≤ r.1 := by
                    intro h M; induction M generalizing h with
                    | nil => intro _ hm; cases hm
                    | cons w ts iht =>
                      intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                      rcases hm with rfl | hm'; exact le_rfl
                      exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                        (iht w (List.pairwise_cons.mp hp').2 hm')
                  exact le_trans (le_of_lt (hpw_c.1 s0 (by simp))) (hge s0 tail hpw_c.2 hr')
                · exact ih hpw_c.2 r hr' z hz'
        intro z hz; exact hstep2 _ ((Finset.sortedLT_sort T).pairwise) p hpG z ((Finset.mem_sort (· ≤ ·)).mpr hz)
      exact ⟨p, List.mem_filter.mpr ⟨hpG, decide_eq_true_eq.mpr
        ⟨(hno_mid u (by simp [T])).resolve_right (by linarith),
         (hno_mid v (by simp [T])).resolve_left (by linarith)⟩⟩, hpt, htp⟩
    · rintro ⟨p, hp, h1, h2⟩
      have ⟨h3, h4⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      exact ⟨lt_of_le_of_lt h3 h1, le_trans h2 h4⟩
  have hmem : iocSub a b u v ∈ (stieltjesAlgebra a b hab).sets :=
    ⟨T, by simp [T], by simp [T], hTI, false, keep, fun p hp => (List.mem_filter.mp hp).1, hset_eq⟩
  change TINT_THM_00035_extendedMeasure (stieltjesPreMeasure hab hF) (iocSub a b u v) = ofReal (F v - F u)
  rw [(TINT_THM_00035_caratheodory_hahn (stieltjesPreMeasure hab hF)).2.1 _ hmem, hset_eq]
  have hG_nd : G.Nodup := by
    have haux : ∀ L : List ℝ, L.Pairwise (· < ·) → (gridCells a b L).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons r rest ih => cases rest with
        | nil => intro _; exact List.nodup_nil
        | cons s tail =>
          intro hpw; have hpw_c := List.pairwise_cons.mp hpw
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hpw_c.2⟩
          have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
              (r, s) ∈ gridCells a b (h :: M) → h ≤ r := by
            intro h M; induction M generalizing h with
            | nil => intro _ hm'; cases hm'
            | cons w ts iht =>
              intro hp' hm'; simp only [gridCells, List.mem_cons] at hm'
              rcases hm' with heq | hm''
              · exact (congrArg Prod.fst heq).symm.le
              · exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                  (iht w (List.pairwise_cons.mp hp').2 hm'')
          linarith [hpw_c.1 s (by simp), hge s tail hpw_c.2 hm]
    exact haux _ ((Finset.sortedLT_sort T).pairwise)
  dsimp only [stieltjesPreMeasure]
  rw [stieltjesPreMeasureVal_eq hab (by simp [T]) (by simp [T]) hTI (fun p hp => (List.mem_filter.mp hp).1) (hG_nd.filter _)]
  congr 1
  have hgen : ∀ (L : List ℝ), L.Pairwise (· < ·) → ∀ s t : ℝ, s ∈ L → t ∈ L → s ≤ t →
      cellSum F ((gridCells a b L).filter fun p => s ≤ p.1 ∧ p.2 ≤ t) = F t - F s := by
    intro L; induction L with
    | nil => intro _ _ _ hs; cases hs
    | cons x rest ih => cases rest with
      | nil => intro _ s t hs ht _; simp only [List.mem_singleton] at hs ht; subst hs; subst ht; simp [gridCells, cellSum]
      | cons y tail =>
        intro hpw s t hs ht hst; have hpw_c := List.pairwise_cons.mp hpw
        simp only [gridCells, List.filter_cons]
        by_cases hsx : s = x
        · by_cases hts : t = s
          · have hxy : x < y := hpw_c.1 y (by simp)
            rw [hts, hsx]
            rw [if_neg (by simp only [decide_eq_true_eq, not_and, not_le]; intro _; exact hxy)]
            have hnil : (gridCells a b (y :: tail)).filter (fun p => decide (x ≤ p.1 ∧ p.2 ≤ x)) = [] :=
              List.filter_eq_nil_iff.mpr fun p hp => by
                have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                    p ∈ gridCells a b (h :: M) → h ≤ p.1 := by
                  intro h M; induction M generalizing h with
                  | nil => intro _ hm; cases hm
                  | cons w ts iht =>
                    intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                    rcases hm with rfl | hm'; exact le_rfl
                    exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                      (iht w (List.pairwise_cons.mp hp').2 hm')
                have hplt : ∀ (M : List ℝ), M.Pairwise (· < ·) → p ∈ gridCells a b M → p.1 < p.2 := by
                  intro M; induction M with
                  | nil => intro _ hm; cases hm
                  | cons r rs ihr => cases rs with
                    | nil => intro _ hm; cases hm
                    | cons w ts => intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                                   rcases hm with rfl | hm'; exact (List.pairwise_cons.mp hp').1 w (by simp)
                                   exact ihr (List.pairwise_cons.mp hp').2 hm'
                simp only [decide_eq_true_eq, not_and, not_le]
                intro _; linarith [hge y tail hpw_c.2 hp, hplt (y :: tail) hpw_c.2 hp]
            rw [hnil]; simp [cellSum]
          · subst hsx
            have hyt : y ≤ t := by
              rcases List.mem_cons.mp ht with rfl | ht'; exact absurd rfl hts
              · rcases List.mem_cons.mp ht' with rfl | ht''; exact le_rfl
                exact le_of_lt ((List.pairwise_cons.mp hpw_c.2).1 t ht'')
            have ht' : t ∈ y :: tail := by rcases List.mem_cons.mp ht with rfl | h; exact absurd rfl hts; exact h
            rw [if_pos (decide_eq_true_eq.mpr ⟨le_rfl, hyt⟩)]
            have hf_eq : (gridCells a b (y :: tail)).filter (fun p => s ≤ p.1 ∧ p.2 ≤ t) =
                (gridCells a b (y :: tail)).filter (fun p => y ≤ p.1 ∧ p.2 ≤ t) :=
              List.filter_congr fun p hp => by
                have hge : ∀ (h : ℝ) (M : List ℝ), (h :: M).Pairwise (· < ·) →
                    p ∈ gridCells a b (h :: M) → h ≤ p.1 := by
                  intro h M; induction M generalizing h with
                  | nil => intro _ hm; cases hm
                  | cons w ts iht =>
                    intro hp' hm; simp only [gridCells, List.mem_cons] at hm
                    rcases hm with rfl | hm'; exact le_rfl
                    exact le_trans (le_of_lt ((List.pairwise_cons.mp hp').1 w (by simp)))
                      (iht w (List.pairwise_cons.mp hp').2 hm')
                simp [show s ≤ p.1 by linarith [hpw_c.1 y (by simp), hge y tail hpw_c.2 hp], hge y tail hpw_c.2 hp]
            simp only [cellSum, List.map_cons, List.sum_cons, hf_eq]
            have hrec := ih hpw_c.2 y t (by simp) ht' hyt
            unfold cellSum at hrec; linarith [hrec]
        · have hxs : x < s := (List.mem_cons.mp hs).elim (fun e => absurd e hsx) (hpw_c.1 s)
          have hs' : s ∈ y :: tail := (List.mem_cons.mp hs).resolve_left hsx
          have ht' : t ∈ y :: tail := (List.mem_cons.mp ht).resolve_left (by linarith)
          rw [if_neg (by simp; intro h; linarith)]
          exact ih hpw_c.2 s t hs' ht' hst
  exact hgen _ ((Finset.sortedLT_sort T).pairwise) u v ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T]))
    ((Finset.mem_sort (· ≤ ·)).mpr (by simp [T])) (le_of_lt huv)

lemma stieltjesMeasure_isFinite {a b : ℝ} (hab : a < b) {F : ℝ → ℝ} (hF : IsStieltjesGenerator a b F) :
    TINT_DEF_00020_IsFinite (stieltjesMeasure hab hF) := by
  have hU : (Set.univ : Set (Set.Icc a b)) = leftAtom a b hab ∪ iocSub a b a b := by
    ext ⟨t, hta, htb⟩; simp only [Set.mem_univ, true_iff, Set.mem_union, leftAtom, iocSub, Set.mem_setOf_eq]
    rcases eq_or_lt_of_le hta with rfl | hlt; exact Or.inl rfl; exact Or.inr ⟨hlt, htb⟩
  have hdisj : Disjoint (leftAtom a b hab) (iocSub a b a b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => by
      have : _ = a := congrArg Subtype.val hx1; linarith [hx2.1]
  have h1m : leftAtom a b hab ∈ (borelSigmaIcc a b hab).sets := fun _ hM => hM (Or.inl (Or.inr rfl))
  have h2m : iocSub a b a b ∈ (borelSigmaIcc a b hab).sets := fun _ hM => hM (Or.inr ⟨a, b, le_rfl, hab, le_rfl, rfl⟩)
  change stieltjesMeasure hab hF Set.univ < posInf
  rw [hU, TINT_PRO_00026_union_disjoint _ h1m h2m hdisj, stieltjesMeasure_leftAtom hab hF,
      zero_add, stieltjesMeasure_ioc hab hF le_rfl hab le_rfl,
      ofReal_of_nonneg (sub_nonneg.mpr (hF.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)))]
  exact finite_lt_posInf _ _

lemma stieltjesMeasure_Icc_left {a b x : ℝ} (hab : a < b) {F : ℝ → ℝ} (hF : IsStieltjesGenerator a b F)
    (hx : x ∈ Set.Icc a b) :
    stieltjesMeasure hab hF { t : Set.Icc a b | t.1 ≤ x } = ofReal (F x - F a) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · have : { t : Set.Icc a b | t.1 ≤ a } = leftAtom a b hab := by
      ext ⟨t, hta, _⟩; simp [leftAtom, le_antisymm_iff, hta]
    rw [this, stieltjesMeasure_leftAtom hab hF, sub_self, ofReal_zero_rn]
  · have hU : { t : Set.Icc a b | t.1 ≤ x } = leftAtom a b hab ∪ iocSub a b a x := by
      ext ⟨t, hta, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, leftAtom, iocSub]; constructor
      · intro htx; rcases eq_or_lt_of_le hta with rfl | hlt'; exact Or.inl rfl; exact Or.inr ⟨hlt', htx⟩
      · rintro (he | ⟨_, htx⟩); exact le_trans (le_of_eq (congrArg Subtype.val he)) (le_of_lt hlt); exact htx
    have hdisj : Disjoint (leftAtom a b hab) (iocSub a b a x) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => by
        have : _ = a := congrArg Subtype.val hx1; linarith [hx2.1]
    rw [hU, TINT_PRO_00026_union_disjoint (μ := stieltjesMeasure hab hF) (fun _ hM => hM (Or.inl (Or.inr rfl)))
          (fun _ hM => hM (Or.inr ⟨a, x, le_rfl, hlt, hx.2, rfl⟩)) hdisj,
        stieltjesMeasure_leftAtom hab hF, zero_add,
        stieltjesMeasure_ioc hab hF le_rfl hlt hx.2]

/-- Unicidad de medidas positivas finitas de Borel sobre `[a, b]` por sus valores en `𝒫`. -/
lemma borelIcc_measure_unique {a b : ℝ} (hab : a < b)
    (μ ν : TINT_DEF_00020_Measure (borelSigmaIcc a b hab))
    (hμ : TINT_DEF_00020_IsFinite μ)
    (hagree : ∀ S ∈ stieltjesPiSystem a b hab, μ S = ν S) :
    ∀ E ∈ (borelSigmaIcc a b hab).sets, μ E = ν E := by
  let Xseq : ℕ → Set (Set.Icc a b) := fun _ => Set.univ
  have h1m : leftAtom a b hab ∈ (stieltjesPiSystem a b hab) := Or.inl (Or.inr rfl)
  have h2m : iocSub a b a b ∈ (stieltjesPiSystem a b hab) := Or.inr ⟨a, b, le_rfl, hab, le_rfl, rfl⟩
  have hU_eq : (Set.univ : Set (Set.Icc a b)) = leftAtom a b hab ∪ iocSub a b a b := by
    ext ⟨t, hta, htb⟩; simp only [Set.mem_univ, true_iff, Set.mem_union, leftAtom, iocSub, Set.mem_setOf_eq]
    rcases eq_or_lt_of_le hta with rfl | hlt; exact Or.inl rfl; exact Or.inr ⟨hlt, htb⟩
  have hdisj : Disjoint (leftAtom a b hab) (iocSub a b a b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => by
      have : _ = a := congrArg Subtype.val hx1; linarith [hx2.1]
  have hμ_u : ∀ E ∈ (borelSigmaIcc a b hab).sets,
      μ (E ∩ leftAtom a b hab) = ν (E ∩ leftAtom a b hab) := fun E _ => by
    by_cases ha : (⟨a, ⟨le_rfl, le_of_lt hab⟩⟩ : Set.Icc a b) ∈ E
    · have : E ∩ leftAtom a b hab = leftAtom a b hab := by ext x; simp [leftAtom]; intro h; exact h ▸ ha
      rw [this]; exact hagree _ h1m
    · have : E ∩ leftAtom a b hab = ∅ := by ext x; simp [leftAtom]; intro h e; exact ha (e ▸ h)
      rw [this, μ.empty, ν.empty]
  have hagree_ioc : ∀ E ∈ (borelSigmaIcc a b hab).sets,
      μ (E ∩ iocSub a b a b) = ν (E ∩ iocSub a b a b) := fun E hE => by
    let P_ioc : Set (Set (Set.Icc a b)) := {∅} ∪ { S | ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ S = iocSub a b u v }
    have hμ_eq_ν := TINT_COR_00010_uniqueness_pi_system (stieltjesPiSystem_isPi a b hab) μ ν hagree
      (fun _ => iocSub a b a b) (fun _ => h2m) (fun _ _ _ => Set.Subset.rfl)
    -- Direct λ-system argument on `iocSub a b a b`!
    let ℒ : Set (Set (Set.Icc a b)) := { B | B ∈ (borelSigmaIcc a b hab).sets ∧ μ (B ∩ iocSub a b a b) = ν (B ∩ iocSub a b a b) }
    have h2M : iocSub a b a b ∈ (borelSigmaIcc a b hab).sets := fun _ hM => hM h2m
    have hfin2 : μ (iocSub a b a b) < posInf := lt_of_le_of_lt (measure_le_univ_rn μ h2M) hμ
    have hν2 : ν (iocSub a b a b) < posInf := by rw [← hagree _ h2m]; exact hfin2
    have hℒ : TINT_DEF_00029_IsLambdaSystem ℒ := by
      refine ⟨⟨(borelSigmaIcc a b hab).univ_mem, by simpa using hagree _ h2m⟩, ?_, ?_⟩
      · rintro A B ⟨hAM, hAeq⟩ ⟨hBM, hBeq⟩ hAB
        refine ⟨(borelSigmaIcc a b hab).sdiff_mem hBM hAM, ?_⟩
        have hEq : (B \ A) ∩ iocSub a b a b = (B ∩ iocSub a b a b) \ (A ∩ iocSub a b a b) := by
          ext x; simp; tauto
        rw [hEq]
        have hsub : A ∩ iocSub a b a b ⊆ B ∩ iocSub a b a b := Set.inter_subset_inter_left _ hAB
        have hs1 := (TINT_PRO_00026_mono_and_sdiff μ ((borelSigmaIcc a b hab).inter_mem hAM h2M)
          ((borelSigmaIcc a b hab).inter_mem hBM h2M) hsub).2.2 (lt_of_le_of_lt (measure_mono_rn μ ((borelSigmaIcc a b hab).inter_mem hAM h2M) h2M Set.inter_subset_right) hfin2)
        have hs2 := (TINT_PRO_00026_mono_and_sdiff ν ((borelSigmaIcc a b hab).inter_mem hAM h2M)
          ((borelSigmaIcc a b hab).inter_mem hBM h2M) hsub).2.2 (lt_of_le_of_lt (measure_mono_rn ν ((borelSigmaIcc a b hab).inter_mem hAM h2M) h2M Set.inter_subset_right) hν2)
        rw [hs1, hs2, hBeq, hAeq]
      · intro B hB hBmono
        refine ⟨(borelSigmaIcc a b hab).iUnion_mem B (fun n => (hB n).1), ?_⟩
        rw [Set.iUnion_inter,
            TINT_PRO_00026_continuity_from_below μ (fun n => B n ∩ iocSub a b a b)
              (fun n => (borelSigmaIcc a b hab).inter_mem (hB n).1 h2M)
              (fun i j hij => Set.inter_subset_inter_left _ (hBmono hij)),
            TINT_PRO_00026_continuity_from_below ν (fun n => B n ∩ iocSub a b a b)
              (fun n => (borelSigmaIcc a b hab).inter_mem (hB n).1 h2M)
              (fun i j hij => Set.inter_subset_inter_left _ (hBmono hij))]
        congr 1; ext y; simp only [Set.mem_range]; exact exists_congr fun n => by rw [(hB n).2]
    have hsub_P : stieltjesPiSystem a b hab ⊆ ℒ := fun S hS =>
      ⟨fun _ hM => hM hS, hagree _ (stieltjesPiSystem_isPi a b hab hS h2m)⟩
    exact (TINT_THM_00034_pi_lambda (stieltjesPiSystem_isPi a b hab) hℒ hsub_P hE).2
  intro E hE
  have hsp : E = (E ∩ leftAtom a b hab) ∪ (E ∩ iocSub a b a b) := by
    rw [← Set.inter_union_distrib_left, ← hU_eq, Set.inter_univ]
  have hd : Disjoint (E ∩ leftAtom a b hab) (E ∩ iocSub a b a b) := hdisj.mono Set.inter_subset_right Set.inter_subset_right
  have hm1 := (borelSigmaIcc a b hab).inter_mem hE (fun _ hM => hM h1m)
  have hm2 := (borelSigmaIcc a b hab).inter_mem hE (fun _ hM => hM h2m)
  rw [hsp, TINT_PRO_00026_union_disjoint μ hm1 hm2 hd,
      TINT_PRO_00026_union_disjoint ν hm1 hm2 hd, hμ_u E hE, hagree_ioc E hE]

/-- Regularidad de toda medida positiva finita de Borel sobre `[a, b]` (sin Vitali). -/
lemma borelIcc_regular {a b : ℝ} (hab : a < b)
    (σ : TINT_DEF_00020_Measure (borelSigmaIcc a b hab))
    (hσ : TINT_DEF_00020_IsFinite σ) :
    ∀ E ∈ (borelSigmaIcc a b hab).sets, ∀ ε > 0,
      ∃ (K U : Set ℝ), IsClosed K ∧ IsOpen U ∧
        K ⊆ Subtype.val '' E ∧ Subtype.val '' E ⊆ U ∧
        (Subtype.val ⁻¹' K) ∈ (borelSigmaIcc a b hab).sets ∧
        (Subtype.val ⁻¹' U) ∈ (borelSigmaIcc a b hab).sets ∧
        σ ((Subtype.val ⁻¹' U) \ (Subtype.val ⁻¹' K)) < ofReal ε := by
  let M := borelSigmaIcc a b hab
  let 𝒢 : Set (Set (Set.Icc a b)) := { E | E ∈ M.sets ∧ ∀ ε > 0,
    ∃ (K U : Set ℝ), IsClosed K ∧ IsOpen U ∧
      K ⊆ Subtype.val '' E ∧ Subtype.val '' E ⊆ U ∧
      σ ((Subtype.val ⁻¹' U) \ (Subtype.val ⁻¹' K)) < ofReal ε }
  have hcl_in : ∀ (K : Set ℝ), IsClosed K → K ⊆ Set.Icc a b → (Subtype.val ⁻¹' K) ∈ 𝒢 := by
    intro K hK hKsub
    have hKm : (Subtype.val ⁻¹' K) ∈ M.sets := by
      have := open_preimage_mem_borelIcc hab hK.isOpen_compl
      simpa [Set.preimage_compl, compl_compl] using M.compl_mem this
    refine ⟨hKm, fun ε hε => ?_⟩
    by_cases hne : K.Nonempty
    · let Un : ℕ → Set ℝ := fun n => { x : ℝ | Metric.infDist x K < 1 / ((n : ℝ) + 1) }
      have hUn_open : ∀ n, IsOpen (Un n) := fun n =>
        isOpen_lt (Metric.continuous_infDist_pt K) continuous_const
      have hUn_m : ∀ n, (Subtype.val ⁻¹' Un n) ∈ M.sets := fun n => open_preimage_mem_borelIcc hab (hUn_open n)
      have hDn_anti : Antitone (fun n => ((Subtype.val ⁻¹' Un n) \ (Subtype.val ⁻¹' K) : Set (Set.Icc a b))) :=
        antitone_nat_of_succ_le fun n _ hx =>
          ⟨lt_trans hx.1 (by
            have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
            have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ h2 h1).mpr (by push_cast; linarith)
            exact hlt), hx.2⟩
      have hDn_inter : (⋂ n, ((Subtype.val ⁻¹' Un n) \ (Subtype.val ⁻¹' K) : Set (Set.Icc a b))) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have h0 : Metric.infDist x.1 K = 0 := le_antisymm
            (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
              (Eventually.of_forall fun n => le_of_lt (Set.mem_iInter.mp hx n).1))
            Metric.infDist_nonneg
          exact (Set.mem_iInter.mp hx 0).2 ((hK.mem_iff_infDist_zero hne).mpr h0)
      have hcont := TINT_PRO_00026_continuity_from_above σ
        (fun n => (Subtype.val ⁻¹' Un n) \ (Subtype.val ⁻¹' K))
        (fun n => M.sdiff_mem (hUn_m n) hKm) hDn_anti
        (lt_of_le_of_lt (measure_le_univ_rn σ (M.sdiff_mem (hUn_m 0) hKm)) hσ)
      rw [hDn_inter, σ.empty] at hcont
      have hlt_e : TINT_PRO_00023_nnInf (Set.range fun n => σ ((Subtype.val ⁻¹' Un n) \ (Subtype.val ⁻¹' K))) < ofReal ε := by
        rw [← hcont, ofReal_of_nonneg (le_of_lt hε)]; exact hε
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_nnInf_lt hlt_e
      refine ⟨K, Un n, hK, hUn_open n, fun t ht => ⟨⟨t, hKsub ht⟩, ht, rfl⟩,
        fun t ⟨x, hx, hxe⟩ => by
          change Metric.infDist t K < 1 / ((n : ℝ) + 1)
          rw [← hxe, Metric.infDist_zero_of_mem (s := K) hx]; positivity, hn⟩
    · have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hKe
      refine ⟨∅, ∅, isClosed_empty, isOpen_empty, by simp, by simp, ?_⟩
      simp [σ.empty, ofReal_of_nonneg (le_of_lt hε)]; exact hε
  let h𝒢_sig : TINT_DEF_00017_SigmaAlgebra (Set.Icc a b) := {
    sets := 𝒢
    univ_mem := by
      have := hcl_in (Set.Icc a b) isClosed_Icc (Set.Subset.refl _)
      have heq : Subtype.val ⁻¹' Set.Icc a b = (Set.univ : Set (Set.Icc a b)) := by ext ⟨x, hx⟩; simp
      simpa [heq] using this
    compl_mem := fun {E} ⟨hEm, hEr⟩ => ⟨M.compl_mem hEm, fun ε hε => by
      obtain ⟨K, U, hK, hU, hKE, hEU, hbd⟩ := hEr ε hε
      refine ⟨Set.Icc a b \ U, Kᶜ, isClosed_Icc.sdiff hU, hK.isOpen_compl, ?_, ?_, ?_⟩
      · intro t ⟨htI, htU⟩; exact ⟨⟨t, htI⟩, fun hE => htU (hEU ⟨⟨t, htI⟩, hE, rfl⟩), rfl⟩
      · rintro t ⟨⟨x, hxI⟩, hxE, rfl⟩ hK'
        obtain ⟨⟨y, _⟩, hyE, hyx⟩ := hKE hK'
        exact hxE (by have : x = y := hyx.symm; subst this; exact hyE)
      · have heq : ((Subtype.val ⁻¹' Kᶜ) \ (Subtype.val ⁻¹' (Set.Icc a b \ U)) : Set (Set.Icc a b)) =
            (Subtype.val ⁻¹' U) \ (Subtype.val ⁻¹' K) := by
          ext ⟨t, htI⟩; simp [and_comm]
        rwa [heq]⟩
    iUnion_mem := fun E hE => ⟨M.iUnion_mem E (fun n => (hE n).1), fun ε hε => by
      choose K U hK hU hKE hEU hbd using fun n => (hE n).2 (ε / (2 : ℝ) ^ (n + 2)) (by positivity)
      let Uall := ⋃ n, U n
      let Kall := ⋃ n, K n
      let Kfin : ℕ → Set ℝ := fun N => ⋃ n ∈ Finset.range (N + 1), K n
      have hK_m : ∀ n, (Subtype.val ⁻¹' K n) ∈ M.sets := fun n => by
        have := open_preimage_mem_borelIcc hab (hK n).isOpen_compl
        simpa [Set.preimage_compl, compl_compl] using M.compl_mem this
      have hKfin_cl : ∀ N, IsClosed (Kfin N) := fun N =>
        isClosed_biUnion_finset fun n _ => hK n
      have hKfin_m : ∀ N, (Subtype.val ⁻¹' Kfin N) ∈ M.sets := fun N => by
        rw [Set.preimage_iUnion₂]; exact M.biUnion_finset_mem _ _ fun n _ => hK_m n
      have hDn_anti : Antitone (fun N => ((Subtype.val ⁻¹' Kall) \ (Subtype.val ⁻¹' Kfin N) : Set (Set.Icc a b))) :=
        antitone_nat_of_succ_le fun N _ hx =>
          ⟨hx.1, fun h => hx.2 (by
            obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp h
            exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hxj⟩)⟩
      have hDn_inter : (⋂ N, ((Subtype.val ⁻¹' Kall) \ (Subtype.val ⁻¹' Kfin N) : Set (Set.Icc a b))) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0).1
          exact (Set.mem_iInter.mp hx k).2 (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hxk⟩)
      have hcont := TINT_PRO_00026_continuity_from_above σ
        (fun N => (Subtype.val ⁻¹' Kall) \ (Subtype.val ⁻¹' Kfin N))
        (fun N => M.sdiff_mem (by rw [Set.preimage_iUnion]; exact M.iUnion_mem _ hK_m) (hKfin_m N))
        hDn_anti (lt_of_le_of_lt (measure_le_univ_rn σ (M.sdiff_mem (by rw [Set.preimage_iUnion]; exact M.iUnion_mem _ hK_m) (hKfin_m 0))) hσ)
      rw [hDn_inter, σ.empty] at hcont
      obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_nnInf_lt (show TINT_PRO_00023_nnInf _ < ofReal (ε / 2) by
        rw [← hcont, ofReal_of_nonneg (by linarith)]; exact half_pos hε)
      refine ⟨Kfin N, Uall, hKfin_cl N, isOpen_iUnion hU, ?_, ?_, ?_⟩
      · intro t ht; obtain ⟨n, _, htn⟩ := Set.mem_iUnion₂.mp ht
        obtain ⟨x, hx, hxe⟩ := hKE n htn; exact ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, hxe⟩
      · intro t ⟨x, hx, hxe⟩; obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨n, hEU n ⟨x, hxn, hxe⟩⟩
      · have hsub : (Subtype.val ⁻¹' Uall) \ (Subtype.val ⁻¹' Kfin N) ⊆
            ((Subtype.val ⁻¹' Uall) \ (Subtype.val ⁻¹' Kall)) ∪ ((Subtype.val ⁻¹' Kall) \ (Subtype.val ⁻¹' Kfin N)) :=
          fun (x : Set.Icc a b) hx =>
            (Classical.em (x ∈ Subtype.val ⁻¹' Kall)).elim (fun hk => Or.inr ⟨hk, hx.2⟩) (fun hk => Or.inl ⟨hx.1, hk⟩)
        have hsub2 : (Subtype.val ⁻¹' Uall) \ (Subtype.val ⁻¹' Kall) ⊆
            ⋃ n, (Subtype.val ⁻¹' U n) \ (Subtype.val ⁻¹' K n) := fun (x : Set.Icc a b) hx => by
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx.1
          exact Set.mem_iUnion.mpr ⟨n, hn, fun hk => hx.2 (Set.mem_iUnion.mpr ⟨n, hk⟩)⟩
        have h1_le : σ ((Subtype.val ⁻¹' Uall) \ (Subtype.val ⁻¹' Kall)) ≤ ofReal (ε / 2) := by
          have hs := TINT_PRO_00026_countable_subadditivity σ
            (fun n => (Subtype.val ⁻¹' U n) \ (Subtype.val ⁻¹' K n))
            (fun n => M.sdiff_mem (open_preimage_mem_borelIcc hab (hU n)) (hK_m n))
          have hgeom : HasSum (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) (ε / 2) := by
            have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (ε / 4)
            have hv : ε / 4 * (1 - 1 / 2)⁻¹ = ε / 2 := by ring
            rw [hv] at h0; exact h0.congr_fun fun n => by rw [pow_add, one_div_pow]; ring
          have hser := extSeries_hasSum_nn (fun n => by positivity) hgeom
          rw [← ofReal_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)] at hser
          have hbd_le : ∀ n, σ ((Subtype.val ⁻¹' U n) \ (Subtype.val ⁻¹' K n)) ≤ ofReal (ε / (2 : ℝ) ^ (n + 2)) :=
            fun n => le_of_lt (hbd n)
          have hKall_m : (Subtype.val ⁻¹' Kall : Set (Set.Icc a b)) ∈ M.sets := by
            rw [show (Subtype.val ⁻¹' Kall : Set (Set.Icc a b)) = ⋃ n, Subtype.val ⁻¹' K n from Set.preimage_iUnion]
            exact M.iUnion_mem _ hK_m
          have hUall_m : (Subtype.val ⁻¹' Uall : Set (Set.Icc a b)) ∈ M.sets :=
            open_preimage_mem_borelIcc hab (isOpen_iUnion hU)
          exact le_trans (measure_mono_rn σ (M.sdiff_mem hUall_m hKall_m)
            (M.iUnion_mem _ fun n => M.sdiff_mem (open_preimage_mem_borelIcc hab (hU n)) (hK_m n)) hsub2)
            (le_trans hs (hser ▸ TINT_THM_00022_mono fun n => by
              rw [← ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ ε / (2 : ℝ) ^ (n + 2))]
              exact hbd_le n))
        have hsum_lt : σ ((Subtype.val ⁻¹' Uall) \ (Subtype.val ⁻¹' Kall)) + σ ((Subtype.val ⁻¹' Kall) \ (Subtype.val ⁻¹' Kfin N)) < ofReal ε := by
          obtain ⟨r1, hr1_nn, hr1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt h1_le (by rw [ofReal_of_nonneg (by linarith)]; exact finite_lt_posInf _ _))
          obtain ⟨r2, hr2_nn, hr2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_lt_of_le hN (by rw [ofReal_of_nonneg (by linarith)]; exact le_posInf _))
          have hr2' : σ ((Subtype.val ⁻¹' Kall) \ (Subtype.val ⁻¹' Kfin N)) = finite r2 hr2_nn := hr2
          dsimp only at hN
          rw [hr1] at h1_le; rw [ofReal_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)] at h1_le
          rw [hr2'] at hN; rw [ofReal_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)] at hN
          rw [hr1, hr2', ofReal_of_nonneg (le_of_lt hε)]
          show r1 + r2 < ε; linarith [show r1 ≤ ε / 2 from h1_le, show r2 < ε / 2 from hN]
        have hKall_m : (Subtype.val ⁻¹' Kall : Set (Set.Icc a b)) ∈ M.sets := by
          rw [show (Subtype.val ⁻¹' Kall : Set (Set.Icc a b)) = ⋃ n, Subtype.val ⁻¹' K n from Set.preimage_iUnion]
          exact M.iUnion_mem _ hK_m
        have h1_u := M.sdiff_mem (open_preimage_mem_borelIcc hab (isOpen_iUnion hU)) hKall_m
        have h2_u := M.sdiff_mem hKall_m (hKfin_m N)
        exact lt_of_le_of_lt
          (le_trans (measure_mono_rn σ (M.sdiff_mem (open_preimage_mem_borelIcc hab (isOpen_iUnion hU)) (hKfin_m N))
            (M.union_mem h1_u h2_u) hsub)
            (measure_union_le_rn σ h1_u h2_u)) hsum_lt⟩
  }
  intro E hE ε hε
  have hmemG : E ∈ 𝒢 := hE h𝒢_sig fun S hS => by
    rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
    · simpa using hcl_in ∅ isClosed_empty (Set.empty_subset _)
    · have : leftAtom a b hab = Subtype.val ⁻¹' ({a} : Set ℝ) := by ext ⟨t, _⟩; simp [leftAtom]
      rw [this]; exact hcl_in {a} isClosed_singleton fun t ht => by rw [ht]; exact ⟨le_rfl, le_of_lt hab⟩
    · refine ⟨fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩), fun δ hδ => ?_⟩
      -- `(u, v]` es diferencia de `[u, v]` y `{u}`, ambos cerrados
      have h1 := (hcl_in (Set.Icc u v) isClosed_Icc fun t ht => ⟨le_trans hu ht.1, le_trans ht.2 hv⟩).2 (δ / 2) (by linarith)
      have h2 := (hcl_in {u} isClosed_singleton fun t ht => by rw [ht]; exact ⟨hu, le_trans (le_of_lt huv) hv⟩).2 (δ / 2) (by linarith)
      obtain ⟨K1, U1, hK1, hU1, hK1E, hE1, hbd1⟩ := h1
      obtain ⟨_, U2, _, hU2, _, hE2, hbd2⟩ := h2
      have hU2_u : u ∈ U2 := hE2 ⟨⟨u, ⟨hu, le_trans (le_of_lt huv) hv⟩⟩, rfl, rfl⟩
      obtain ⟨r, hr, hrp⟩ := Metric.isOpen_iff.mp hU2 u hU2_u
      have hIoc_eq : Subtype.val '' iocSub a b u v = Set.Ioc u v := by
        ext t; simp only [Set.mem_image, iocSub, Set.mem_setOf_eq, Set.mem_Ioc]
        exact ⟨fun ⟨⟨_, _⟩, h, e⟩ => e ▸ h, fun h => ⟨⟨t, ⟨le_trans hu (le_of_lt h.1), le_trans h.2 hv⟩⟩, h, rfl⟩⟩
      let K_n : ℕ → Set ℝ := fun n => if u + 1 / ((n : ℝ) + 1) ≤ v then Set.Icc (u + 1 / ((n : ℝ) + 1)) v else ∅
      have hDn_anti : Antitone (fun n => iocSub a b u v \ Subtype.val ⁻¹' K_n n) :=
        antitone_nat_of_succ_le fun n x ⟨h1, h2⟩ =>
          ⟨h1, fun h => h2 (by
            have hle_div : 1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
            dsimp only [K_n] at h ⊢
            split_ifs at h with h1'
            · split_ifs with h2'
              · exact ⟨by linarith [h.1], h.2⟩
              · exfalso; linarith
            · exact False.elim h)⟩
      have hDn_inter : (⋂ n, iocSub a b u v \ Subtype.val ⁻¹' K_n n) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ⟨t, _⟩ hx => by
          have ht := (Set.mem_iInter.mp hx 0).1
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - u))
          have h1 : 1 / ((n : ℝ) + 1) < t - u := by
            have htu_pos : 0 < t - u := sub_pos.mpr ht.1
            have hn' : 1 < (n : ℝ) * (t - u) := (div_lt_iff₀ htu_pos).mp hn
            rw [div_lt_iff₀ (by positivity)]; linarith
          have hle_v : u + 1 / ((n : ℝ) + 1) ≤ v := by linarith [ht.2]
          exact (Set.mem_iInter.mp hx n).2 (by dsimp only [K_n]; rw [if_pos hle_v]; exact ⟨by linarith, ht.2⟩)
      have hK_cl : ∀ n, IsClosed (K_n n) := fun n => by
        dsimp only [K_n]; split_ifs <;> [exact isClosed_Icc; exact isClosed_empty]
      have hcont := TINT_PRO_00026_continuity_from_above σ
        (fun n => iocSub a b u v \ Subtype.val ⁻¹' K_n n)
        (fun n => M.sdiff_mem (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))
          (by have := open_preimage_mem_borelIcc hab (hK_cl n).isOpen_compl
              simpa [Set.preimage_compl, compl_compl] using M.compl_mem this))
        hDn_anti (lt_of_le_of_lt (measure_le_univ_rn σ (M.sdiff_mem
          (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))
          (by have := open_preimage_mem_borelIcc hab (hK_cl 0).isOpen_compl
              simpa [Set.preimage_compl, compl_compl] using M.compl_mem this))) hσ)
      rw [hDn_inter, σ.empty] at hcont
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_nnInf_lt (show TINT_PRO_00023_nnInf _ < ofReal (δ / 2) by
        rw [← hcont, ofReal_of_nonneg (by linarith)]; exact half_pos hδ)
      refine ⟨K_n n, U1 ∩ Set.Ioi u, hK_cl n, hU1.inter isOpen_Ioi,
        by rw [hIoc_eq]; intro t ht; dsimp only [K_n] at ht
           split_ifs at ht with he
           · exact ⟨by linarith [ht.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], ht.2⟩
           · exact False.elim ht,
        by rw [hIoc_eq]; intro t ht; exact ⟨hE1 ⟨⟨t, ⟨le_trans hu (le_of_lt ht.1), le_trans ht.2 hv⟩⟩, ⟨le_of_lt ht.1, ht.2⟩, rfl⟩, ht.1⟩, ?_⟩
      have hsub_u : (Subtype.val ⁻¹' (U1 ∩ Set.Ioi u)) \ (Subtype.val ⁻¹' K_n n) ⊆
          ((Subtype.val ⁻¹' U1) \ (Subtype.val ⁻¹' Set.Icc u v)) ∪ (iocSub a b u v \ Subtype.val ⁻¹' K_n n) :=
        fun ⟨t, htI⟩ ⟨⟨h1, h2⟩, h3⟩ => by
          by_cases htv : t ≤ v
          · exact Or.inr ⟨⟨h2, htv⟩, h3⟩
          · exact Or.inl ⟨h1, fun hc => htv hc.2⟩
      obtain ⟨r1, hr1_nn, hr1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_lt_of_le hbd1 (by rw [ofReal_of_nonneg (by linarith)]; exact le_posInf _))
      obtain ⟨r2, hr2_nn, hr2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_lt_of_le hn (by rw [ofReal_of_nonneg (by linarith)]; exact le_posInf _))
      have hK_m_n : (Subtype.val ⁻¹' K_n n : Set (Set.Icc a b)) ∈ M.sets := by
        have := open_preimage_mem_borelIcc hab (hK_cl n).isOpen_compl
        simpa [Set.preimage_compl, compl_compl] using M.compl_mem this
      have hIcc_m : (Subtype.val ⁻¹' Set.Icc u v : Set (Set.Icc a b)) ∈ M.sets := by
        have := open_preimage_mem_borelIcc hab (isClosed_Icc (a := u) (b := v)).isOpen_compl
        simpa [Set.preimage_compl, compl_compl] using M.compl_mem this
      have hA_u := M.sdiff_mem (open_preimage_mem_borelIcc hab hU1) hIcc_m
      have hB_u := M.sdiff_mem (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hK_m_n
      have hL_u := M.sdiff_mem (open_preimage_mem_borelIcc hab (U := U1 ∩ Set.Ioi u) (hU1.inter isOpen_Ioi)) hK_m_n
      refine lt_of_le_of_lt (le_trans (measure_mono_rn σ hL_u (M.union_mem hA_u hB_u) hsub_u) (measure_union_le_rn σ hA_u hB_u)) ?_
      have hK1_m : (Subtype.val ⁻¹' K1 : Set (Set.Icc a b)) ∈ M.sets := by
        have := open_preimage_mem_borelIcc hab hK1.isOpen_compl
        simpa [Set.preimage_compl, compl_compl] using M.compl_mem this
      have hK1_sub : Subtype.val ⁻¹' K1 ⊆ (Subtype.val ⁻¹' Set.Icc u v : Set (Set.Icc a b)) :=
        fun ⟨t, htI⟩ ht => by
          obtain ⟨⟨y, _⟩, hy, hye⟩ := hK1E ht
          have : t = y := hye.symm; subst this; exact hy
      have hbd1' : σ (Subtype.val ⁻¹' U1 \ Subtype.val ⁻¹' Set.Icc u v) < ofReal (δ / 2) :=
        lt_of_le_of_lt (measure_mono_rn σ hA_u (M.sdiff_mem (open_preimage_mem_borelIcc hab hU1) hK1_m)
          (Set.sdiff_subset_sdiff_right hK1_sub)) hbd1
      have hn' : σ (iocSub a b u v \ Subtype.val ⁻¹' K_n n) < ofReal (δ / 2) := hn
      obtain ⟨r1', _, hr1'⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_lt_of_le hbd1' (by rw [ofReal_of_nonneg (by linarith)]; exact le_posInf _))
      obtain ⟨r2', _, hr2'⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_lt_of_le hn' (by rw [ofReal_of_nonneg (by linarith)]; exact le_posInf _))
      rw [hr1', hr2', ofReal_of_nonneg (le_of_lt hδ)]
      rw [hr1', ofReal_of_nonneg (by linarith)] at hbd1'
      rw [hr2', ofReal_of_nonneg (by linarith)] at hn'
      show r1' + r2' < δ; linarith [show r1' < δ / 2 from hbd1', show r2' < δ / 2 from hn']
  obtain ⟨K, U, hK, hU, hKE, hEU, hbd⟩ := hmemG.2 ε hε
  refine ⟨K, U, hK, hU, hKE, hEU, ?_, open_preimage_mem_borelIcc hab hU, hbd⟩
  have := open_preimage_mem_borelIcc hab hK.isOpen_compl
  simpa [Set.preimage_compl, compl_compl] using M.compl_mem this

/-- Continuidad unilateral por la derecha de la variación acumulada `T_F` cuando `F ∈ BV([a, b])`
es continua por la derecha en `[a, b)` (sin necesidad de continuidad por la izquierda). -/
private lemma varCum_rightContinuous {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) :
    ∀ x₀ ∈ Set.Ico a b,
      Tendsto (TINT_DEF_00044_varCum a F) (nhdsWithin x₀ (Set.Ioi x₀))
        (nhds (TINT_DEF_00044_varCum a F x₀)) := by
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have hpart_zero : ∀ {u v : ℝ} {huv : u < v} (P : TINT_DEF_00003_Partition u v huv),
      P.pts ⟨0, by omega⟩ = u := fun P => by
    have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
      change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
      exact Finset.range_orderEmbOfFin P.nodes P.card_eq
    obtain ⟨i, hi⟩ : ∃ i : Fin (P.n + 1), P.pts i = _ := by rw [← Set.mem_range, hrange]; exact P.left_mem
    have hle := P.pts.monotone (show (⟨0, by omega⟩ : Fin (P.n + 1)) ≤ i from Nat.zero_le _)
    exact le_antisymm (by rwa [hi] at hle) (P.subset_Icc _ (P.pts_mem ⟨0, by omega⟩)).1
  have hpart_last : ∀ {u v : ℝ} {huv : u < v} (P : TINT_DEF_00003_Partition u v huv),
      P.pts ⟨P.n, by omega⟩ = v := fun P => by
    have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
      change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
      exact Finset.range_orderEmbOfFin P.nodes P.card_eq
    obtain ⟨i, hi⟩ : ∃ i : Fin (P.n + 1), P.pts i = _ := by rw [← Set.mem_range, hrange]; exact P.right_mem
    have hle := P.pts.monotone (show i ≤ (⟨P.n, by omega⟩ : Fin (P.n + 1)) from Nat.le_of_lt_succ i.isLt)
    exact le_antisymm (P.subset_Icc _ (P.pts_mem ⟨P.n, by omega⟩)).2 (by rwa [hi] at hle)
  intro x₀ hx₀
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hrc x₀ hx₀) (ε / 2) (by linarith)
  have hbv_sub : ∀ {u v : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b), TINT_DEF_00011_IsBV huv F :=
    fun hau huv hvb => by
      have h1 : TINT_DEF_00011_IsBV (lt_of_le_of_lt hau huv) F := by
        rcases eq_or_lt_of_le hvb with rfl | hvb'
        · exact hf
        · exact (TINT_PRO_00018_interval_additivity (lt_of_le_of_lt hau huv) hvb' hf).1
      rcases eq_or_lt_of_le hau with rfl | hau'
      · exact h1
      · exact (TINT_PRO_00018_interval_additivity hau' huv h1).2.1
  have hvarCum_sub : ∀ {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b),
      TINT_DEF_00044_varCum a F v - TINT_DEF_00044_varCum a F u = TINT_DEF_00011_totalVar u v F :=
    fun hau huv hvb => by
      unfold TINT_DEF_00044_varCum
      rcases eq_or_lt_of_le huv with rfl | huv'
      · rw [sub_self, TINT_DEF_00011_totalVar_self]
      · rcases eq_or_lt_of_le hau with rfl | hau'
        · rw [TINT_DEF_00011_totalVar_self, sub_zero]
        · linarith [(TINT_PRO_00018_interval_additivity hau' huv' (hbv_sub le_rfl (lt_trans hau' huv') hvb)).2.2]
  have hbvR : TINT_DEF_00011_IsBV hx₀.2 F := hbv_sub hx₀.1 hx₀.2 le_rfl
  have hlt_sup : TINT_DEF_00011_totalVar x₀ b F - ε / 2 <
      sSup (Set.range (TINT_DEF_00011_partitionVar (hab := hx₀.2) F)) := by
    rw [TINT_DEF_00011_totalVar, dif_pos hx₀.2]; linarith
  let P0 := TINT_LEM_00003_equidistant hx₀.2 1 Nat.one_pos
  have hrange_ne : (Set.range (TINT_DEF_00011_partitionVar (hab := hx₀.2) F)).Nonempty :=
    ⟨TINT_DEF_00011_partitionVar F P0, P0, rfl⟩
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup hrange_ne hlt_sup
  let x₁ : ℝ := P.pts ⟨1, by have := P.one_le_n; omega⟩
  have hx1_gt : x₀ < x₁ := by
    calc x₀ = P.pts ⟨0, by omega⟩ := (hpart_zero P).symm
      _ < P.pts ⟨1, by have := P.one_le_n; omega⟩ :=
        P.pts_strictMono (show (⟨0, by omega⟩ : Fin (P.n + 1)) < ⟨1, by have := P.one_le_n; omega⟩ from Nat.zero_lt_one)
  have hx1_le_b : x₁ ≤ b := (P.subset_Icc _ (P.pts_mem ⟨1, by have := P.one_le_n; omega⟩)).2
  refine ⟨min δ₁ (min (x₁ - x₀) (b - x₀)),
    lt_min hδ₁ (lt_min (by linarith) (by linarith [hx₀.2])), fun y hy hdist => ?_⟩
  have hxy : x₀ < y := hy
  have hy_lt_x1 : y < x₁ := by
    have : |y - x₀| < min δ₁ (min (x₁ - x₀) (b - x₀)) := by simpa [Real.dist_eq] using hdist
    linarith [(abs_lt.mp this).2, min_le_right δ₁ (min (x₁ - x₀) (b - x₀)),
              min_le_left (x₁ - x₀) (b - x₀)]
  have hy_lt_b : y < b := lt_of_lt_of_le hy_lt_x1 hx1_le_b
  have hfy : |F y - F x₀| < ε / 2 := by
    have hd : dist y x₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    simpa [Real.dist_eq] using hδ₁c hy hd
  have hP_le : TINT_DEF_00011_partitionVar F P ≤ |F x₁ - F x₀| + TINT_DEF_00011_totalVar x₁ b F := by
    rcases eq_or_lt_of_le hx1_le_b with hx1_eq | hx1_lt
    · have hn1 : P.n = 1 := by
        by_contra hne
        have hge : 2 ≤ P.n := by have := P.one_le_n; omega
        have hlt := P.pts_strictMono (show (⟨1, by omega⟩ : Fin (P.n + 1)) < ⟨P.n, by omega⟩ from show (1 : ℕ) < P.n by omega)
        change x₁ < P.pts ⟨P.n, by omega⟩ at hlt
        rw [hpart_last P, hx1_eq] at hlt; exact lt_irrefl b hlt
      rw [hx1_eq, TINT_DEF_00011_totalVar_self, add_zero]
      unfold TINT_DEF_00011_partitionVar
      have heq : (Finset.univ : Finset (Fin P.n)) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [heq, Finset.sum_singleton]
      change |F (P.pts ⟨1, by omega⟩) - F (P.pts ⟨0, by omega⟩)| ≤ |F b - F x₀|
      rw [hpart_zero P, show P.pts ⟨1, by omega⟩ = b from hx1_eq]
    · have hx1_mem : x₁ ∈ P.nodes := P.pts_mem ⟨1, by have := P.one_le_n; omega⟩
      have hsplit := (TINT_LEM_00003_sum_split_at_node hx1_gt hx1_lt P hx1_mem (fun u v => |F v - F u|)).2.2
      have hL_nodes : (TINT_LEM_00003_restrictLeft hx1_gt P hx1_mem).nodes = {x₀, x₁} := by
        ext z; simp only [TINT_LEM_00003_restrictLeft, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzP, hzx⟩
          have hrange : Set.range P.pts = (P.nodes : Set ℝ) := by
            change Set.range (P.nodes.orderEmbOfFin P.card_eq) = _
            exact Finset.range_orderEmbOfFin P.nodes P.card_eq
          obtain ⟨i, hi⟩ : ∃ i : Fin (P.n + 1), P.pts i = z := by rw [← Set.mem_range, hrange]; exact hzP
          by_cases hi0 : i.val = 0
          · exact Or.inl (by rw [← hi, show i = ⟨0, by omega⟩ from Fin.ext hi0, hpart_zero P])
          · have hge := P.pts.monotone (show (⟨1, by have := P.one_le_n; omega⟩ : Fin (P.n + 1)) ≤ i from Nat.one_le_iff_ne_zero.mpr hi0)
            exact Or.inr (le_antisymm hzx (by rwa [hi] at hge))
        · rintro (rfl | rfl)
          · exact ⟨P.left_mem, le_of_lt hx1_gt⟩
          · exact ⟨hx1_mem, le_rfl⟩
      have hL_val : TINT_DEF_00011_partitionVar F (TINT_LEM_00003_restrictLeft hx1_gt P hx1_mem) = |F x₁ - F x₀| := by
        let QL := TINT_LEM_00003_restrictLeft hx1_gt P hx1_mem
        have hcard : QL.nodes.card = 2 := by rw [hL_nodes, Finset.card_pair (ne_of_lt hx1_gt)]
        have hn : QL.n = 1 := by dsimp [TINT_DEF_00003_Partition.n]; omega
        unfold TINT_DEF_00011_partitionVar
        have heq : (Finset.univ : Finset (Fin QL.n)) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
        rw [heq, Finset.sum_singleton]
        change |F (QL.pts ⟨1, by omega⟩) - F (QL.pts ⟨0, by omega⟩)| = |F x₁ - F x₀|
        rw [hpart_zero QL]; have h1 : QL.pts ⟨1, by omega⟩ = x₁ := by simpa [hn] using hpart_last QL
        rw [h1]
      have hR_le : TINT_DEF_00011_partitionVar F (TINT_LEM_00003_restrictRight hx1_lt P hx1_mem) ≤
          TINT_DEF_00011_totalVar x₁ b F := by
        rw [TINT_DEF_00011_totalVar, dif_pos hx1_lt]
        exact le_csSup (hbv_sub (le_trans hx₀.1 (le_of_lt hx1_gt)) hx1_lt le_rfl) ⟨_, rfl⟩
      change TINT_DEF_00011_partitionVar F P =
        TINT_DEF_00011_partitionVar F (TINT_LEM_00003_restrictLeft hx1_gt P hx1_mem) +
        TINT_DEF_00011_partitionVar F (TINT_LEM_00003_restrictRight hx1_lt P hx1_mem) at hsplit
      linarith
  have htri : |F x₁ - F x₀| ≤ |F y - F x₀| + |F x₁ - F y| := by
    have : F x₁ - F x₀ = (F y - F x₀) + (F x₁ - F y) := by ring
    rw [this]; exact abs_add_le _ _
  have hfx1_le : |F x₁ - F y| ≤ TINT_DEF_00011_totalVar y x₁ F := by
    have hbv_yx1 := hbv_sub (le_trans hx₀.1 (le_of_lt hxy)) hy_lt_x1 hx1_le_b
    let Q := TINT_LEM_00003_equidistant hy_lt_x1 1 Nat.one_pos
    have hQv : TINT_DEF_00011_partitionVar F Q = |F x₁ - F y| := by
      unfold TINT_DEF_00011_partitionVar
      have hQn : Q.n = 1 := by
        have hcard : Q.nodes.card = 2 := by
          change (Finset.image (fun k : ℕ => y + (k : ℝ) * (x₁ - y) / (1 : ℕ)) (Finset.range 2)).card = 2
          rw [Finset.card_image_of_injOn (fun i _ j _ hij => by
            have h1 : (i : ℝ) * (x₁ - y) = (j : ℝ) * (x₁ - y) := by
              have h0 : y + (i : ℝ) * (x₁ - y) / 1 = y + (j : ℝ) * (x₁ - y) / 1 := by simpa using hij
              linarith
            exact_mod_cast (mul_right_cancel₀ (ne_of_gt (sub_pos.mpr hy_lt_x1)) h1))]
          simp
        dsimp [TINT_DEF_00003_Partition.n]; omega
      have heq : (Finset.univ : Finset (Fin Q.n)) = {⟨0, by have := Q.one_le_n; omega⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [heq, Finset.sum_singleton]
      have hQ1 : Q.pts ⟨1, by have := Q.one_le_n; omega⟩ = x₁ := by simpa [hQn] using hpart_last Q
      change |F (Q.pts ⟨1, by have := Q.one_le_n; omega⟩) - F (Q.pts ⟨0, by omega⟩)| = |F x₁ - F y|
      rw [hpart_zero Q, hQ1]
    rw [← hQv, TINT_DEF_00011_totalVar, dif_pos hy_lt_x1]
    exact le_csSup hbv_yx1 ⟨Q, rfl⟩
  have hadd_y := hvarCum_sub hx₀.1 (le_of_lt hxy) (le_of_lt hy_lt_b)
  have hadd_x0 := hvarCum_sub hx₀.1 (le_of_lt hx₀.2) le_rfl
  have hadd_yb := hvarCum_sub (le_trans hx₀.1 (le_of_lt hxy)) (le_of_lt hy_lt_b) le_rfl
  have hadd_yx1 := hvarCum_sub (le_trans hx₀.1 (le_of_lt hxy)) (le_of_lt hy_lt_x1) hx1_le_b
  have hadd_x1b := hvarCum_sub (le_trans hx₀.1 (le_of_lt hx1_gt)) hx1_le_b le_rfl
  have hge0 : 0 ≤ TINT_DEF_00044_varCum a F y - TINT_DEF_00044_varCum a F x₀ :=
    sub_nonneg.mpr (hJ.1 ⟨hx₀.1, le_of_lt hx₀.2⟩ ⟨le_trans hx₀.1 (le_of_lt hxy), le_of_lt hy_lt_b⟩ (le_of_lt hxy))
  rw [Real.dist_eq, abs_of_nonneg hge0]
  linarith

/-- Medida con signo finita de Borel `ν_F := μ_{P_F} - μ_{N_F}` para `F ∈ BV([a, b])` continua por la derecha. -/
noncomputable def signedStieltjesMeasure {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) :
    TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab) :=
  let hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  let hrcT := varCum_rightContinuous hab hf hrc
  let hP : IsStieltjesGenerator a b (TINT_DEF_00044_posVar a F) := ⟨hJ.2.1, fun x hx => by
    have heq : TINT_DEF_00044_posVar a F = fun t => (TINT_DEF_00044_varCum a F t + (F t - F a)) / 2 :=
      funext fun t => by unfold TINT_DEF_00044_posVar; ring
    rw [heq]; exact ((hrcT x hx).add ((hrc x hx).sub_const (F a))).div_const 2⟩
  let hN : IsStieltjesGenerator a b (TINT_DEF_00044_negVar a F) := ⟨hJ.2.2.1, fun x hx => by
    have heq : TINT_DEF_00044_negVar a F = fun t => (TINT_DEF_00044_varCum a F t - (F t - F a)) / 2 :=
      funext fun t => by unfold TINT_DEF_00044_negVar; ring
    rw [heq]; exact ((hrcT x hx).sub ((hrc x hx).sub_const (F a))).div_const 2⟩
  signedOfPosFin (stieltjesMeasure hab hP) (stieltjesMeasure hab hN) (stieltjesMeasure_isFinite hab hN)

/-- `TINT-THM-00064` (§11.6): Correspondencia de Lebesgue–Stieltjes con `BV([a, b])` y
diccionario exacto de la Parte III (AC ↔ `≪`, singular ↔ `⊥`, Cantor sin átomos con `μ_c(C) = 1`,
coincidencia de `F = F_ac + F_s` con `ν_F = ν_a + ν_s`, y diferenciación de medidas). -/
theorem TINT_THM_00064_bv_lebesgue_stieltjes_bridge {a b : ℝ} (hab : a < b) :
    -- Parte (1): Correspondencia positiva y con signo
    (∀ (F : ℝ → ℝ), IsStieltjesGenerator a b F →
      ∃ μF : TINT_DEF_00020_Measure (borelSigmaIcc a b hab),
        TINT_DEF_00020_IsFinite μF ∧
        μF (leftAtom a b hab) = 0 ∧
        (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → μF (iocSub a b u v) = ofReal (F v - F u)) ∧
        ∀ μ' : TINT_DEF_00020_Measure (borelSigmaIcc a b hab),
          μ' (leftAtom a b hab) = 0 →
          (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → μ' (iocSub a b u v) = ofReal (F v - F u)) →
          ∀ E ∈ (borelSigmaIcc a b hab).sets, μ' E = μF E) ∧
    (∀ (F : ℝ → ℝ), TINT_DEF_00011_IsBV hab F →
      (∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) →
      ∃ νF : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab),
        TINT_DEF_00047_IsFiniteSigned νF ∧
        νF (leftAtom a b hab) = .finite 0 ∧
        (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u)) ∧
        (∀ E ∈ (borelSigmaIcc a b hab).sets,
          TINT_DEF_00048_totalVarMeasure νF E ≤ ofReal (TINT_DEF_00011_totalVar a b F)) ∧
        (TINT_DEF_00048_totalVarMeasure νF Set.univ).toReal = TINT_DEF_00011_totalVar a b F ∧
        ∀ ν' : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab),
          TINT_DEF_00047_IsFiniteSigned ν' →
          ν' (leftAtom a b hab) = .finite 0 →
          (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ν' (iocSub a b u v) = .finite (F v - F u)) →
          ∀ E ∈ (borelSigmaIcc a b hab).sets, ν' E = νF E) ∧
    -- Parte (2): Medida de probabilidad de Cantor–Lebesgue sin átomos sobre `C`
    (∃ μc : TINT_DEF_00020_Measure (borelSigmaIcc 0 1 zero_lt_one),
      μc Set.univ = 1 ∧
      (∀ x : Set.Icc (0 : ℝ) 1, μc {x} = 0) ∧
      μc (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet) = 1 ∧
      TINT_DEF_00048_MutuallySingular μc (lebesgueIcc 0 1 zero_lt_one)) ∧
    -- Parte (3): Diferenciación de medidas `lim_{r → 0⁺} ν_F(B(x, r)) / (2r) = F'(x)` `λ₁`-c.t.p.
    (∀ (F : ℝ → ℝ), TINT_DEF_00011_IsBV hab F →
      (∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) →
      ∃ νF : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab),
        TINT_DEF_00047_IsFiniteSigned νF ∧
        νF (leftAtom a b hab) = .finite 0 ∧
        (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u)) ∧
        TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
          (fun x => x ∈ Set.Ioo a b →
            Tendsto (fun r : ℝ => extToReal (νF (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))) / (2 * r))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv F x)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF
    refine ⟨stieltjesMeasure hab hF,
      stieltjesMeasure_isFinite hab hF, stieltjesMeasure_leftAtom hab hF,
      fun u v hu huv hv => stieltjesMeasure_ioc hab hF hu huv hv, ?_⟩
    intro μ' h0 hioc E hE
    exact (borelIcc_measure_unique hab (stieltjesMeasure hab hF) μ'
      (stieltjesMeasure_isFinite hab hF) (fun S hS => by
        rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
        · rw [(stieltjesMeasure hab hF).empty, μ'.empty]
        · rw [stieltjesMeasure_leftAtom hab hF, h0]
        · rw [stieltjesMeasure_ioc hab hF hu huv hv, hioc u v hu huv hv]) E hE).symm
  · intro F hf hrc
    have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
    have hrcT := varCum_rightContinuous hab hf hrc
    let hP : IsStieltjesGenerator a b (TINT_DEF_00044_posVar a F) := ⟨hJ.2.1, fun x hx => by
      have heq : TINT_DEF_00044_posVar a F = fun t => (TINT_DEF_00044_varCum a F t + (F t - F a)) / 2 :=
        funext fun t => by unfold TINT_DEF_00044_posVar; ring
      rw [heq]; exact ((hrcT x hx).add ((hrc x hx).sub_const (F a))).div_const 2⟩
    let hN : IsStieltjesGenerator a b (TINT_DEF_00044_negVar a F) := ⟨hJ.2.2.1, fun x hx => by
      have heq : TINT_DEF_00044_negVar a F = fun t => (TINT_DEF_00044_varCum a F t - (F t - F a)) / 2 :=
        funext fun t => by unfold TINT_DEF_00044_negVar; ring
      rw [heq]; exact ((hrcT x hx).sub ((hrc x hx).sub_const (F a))).div_const 2⟩
    let hT : IsStieltjesGenerator a b (TINT_DEF_00044_varCum a F) := ⟨hJ.1, hrcT⟩
    let μP := stieltjesMeasure hab hP
    let μN := stieltjesMeasure hab hN
    let μT := stieltjesMeasure hab hT
    let νF := signedOfPosFin μP μN (stieltjesMeasure_isFinite hab hN)
    have hνF_fin : TINT_DEF_00047_IsFiniteSigned νF := fun E _ => by
      obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
      exact ⟨rp - (μN E).toReal, by dsimp [νF, signedOfPosFin]; rw [hrp]⟩
    have hνF_a : νF (leftAtom a b hab) = .finite 0 := by
      dsimp [νF, signedOfPosFin]; rw [stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN]
      simp [zero_def]
    have hνF_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u) :=
      fun u v hu huv hv => by
        dsimp [νF, signedOfPosFin]
        rw [stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
            ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
            ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
        show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u) -
          (TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u)) = .finite (F v - F u)
        show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u) -
          (TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u)) = .finite (F v - F u)
        congr 1
        have hdecomp_v := hJ.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩
        have hdecomp_u := hJ.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩
        linarith
    have htv_eq_T : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_totalVarMeasure νF E = μT E := by
      have hj := TINT_THM_00060_jordan_decomposition νF
      have hpos_le : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_posVarMeasure νF E ≤ μP E :=
        fun E hE => ((hj.2.2.2.2.2.2.1 μP μN (stieltjesMeasure_isFinite hab hN) (fun A _ => by
          obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
          obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μN ‹_›) (stieltjesMeasure_isFinite hab hN))
          exact Or.inr ⟨r1, r2, hr1, hr2, h1, h2, by dsimp [νF, signedOfPosFin]; rw [h1, h2]; rfl⟩)).1 E hE).1
      have hneg_le : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_negVarMeasure νF E ≤ μN E :=
        fun E hE => ((hj.2.2.2.2.2.2.1 μP μN (stieltjesMeasure_isFinite hab hN) (fun A _ => by
          obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
          obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μN ‹_›) (stieltjesMeasure_isFinite hab hN))
          exact Or.inr ⟨r1, r2, hr1, hr2, h1, h2, by dsimp [νF, signedOfPosFin]; rw [h1, h2]; rfl⟩)).1 E hE).2
      let g : ℝ → ℝ := fun x => (TINT_DEF_00048_posVarMeasure νF { t : Set.Icc a b | t.1 ≤ x }).toReal
      let h : ℝ → ℝ := fun x => (TINT_DEF_00048_negVarMeasure νF { t : Set.Icc a b | t.1 ≤ x }).toReal
      have hIic_m : ∀ w : ℝ, { t : Set.Icc a b | t.1 ≤ w } ∈ (borelSigmaIcc a b hab).sets := fun w => by
        change Subtype.val ⁻¹' Set.Iic w ∈ (borelSigmaIcc a b hab).sets
        have hw : Set.Iic w ∈ TINT_DEF_00019_borelSigmaR.sets := by
          have ho : IsOpen (Set.Iic w)ᶜ := isClosed_Iic.isOpen_compl
          simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hM => hM ho)
        exact borelR_preimage_mem_borelIcc hab hw
      have hgm : MonotoneOn g (Set.Icc a b) := fun u _ v _ huv =>
        toReal_le_toReal (lt_of_le_of_lt (hpos_le { t : Set.Icc a b | t.1 ≤ v } (hIic_m v))
          (lt_of_le_of_lt (measure_le_univ_rn μP (hIic_m v)) (stieltjesMeasure_isFinite hab hP)))
          (measure_mono_rn _ (hIic_m u) (hIic_m v) fun _ ht => le_trans ht huv)
      have hhm : MonotoneOn h (Set.Icc a b) := fun u _ v _ huv =>
        toReal_le_toReal (lt_of_le_of_lt (hneg_le { t : Set.Icc a b | t.1 ≤ v } (hIic_m v))
          (lt_of_le_of_lt (measure_le_univ_rn μN (hIic_m v)) (stieltjesMeasure_isFinite hab hN)))
          (measure_mono_rn _ (hIic_m u) (hIic_m v) fun _ ht => le_trans ht huv)
      have hgh_eq : ∀ x ∈ Set.Icc a b, F x - F a = g x - h x := fun x hx => by
        have hI_m : { t : Set.Icc a b | t.1 ≤ x } ∈ (borelSigmaIcc a b hab).sets := hIic_m x
        have h1 : νF { t : Set.Icc a b | t.1 ≤ x } = .finite (F x - F a) := by
          dsimp [νF, signedOfPosFin]
          rw [stieltjesMeasure_Icc_left hab hP hx, stieltjesMeasure_Icc_left hab hN hx,
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨le_rfl, le_of_lt hab⟩ hx hx.1)),
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨le_rfl, le_of_lt hab⟩ hx hx.1))]
          show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F x - TINT_DEF_00044_posVar a F a) -
            (TINT_DEF_00044_negVar a F x - TINT_DEF_00044_negVar a F a)) = .finite (F x - F a)
          congr 1; linarith [hJ.2.2.2.2.2.2.1 x hx, hJ.2.2.2.2.1, hJ.2.2.2.2.2.1]
        rcases hj.2.2.1 _ hI_m with ⟨hpi, _⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
        · have := hpos_le _ hI_m; rw [hpi] at this
          have hfinP := lt_of_le_of_lt (measure_le_univ_rn μP hI_m) (stieltjesMeasure_isFinite hab hP)
          exact False.elim (not_lt_of_ge this hfinP)
        · have hre : F x - F a = rp - rn := congrArg Chapter6.DominatedConvergence.extToReal (h1.symm.trans hv)
          have hg' : g x = rp := by dsimp [g]; rw [hrpe]; rfl
          have hh' : h x = rn := by dsimp [h]; rw [hrne]; rfl
          rw [hg', hh']; exact hre
      have hmin := (hJ.2.2.2.2.2.2.2.2 (fun x => g x + F a) h (hgm.add_const _) hhm (fun x hx => by linarith [hgh_eq x hx])).1
      have hpos_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_posVarMeasure νF E = μP E :=
        fun E hE => (borelIcc_measure_unique hab μP (TINT_DEF_00048_posVarMeasure νF)
          (stieltjesMeasure_isFinite hab hP) (fun S hS => by
            rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
            · rw [μP.empty, (TINT_DEF_00048_posVarMeasure νF).empty]
            · rw [stieltjesMeasure_leftAtom hab hP]
              exact le_antisymm (le_trans (hpos_le _ (fun _ hM => hM (Or.inl (Or.inr rfl)))) (le_of_eq (stieltjesMeasure_leftAtom hab hP))) (TINT_DEF_00015_NNExtReal.zero_le _) |>.symm
            · refine le_antisymm ?_ (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
              rw [stieltjesMeasure_ioc hab hP hu huv hv,
                  ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
              have hm := (hmin u ⟨hu, le_trans (le_of_lt huv) hv⟩ v ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)).1
              have hgu : (TINT_DEF_00048_posVarMeasure νF (iocSub a b u v)).toReal = g v - g u := by
                have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
                  ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
                  · intro htv; rcases le_or_gt t u with h | h; exact Or.inl h; exact Or.inr ⟨h, htv⟩
                  · rintro (h | ⟨_, h⟩); exact le_trans h (le_of_lt huv); exact h
                have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
                  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1 h2.1
                have := TINT_PRO_00026_union_disjoint (μ := TINT_DEF_00048_posVarMeasure νF)
                  (hIic_m u) (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hd
                rw [← hsp] at this
                have hfp := lt_of_le_of_lt (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
                  (lt_of_le_of_lt (measure_le_univ_rn μP (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hP))
                have hfu := lt_of_le_of_lt (hpos_le _ (hIic_m u))
                  (lt_of_le_of_lt (measure_le_univ_rn μP (hIic_m u)) (stieltjesMeasure_isFinite hab hP))
                obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hfu
                obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfp
                simp [g, this, hr1, hr2]
              have hfin_i := lt_of_le_of_lt (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
                (lt_of_le_of_lt (measure_le_univ_rn μP (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hP))
              obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
              rw [hri] at hgu ⊢
              change TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u ≤ ri
              have hgu_r : ri = g v - g u := hgu
              have hm' : TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u ≤ g v - g u := by
                linarith [hm]
              linarith) E hE).symm
      have hneg_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_negVarMeasure νF E = μN E :=
        fun E hE => (borelIcc_measure_unique hab μN (TINT_DEF_00048_negVarMeasure νF)
          (stieltjesMeasure_isFinite hab hN) (fun S hS => by
            rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
            · rw [μN.empty, (TINT_DEF_00048_negVarMeasure νF).empty]
            · rw [stieltjesMeasure_leftAtom hab hN]
              exact (le_antisymm (le_trans (hneg_le _ (fun _ hM => hM (Or.inl (Or.inr rfl)))) (le_of_eq (stieltjesMeasure_leftAtom hab hN))) (TINT_DEF_00015_NNExtReal.zero_le _)).symm
            · refine le_antisymm ?_ (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
              rw [stieltjesMeasure_ioc hab hN hu huv hv,
                  ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
              have hm := (hmin u ⟨hu, le_trans (le_of_lt huv) hv⟩ v ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)).2
              have hfin_i := lt_of_le_of_lt (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
                (lt_of_le_of_lt (measure_le_univ_rn μN (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hN))
              have hhu : (TINT_DEF_00048_negVarMeasure νF (iocSub a b u v)).toReal = h v - h u := by
                have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
                  ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
                  · intro htv; rcases le_or_gt t u with h1' | h1'; exact Or.inl h1'; exact Or.inr ⟨h1', htv⟩
                  · rintro (h1' | ⟨_, h1'⟩); exact le_trans h1' (le_of_lt huv); exact h1'
                have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
                  Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2'.1
                have hun := TINT_PRO_00026_union_disjoint (μ := TINT_DEF_00048_negVarMeasure νF)
                  (hIic_m u) (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hd
                rw [← hsp] at hun
                have hfp := lt_of_le_of_lt (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
                  (lt_of_le_of_lt (measure_le_univ_rn μN (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hN))
                have hfu := lt_of_le_of_lt (hneg_le _ (hIic_m u))
                  (lt_of_le_of_lt (measure_le_univ_rn μN (hIic_m u)) (stieltjesMeasure_isFinite hab hN))
                obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hfu
                obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfp
                simp [h, hun, hr1, hr2]
              obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
              rw [hri] at hhu ⊢
              change TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u ≤ ri
              have hhu_r : ri = h v - h u := hhu
              have hm' : TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u ≤ h v - h u := by linarith [hm]
              linarith) E hE).symm
      exact fun E hE => (borelIcc_measure_unique hab μT (TINT_DEF_00048_totalVarMeasure νF)
        (stieltjesMeasure_isFinite hab hT) (fun S hS => by
          rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
          · rw [μT.empty, (TINT_DEF_00048_totalVarMeasure νF).empty]
          · change μT _ = TINT_DEF_00048_posVarMeasure νF _ + TINT_DEF_00048_negVarMeasure νF _
            rw [stieltjesMeasure_leftAtom hab hT, hpos_eq _ (fun _ hM => hM (Or.inl (Or.inr rfl))),
                hneg_eq _ (fun _ hM => hM (Or.inl (Or.inr rfl))),
                stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN, add_zero]
          · change μT _ = TINT_DEF_00048_posVarMeasure νF _ + TINT_DEF_00048_negVarMeasure νF _
            rw [stieltjesMeasure_ioc hab hT hu huv hv, hpos_eq _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)),
                hneg_eq _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)),
                stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
                ofReal_of_nonneg (sub_nonneg.mpr (hJ.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
                ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
                ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
            exact ext_finite (by linarith [hJ.2.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩, hJ.2.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩])) E hE).symm
    refine ⟨νF, hνF_fin, hνF_a, hνF_ioc,
      fun E hE => by
        rw [htv_eq_T E hE]
        refine le_trans (measure_le_univ_rn μT hE) ?_
        have := stieltjesMeasure_Icc_left hab hT ⟨le_of_lt hab, le_rfl⟩
        rw [show { t : Set.Icc a b | t.1 ≤ b } = Set.univ by ext ⟨_, _, h⟩; simp [h], hJ.2.2.2.1, sub_zero] at this
        rw [this]; exact le_rfl,
      by
        rw [htv_eq_T Set.univ (borelSigmaIcc a b hab).univ_mem]
        have := stieltjesMeasure_Icc_left hab hT ⟨le_of_lt hab, le_rfl⟩
        rw [show { t : Set.Icc a b | t.1 ≤ b } = Set.univ by ext ⟨_, _, h⟩; simp [h], hJ.2.2.2.1, sub_zero] at this
        rw [this, ofReal_of_nonneg (by
          have := hJ.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
          linarith [hJ.2.2.2.1])]; rfl, ?_⟩
    rintro ν' hν'_fin hν'_a hν'_ioc
    have hj1 := TINT_THM_00060_jordan_decomposition νF
    have hj2 := TINT_THM_00060_jordan_decomposition ν'
    have hsum_eq := borelIcc_measure_unique hab
      (addMeasure (TINT_DEF_00048_posVarMeasure νF) (TINT_DEF_00048_negVarMeasure ν'))
      (addMeasure (TINT_DEF_00048_posVarMeasure ν') (TINT_DEF_00048_negVarMeasure νF))
      (add_lt_posInf
        (lt_of_le_of_lt (nn_le_add_right_rn _ _) (hj1.2.2.2.2.1.mp hνF_fin))
        (lt_of_le_of_lt (nn_le_add_left_rn _ _) (hj2.2.2.2.2.1.mp hν'_fin)))
      (fun S hS => by
        have hS_m : S ∈ (borelSigmaIcc a b hab).sets := fun _ hM => hM hS
        have hv_eq : νF S = ν' S := by
          rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
          · rw [νF.empty, ν'.empty]
          · rw [hνF_a, hν'_a]
          · rw [hνF_ioc u v hu huv hv, hν'_ioc u v hu huv hv]
        rcases hj1.2.2.1 S hS_m with ⟨_, hi⟩ | ⟨p1, n1, _, _, hp1, hn1, hv1⟩
        · obtain ⟨r, hr⟩ := hνF_fin S hS_m; rw [hr] at hi; cases hi
        · rcases hj2.2.2.1 S hS_m with ⟨_, hi2⟩ | ⟨p2, n2, _, _, hp2, hn2, hv2⟩
          · rw [hv1] at hv_eq; rw [hi2] at hv_eq; cases hv_eq
          · change TINT_DEF_00048_posVarMeasure νF S + TINT_DEF_00048_negVarMeasure ν' S =
              TINT_DEF_00048_posVarMeasure ν' S + TINT_DEF_00048_negVarMeasure νF S
            rw [hp1, hn2, hp2, hn1]
            have hre : p1 - n1 = p2 - n2 := congrArg Chapter6.DominatedConvergence.extToReal (hv1.symm.trans (hv_eq.trans hv2))
            exact ext_finite (by linarith))
    intro E hE
    have he := hsum_eq E hE
    rcases hj1.2.2.1 E hE with ⟨_, hi⟩ | ⟨p1, n1, _, _, hp1, hn1, hv1⟩
    · obtain ⟨r, hr⟩ := hνF_fin E hE; rw [hr] at hi; cases hi
    · rcases hj2.2.2.1 E hE with ⟨_, hi2⟩ | ⟨p2, n2, _, _, hp2, hn2, hv2⟩
      · obtain ⟨r, hr⟩ := hν'_fin E hE; rw [hr] at hi2; cases hi2
      · change TINT_DEF_00048_posVarMeasure νF E + TINT_DEF_00048_negVarMeasure ν' E =
          TINT_DEF_00048_posVarMeasure ν' E + TINT_DEF_00048_negVarMeasure νF E at he
        rw [hp1, hn2, hp2, hn1] at he
        have : p1 + n2 = p2 + n1 := congrArg TINT_DEF_00015_NNExtReal.toReal he
        rw [hv2, hv1]; congr 1; linarith
  · -- Medida de probabilidad de Cantor–Lebesgue sin átomos sobre `C`
    have hc := TINT_PRO_00050_cantorFun_properties
    have hcg : IsStieltjesGenerator 0 1 TINT_EXA_00005_cantorFun :=
      ⟨hc.2.1.monotoneOn _, fun x _ => (hc.1.tendsto x).mono_left nhdsWithin_le_nhds⟩
    let μc := stieltjesMeasure zero_lt_one hcg
    have hμc_1 : μc Set.univ = 1 := by
      have := stieltjesMeasure_Icc_left zero_lt_one hcg ⟨zero_le_one, le_rfl⟩
      rw [show { t : Set.Icc (0 : ℝ) 1 | t.1 ≤ 1 } = Set.univ by ext ⟨_, _, h⟩; simp [h], hc.2.2.2.1, hc.2.2.1, sub_zero, ofReal_one_rn] at this
      exact this
    have hμc_atom : ∀ x : Set.Icc (0 : ℝ) 1, μc {x} = 0 := fun ⟨t, ht0, ht1⟩ => by
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · exact stieltjesMeasure_leftAtom zero_lt_one hcg
      · let En : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun n => iocSub 0 1 (max 0 (t - 1 / ((n : ℝ) + 1))) t
        have hEn_m : ∀ n, En n ∈ (borelSigmaIcc 0 1 zero_lt_one).sets := fun n => by
          have hlt : max 0 (t - 1 / ((n : ℝ) + 1)) < t := max_lt hpos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          exact fun _ hM => hM (Or.inr ⟨_, t, le_max_left _ _, hlt, ht1, rfl⟩)
        have hEn_anti : Antitone En := antitone_nat_of_succ_le fun n y hy =>
          ⟨lt_of_le_of_lt (max_le_max_left 0 (by
            have : 1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
            linarith)) hy.1, hy.2⟩
        have hEn_inter : (⋂ n, En n) = {⟨t, ht0, ht1⟩} := by
          ext ⟨s, hs0, hs1⟩; simp only [Set.mem_iInter, En, iocSub, Set.mem_setOf_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
          constructor
          · intro hall; refine le_antisymm (hall 0).2 (le_of_not_gt fun hlt => ?_)
            obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - s))
            have h1 : 1 / ((n : ℝ) + 1) < t - s := by
              rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by linarith : 0 < t - s)).mp hn]
            linarith [(hall n).1, le_max_right 0 (t - 1 / ((n : ℝ) + 1))]
          · rintro rfl n; exact ⟨max_lt hpos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]), le_rfl⟩
        have hcont := TINT_PRO_00026_continuity_from_above μc En hEn_m hEn_anti
          (lt_of_le_of_lt (measure_le_univ_rn μc (hEn_m 0)) (stieltjesMeasure_isFinite zero_lt_one hcg))
        rw [hEn_inter] at hcont
        rw [hcont]; refine le_antisymm ?_ (zero_le _)
        have hle_n : ∀ n, μc (En n) ≤ ofReal (TINT_EXA_00005_cantorFun t - TINT_EXA_00005_cantorFun (max 0 (t - 1 / ((n : ℝ) + 1)))) := fun n => by
          rw [stieltjesMeasure_ioc zero_lt_one hcg (le_max_left _ _) (max_lt hpos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])) ht1]
        have htend : Tendsto (fun n : ℕ => TINT_EXA_00005_cantorFun t - TINT_EXA_00005_cantorFun (max 0 (t - 1 / ((n : ℝ) + 1))))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun n : ℕ => max 0 (t - 1 / ((n : ℝ) + 1))) atTop (nhds (max 0 (t - 0))) :=
            tendsto_const_nhds.max (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
          rw [sub_zero, max_eq_right ht0] at h1
          simpa [sub_self] using (tendsto_const_nhds (x := TINT_EXA_00005_cantorFun t)).sub ((hc.1.tendsto t).comp h1)
        rcases lt_or_eq_of_le (le_posInf (TINT_PRO_00023_nnInf (Set.range fun n => μc (En n)))) with hlt | hinf
        · obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hlt
          rw [hreq]
          have hle_r : ∀ n : ℕ, r ≤ TINT_EXA_00005_cantorFun t - TINT_EXA_00005_cantorFun (max 0 (t - 1 / ((n : ℝ) + 1))) := fun n => by
            have hnn : finite r hr ≤ μc (En n) := by rw [← hreq]; exact nnInf_le (Set.mem_range_self n)
            have hle := le_trans hnn (hle_n n)
            rw [ofReal_of_nonneg (sub_nonneg.mpr (hc.2.1 (max_le ht0 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))))] at hle
            exact hle
          exact le_of_eq (ext_finite (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_r)) hr))
        · have hnn : posInf ≤ μc (En 0) := by rw [← hinf]; exact nnInf_le (Set.mem_range_self 0)
          have hle := le_trans hnn (hle_n 0)
          rw [ofReal_of_nonneg (sub_nonneg.mpr (hc.2.1 (max_le ht0 (by linarith))))] at hle
          exact False.elim hle
    have hC_m : (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet) ∈ (borelSigmaIcc 0 1 zero_lt_one).sets := by
      have hopen : IsOpen (TINT_EXA_00003_cantorSet)ᶜ := (TINT_PRO_00015_cantor_structure.2.2.2.2.2.1).isOpen_compl
      simpa [Set.preimage_compl, compl_compl] using (borelSigmaIcc 0 1 zero_lt_one).compl_mem (open_preimage_mem_borelIcc zero_lt_one hopen)
    have hC_comp_0 : μc (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet)ᶜ = 0 := by
      have hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ TINT_EXA_00003_cantorSet,
          ∃ p q : ℚ, (p : ℝ) < t ∧ t < q ∧ Set.Ioo (p : ℝ) q ⊆ Set.Ioo 0 1 \ TINT_EXA_00003_cantorSet ∧
            (∀ s ∈ Set.Ioo (p : ℝ) q, TINT_EXA_00005_cantorFun s = TINT_EXA_00005_cantorFun t) := fun t ht => by
        obtain ⟨u, v, htu, hsub, hconst, _⟩ := hc.2.2.2.2.2.2.1 t ht
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn htu.1
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htu.2
        exact ⟨p, q, hp2, hq1, fun s hs => hsub ⟨lt_trans hp1 hs.1, lt_trans hs.2 hq2⟩,
          fun s hs => hconst s ⟨lt_trans hp1 hs.1, lt_trans hs.2 hq2⟩⟩
      let Srat : Set (ℚ × ℚ) := { r | (r.1 : ℝ) < r.2 ∧ 0 ≤ (r.1 : ℝ) ∧ (r.2 : ℝ) ≤ 1 ∧
        ∀ s1 ∈ Set.Ioo (r.1 : ℝ) r.2, ∀ s2 ∈ Set.Ioo (r.1 : ℝ) r.2,
          TINT_EXA_00005_cantorFun s1 = TINT_EXA_00005_cantorFun s2 }
      have hsub_u : (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet)ᶜ ⊆
          ⋃ r : ℚ × ℚ, if r ∈ Srat then iocSub 0 1 r.1 r.2 else ∅ := fun ⟨t, ht0, ht1⟩ hnt => by
        obtain ⟨p, q, hp, hq, hsub, hconst⟩ := hcov t ⟨⟨ht0, ht1⟩, hnt⟩
        refine Set.mem_iUnion.mpr ⟨(p, q), ?_⟩
        rw [if_pos ⟨lt_trans hp hq,
          by by_contra hn; push Not at hn
             have hm := hsub (show (p : ℝ) / 2 ∈ Set.Ioo (p : ℝ) q by constructor <;> linarith [ht0])
             have hm1 : 0 < (p : ℝ) / 2 := hm.1.1
             linarith,
          by by_contra hn; push Not at hn
             have hm := hsub (show (1 + (q : ℝ)) / 2 ∈ Set.Ioo (p : ℝ) q by constructor <;> linarith [ht1])
             have hm2 : (1 + (q : ℝ)) / 2 < 1 := hm.1.2
             linarith,
          fun s1 h1 s2 h2 => (hconst s1 h1).trans (hconst s2 h2).symm⟩]
        exact ⟨hp, le_of_lt hq⟩
      have hterm_0 : ∀ r : ℚ × ℚ, μc (if r ∈ Srat then iocSub 0 1 r.1 r.2 else ∅) = 0 := fun r => by
        split_ifs with hr
        · rw [stieltjesMeasure_ioc zero_lt_one hcg hr.2.1 hr.1 hr.2.2.1]
          have heq_f : TINT_EXA_00005_cantorFun r.2 = TINT_EXA_00005_cantorFun r.1 := by
            have h1 := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioo (r.1 : ℝ) r.2) (hc.1.tendsto r.1)
            have h2 := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioo (r.1 : ℝ) r.2) (hc.1.tendsto r.2)
            let mid := ((r.1 : ℝ) + r.2) / 2
            have hm : mid ∈ Set.Ioo (r.1 : ℝ) r.2 := ⟨by dsimp [mid]; linarith [hr.1], by dsimp [mid]; linarith [hr.1]⟩
            have hc1 : TINT_EXA_00005_cantorFun r.1 = TINT_EXA_00005_cantorFun mid := by
              have hcl : ∀ ε > 0, |TINT_EXA_00005_cantorFun r.1 - TINT_EXA_00005_cantorFun mid| < ε := fun ε hε => by
                obtain ⟨δ, hδ, hδp⟩ := Metric.continuous_iff.mp hc.1 r.1 ε hε
                let s := min mid (r.1 + δ / 2)
                have hs : s ∈ Set.Ioo (r.1 : ℝ) r.2 := ⟨lt_min hm.1 (by linarith), lt_of_le_of_lt (min_le_left _ _) hm.2⟩
                rw [← hr.2.2.2 s hs mid hm]
                have := hδp s (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [min_le_right mid (r.1 + δ / 2)])
                rw [Real.dist_eq, abs_sub_comm] at this; exact this
              exact le_antisymm
                (le_of_forall_pos_le_add fun ε hε => by have := hcl ε hε; linarith [(abs_lt.mp this).2])
                (le_of_forall_pos_le_add fun ε hε => by have := hcl ε hε; linarith [(abs_lt.mp this).1])
            have hc2 : TINT_EXA_00005_cantorFun r.2 = TINT_EXA_00005_cantorFun mid := by
              have hcl : ∀ ε > 0, |TINT_EXA_00005_cantorFun r.2 - TINT_EXA_00005_cantorFun mid| < ε := fun ε hε => by
                obtain ⟨δ, hδ, hδp⟩ := Metric.continuous_iff.mp hc.1 r.2 ε hε
                let s := max mid (r.2 - δ / 2)
                have hs : s ∈ Set.Ioo (r.1 : ℝ) r.2 := ⟨lt_of_lt_of_le hm.1 (le_max_left _ _), max_lt hm.2 (by linarith)⟩
                rw [← hr.2.2.2 s hs mid hm]
                have := hδp s (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [le_max_right mid (r.2 - δ / 2)])
                rw [Real.dist_eq, abs_sub_comm] at this; exact this
              exact le_antisymm
                (le_of_forall_pos_le_add fun ε hε => by have := hcl ε hε; linarith [(abs_lt.mp this).2])
                (le_of_forall_pos_le_add fun ε hε => by have := hcl ε hε; linarith [(abs_lt.mp this).1])
            linarith
          rw [heq_f, sub_self, ofReal_zero_rn]
        · exact μc.empty
      obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
      have hsub_nat : (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet)ᶜ ⊆
          ⋃ n : ℕ, if e n ∈ Srat then iocSub 0 1 (e n).1 (e n).2 else ∅ := fun x hx => by
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hsub_u hx)
        obtain ⟨n, rfl⟩ := he r; exact Set.mem_iUnion.mpr ⟨n, hr⟩
      exact le_antisymm (le_trans (measure_mono_rn μc ((borelSigmaIcc 0 1 zero_lt_one).compl_mem hC_m)
        ((borelSigmaIcc 0 1 zero_lt_one).iUnion_mem _ fun n => by
          by_cases hr : e n ∈ Srat
          · rw [if_pos hr]; exact fun _ hM => hM (Or.inr ⟨_, _, hr.2.1, hr.1, hr.2.2.1, rfl⟩)
          · rw [if_neg hr]; simpa [Set.compl_univ] using (borelSigmaIcc 0 1 zero_lt_one).compl_mem (borelSigmaIcc 0 1 zero_lt_one).univ_mem)
        hsub_nat) (le_of_eq (measure_null_iUnion_rn μc _ (fun n => by
          by_cases hr : e n ∈ Srat
          · rw [if_pos hr]; exact fun _ hM => hM (Or.inr ⟨_, _, hr.2.1, hr.1, hr.2.2.1, rfl⟩)
          · rw [if_neg hr]; simpa [Set.compl_univ] using (borelSigmaIcc 0 1 zero_lt_one).compl_mem (borelSigmaIcc 0 1 zero_lt_one).univ_mem)
        fun n => hterm_0 (e n)))) (zero_le _)
    have hμc_C : μc (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet) = 1 := by
      have hsp := TINT_PRO_00026_union_disjoint μc hC_m ((borelSigmaIcc 0 1 zero_lt_one).compl_mem hC_m) disjoint_compl_right
      rw [Set.union_compl_self, hμc_1, hC_comp_0, add_zero] at hsp; exact hsp.symm
    have hlam_C : lebesgueIcc 0 1 zero_lt_one (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet) = 0 := by
      change TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet)) = 0
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      have hCm1D := borelR_subset_lebesgue1D (borelIcc_image_mem_borelR zero_lt_one hC_m)
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype] at hCm1D
      exact le_antisymm (le_trans (measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D hCm1D
        TINT_COR_00006_cantor.2.1 Set.inter_subset_left) (le_of_eq TINT_COR_00006_cantor.2.2.2)) (zero_le _)
    exact ⟨μc, hμc_1, hμc_atom, hμc_C,
      ⟨Subtype.val ⁻¹' TINT_EXA_00003_cantorSet, (Subtype.val ⁻¹' TINT_EXA_00003_cantorSet)ᶜ,
       hC_m, (borelSigmaIcc 0 1 zero_lt_one).compl_mem hC_m, disjoint_compl_right,
       Set.union_compl_self _, hC_comp_0, hlam_C⟩⟩
  · -- Parte (3): Diferenciación de medidas `ν_F(B(x, r)) / (2r) → F'(x)` `λ₁`-c.t.p. en `(a, b)`
    intro F hf hrc
    have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
    have hrcT := varCum_rightContinuous hab hf hrc
    let hP : IsStieltjesGenerator a b (TINT_DEF_00044_posVar a F) := ⟨hJ.2.1, fun x hx => by
      have heq : TINT_DEF_00044_posVar a F = fun t => (TINT_DEF_00044_varCum a F t + (F t - F a)) / 2 :=
        funext fun t => by unfold TINT_DEF_00044_posVar; ring
      rw [heq]; exact ((hrcT x hx).add ((hrc x hx).sub_const (F a))).div_const 2⟩
    let hN : IsStieltjesGenerator a b (TINT_DEF_00044_negVar a F) := ⟨hJ.2.2.1, fun x hx => by
      have heq : TINT_DEF_00044_negVar a F = fun t => (TINT_DEF_00044_varCum a F t - (F t - F a)) / 2 :=
        funext fun t => by unfold TINT_DEF_00044_negVar; ring
      rw [heq]; exact ((hrcT x hx).sub ((hrc x hx).sub_const (F a))).div_const 2⟩
    let μP := stieltjesMeasure hab hP
    let μN := stieltjesMeasure hab hN
    let νF := signedOfPosFin μP μN (stieltjesMeasure_isFinite hab hN)
    have hνF_fin : TINT_DEF_00047_IsFiniteSigned νF := fun E _ => by
      obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
      exact ⟨rp - (μN E).toReal, by dsimp [νF, signedOfPosFin]; rw [hrp]⟩
    have hνF_a : νF (leftAtom a b hab) = .finite 0 := by
      dsimp [νF, signedOfPosFin]; rw [stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN]
      simp [zero_def]
    have hνF_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u) :=
      fun u v hu huv hv => by
        dsimp [νF, signedOfPosFin]
        rw [stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
            ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
            ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
        show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u) -
          (TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u)) = .finite (F v - F u)
        congr 1
        have hdecomp_v := hJ.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩
        have hdecomp_u := hJ.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩
        linarith
    have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hf
    have hNP := TINT_THM_00053_lebesgue_monotone_diff hab hJ.2.1
    have hNN := TINT_THM_00053_lebesgue_monotone_diff hab hJ.2.2.1
    have hdiff_mono : ∀ (G : ℝ → ℝ) (hG : IsStieltjesGenerator a b G) (x : ℝ),
        x ∈ Set.Ioo a b → ∀ L : ℝ, HasDerivAt G L x →
        Tendsto (fun r : ℝ => (stieltjesMeasure hab hG (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))).toReal / (2 * r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      intro G hG x hx L hL
      have hL_nn : 0 ≤ L := by
        by_contra hlt; push Not at hlt
        obtain ⟨δ0, hδ0, hδ0p⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hL) (-L / 2) (by linarith)
        let s := min (δ0 / 2) ((b - x) / 2)
        have hs0 : 0 < s := lt_min (by linarith) (by linarith [hx.2])
        have h1 := hδ0p (show x + s ≠ x by linarith) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs0]; linarith [min_le_left (δ0 / 2) ((b - x) / 2)])
        rw [slope_def_field, Real.dist_eq, add_sub_cancel_left] at h1
        have h2 : (G (x + s) - G x) / s < 0 := by linarith [(abs_lt.mp h1).2]
        have h3 : 0 ≤ G (x + s) - G x := sub_nonneg.mpr (hG.1 ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨by linarith [hx.1], by linarith [hx.2, min_le_right (δ0 / 2) ((b - x) / 2)]⟩ (by linarith))
        linarith [div_nonneg h3 (le_of_lt hs0)]
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ0, hδ0, hδ0p⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hL) (ε / 2) (by linarith)
      let δ := min δ0 (min (x - a) (b - x)) / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity [hx.1, hx.2]
      refine ⟨δ, hδ_pos, fun r hr hdist => ?_⟩
      have hr0 : 0 < r := hr
      have hr_lt : r < δ := by simpa [Real.dist_eq, abs_of_pos hr0] using hdist
      have hδ_le_δ0 : δ ≤ δ0 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hδ_le_xa : δ ≤ (x - a) / 2 := div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
      have hδ_le_bx : δ ≤ (b - x) / 2 := div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
      have hxmr : a ≤ x - r := by linarith [hx.1]
      have hxpr : x + r ≤ b := by linarith [hx.2]
      have hup : (stieltjesMeasure hab hG (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))).toReal ≤
          G (x + r) - G (x - r) := by
        have hsub : Subtype.val ⁻¹' Set.Ioo (x - r) (x + r) ⊆ iocSub a b (x - r) (x + r) :=
          fun _ ht => ⟨ht.1, le_of_lt ht.2⟩
        have hm := measure_mono_rn (stieltjesMeasure hab hG) (open_preimage_mem_borelIcc hab isOpen_Ioo)
          (fun _ hM => hM (Or.inr ⟨x - r, x + r, hxmr, by linarith, hxpr, rfl⟩)) hsub
        rw [stieltjesMeasure_ioc hab hG hxmr (by linarith) hxpr,
            ofReal_of_nonneg (sub_nonneg.mpr (hG.1 ⟨hxmr, by linarith⟩ ⟨by linarith, hxpr⟩ (by linarith)))] at hm
        exact toReal_le_toReal (finite_lt_posInf _ _) hm
      have hlo_t : ∀ s : ℝ, 0 < s → s < r →
          G (x + s) - G (x - s) ≤ (stieltjesMeasure hab hG (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))).toReal :=
        fun s hs0 hsr => by
          have hax : a ≤ x - s := by linarith [hxmr, hsr]
          have hxb : x + s ≤ b := by linarith [hxpr, hsr]
          have hm := measure_mono_rn (stieltjesMeasure hab hG)
            (fun _ hM => hM (Or.inr ⟨x - s, x + s, hax, by linarith, hxb, rfl⟩))
            (open_preimage_mem_borelIcc hab isOpen_Ioo)
            (fun t ht => by
              change x - r < t.1 ∧ t.1 < x + r
              exact ⟨by linarith [ht.1, hsr], by linarith [ht.2, hsr]⟩)
          rw [stieltjesMeasure_ioc hab hG hax (by linarith) hxb,
              ofReal_of_nonneg (sub_nonneg.mpr (hG.1 ⟨hax, by linarith⟩ ⟨by linarith, hxb⟩ (by linarith)))] at hm
          have hfin_G := lt_of_le_of_lt (measure_le_univ_rn (stieltjesMeasure hab hG)
            (open_preimage_mem_borelIcc hab (U := Set.Ioo (x - r) (x + r)) isOpen_Ioo)) (stieltjesMeasure_isFinite hab hG)
          have hsub_nn : 0 ≤ G (x + s) - G (x - s) := sub_nonneg.mpr (hG.1 ⟨hax, by linarith⟩ ⟨by linarith, hxb⟩ (by linarith))
          exact (toReal_le_toReal hfin_G hm : (finite (G (x + s) - G (x - s)) hsub_nn).toReal ≤ _)
      have h_b1 : |((G (x + r) - G x) / r) - L| < ε / 2 := by
        have := hδ0p (show x + r ≠ x by linarith) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr0]; linarith)
        simpa [slope_def_field, Real.dist_eq] using this
      have h_b2 : |((G x - G (x - r)) / r) - L| < ε / 2 := by
        have := hδ0p (show x - r ≠ x by linarith) (by rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr0]; linarith)
        rw [slope_def_field, Real.dist_eq] at this
        have heq : (G (x - r) - G x) / (x - r - x) = (G x - G (x - r)) / r := by field_simp [ne_of_gt hr0]; ring
        rwa [heq] at this
      have hup_q : (stieltjesMeasure hab hG (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))).toReal / (2 * r) < L + ε := by
        have : (G (x + r) - G (x - r)) / (2 * r) = ((G (x + r) - G x) / r + (G x - G (x - r)) / r) / 2 := by
          field_simp [ne_of_gt hr0]; ring
        have hq := div_le_div_of_nonneg_right hup (by linarith : (0 : ℝ) ≤ 2 * r)
        linarith [(abs_lt.mp h_b1).2, (abs_lt.mp h_b2).2]
      have hlo_q : L - ε < (stieltjesMeasure hab hG (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))).toReal / (2 * r) := by
        let α := max (1 / 2) (1 - ε / (4 * (L + ε + 1)))
        have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hα_lt1 : α < 1 := max_lt (by norm_num) (by linarith [div_pos hε (by linarith : 0 < 4 * (L + ε + 1))])
        let s := α * r
        have hs0 : 0 < s := mul_pos hα_pos hr0
        have hsr : s < r := by nlinarith
        have hb1' : |((G (x + s) - G x) / s) - L| < ε / 2 := by
          have := hδ0p (show x + s ≠ x by linarith) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs0]; linarith)
          simpa [slope_def_field, Real.dist_eq] using this
        have hb2' : |((G x - G (x - s)) / s) - L| < ε / 2 := by
          have := hδ0p (show x - s ≠ x by linarith) (by rw [Real.dist_eq, show x - s - x = -s by ring, abs_neg, abs_of_pos hs0]; linarith)
          rw [slope_def_field, Real.dist_eq] at this
          have heq : (G (x - s) - G x) / (x - s - x) = (G x - G (x - s)) / s := by field_simp [ne_of_gt hs0]; ring
          rwa [heq] at this
        have havg : L - ε / 2 < ((G (x + s) - G x) / s + (G x - G (x - s)) / s) / 2 := by
          linarith [(abs_lt.mp hb1').1, (abs_lt.mp hb2').1]
        have hrel : (G (x + s) - G (x - s)) / (2 * r) = α * (((G (x + s) - G x) / s + (G x - G (x - s)) / s) / 2) := by
          dsimp [s]; field_simp [ne_of_gt hα_pos, ne_of_gt hr0]; ring
        have hq := div_le_div_of_nonneg_right (hlo_t s hs0 hsr) (by linarith : (0 : ℝ) ≤ 2 * r)
        by_cases hLε : L - ε / 2 ≤ 0
        · linarith [div_nonneg (TINT_DEF_00015_NNExtReal.toReal_nonneg (stieltjesMeasure hab hG (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r)))) (by linarith : (0 : ℝ) ≤ 2 * r)]
        · push Not at hLε
          have h1 : α * (L - ε / 2) ≥ (1 - ε / (4 * (L + ε + 1))) * (L - ε / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hLε)
          have h2 : L - ε < (1 - ε / (4 * (L + ε + 1))) * (L - ε / 2) := by
            have : (ε / (4 * (L + ε + 1))) * (L - ε / 2) < ε / 4 := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 4 * (L + ε + 1))]; nlinarith
            linarith
          have h3 : α * (L - ε / 2) < α * (((G (x + s) - G x) / s + (G x - G (x - s)) / s) / 2) :=
            mul_lt_mul_of_pos_left havg hα_pos
          linarith
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    refine ⟨νF, hνF_fin, hνF_a, hνF_ioc, ?_⟩
    let Z := { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_posVar a F) L x } ∪
             { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt (TINT_DEF_00044_negVar a F) L x }
    refine ⟨Z, TINT_DEF_00022_lebesgueSigma1D.union_mem hNP.1 hNN.1,
      le_antisymm (le_trans (measure_union_le_rn _ hNP.1 hNN.1) (by rw [hNP.2.1, hNN.2.1, add_zero])) (zero_le _),
      fun x hx hxI => ?_⟩
    have hPex : ∃ LP, HasDerivAt (TINT_DEF_00044_posVar a F) LP x := by
      by_contra hn; exact hx (Or.inl ⟨⟨le_of_lt hxI.1, le_of_lt hxI.2⟩, hn⟩)
    have hNex : ∃ LN, HasDerivAt (TINT_DEF_00044_negVar a F) LN x := by
      by_contra hn; exact hx (Or.inr ⟨⟨le_of_lt hxI.1, le_of_lt hxI.2⟩, hn⟩)
    obtain ⟨LP, hLP⟩ := hPex; obtain ⟨LN, hLN⟩ := hNex
    have hF_d : HasDerivAt F (LP - LN) x := by
      have heq : ∀ᶠ t in nhds x, F t = TINT_DEF_00044_posVar a F t - TINT_DEF_00044_negVar a F t + F a :=
        Filter.mem_of_superset (Ioo_mem_nhds hxI.1 hxI.2) fun t ht =>
          eq_add_of_sub_eq (hJ.2.2.2.2.2.2.1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      exact ((hLP.sub hLN).add_const (F a)).congr_of_eventuallyEq heq
    have hsub_t := (hdiff_mono _ hP x hxI LP hLP).sub (hdiff_mono _ hN x hxI LN hLN)
    rw [hF_d.deriv]
    refine hsub_t.congr' (Eventually.of_forall fun r => ?_)
    have hfinP := lt_of_le_of_lt (measure_le_univ_rn μP (open_preimage_mem_borelIcc hab (U := Set.Ioo (x - r) (x + r)) isOpen_Ioo)) (stieltjesMeasure_isFinite hab hP)
    obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp hfinP
    dsimp [νF, signedOfPosFin]; rw [hrp]
    exact (sub_div rp ((μN (Subtype.val ⁻¹' Set.Ioo (x - r) (x + r))).toReal) (2 * r)).symm

/-- `TINT-THM-00064` (Parte 1 — variaciones exactas de Jordan y ortogonalidad, y Parte 2a —
equivalencia `F ∈ AC([a, b]) ↔ ν_F ≪ λ₁`): para toda `F ∈ BV([a, b])` continua por la derecha
en `[a, b)`, la medida con signo `ν_F = μ_{P_F} - μ_{N_F}` satisface
`ν_F⁺ = μ_{P_F}`, `ν_F⁻ = μ_{N_F}`, `μ_{P_F} ⊥ μ_{N_F}`, `|ν_F| = μ_{T_F}`, y además
`F ∈ AC([a, b]) ↔ ν_F ≪ λ₁`. -/
theorem TINT_THM_00064_jordan_variations_and_ac {a b : ℝ} (hab : a < b)
    (F : ℝ → ℝ) (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) :
    ∃ (νF : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab))
      (μP μN μT : TINT_DEF_00020_Measure (borelSigmaIcc a b hab)),
      TINT_DEF_00047_IsFiniteSigned νF ∧
      νF (leftAtom a b hab) = .finite 0 ∧
      (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u)) ∧
      (∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
        μP (iocSub a b u v) = ofReal (TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u) ∧
        μN (iocSub a b u v) = ofReal (TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u) ∧
        μT (iocSub a b u v) = ofReal (TINT_DEF_00044_varCum a F v - TINT_DEF_00044_varCum a F u)) ∧
      (∀ E ∈ (borelSigmaIcc a b hab).sets,
        TINT_DEF_00048_posVarMeasure νF E = μP E ∧
        TINT_DEF_00048_negVarMeasure νF E = μN E ∧
        TINT_DEF_00048_totalVarMeasure νF E = μT E) ∧
      TINT_DEF_00048_MutuallySingular μP μN ∧
      (TINT_DEF_00045_IsACOnIcc a b F ↔ TINT_DEF_00049_AbsContSigned νF (lebesgueIcc a b hab)) := by
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  have hrcT := varCum_rightContinuous hab hf hrc
  let hP : IsStieltjesGenerator a b (TINT_DEF_00044_posVar a F) := ⟨hJ.2.1, fun x hx => by
    have heq : TINT_DEF_00044_posVar a F = fun t => (TINT_DEF_00044_varCum a F t + (F t - F a)) / 2 :=
      funext fun t => by unfold TINT_DEF_00044_posVar; ring
    rw [heq]; exact ((hrcT x hx).add ((hrc x hx).sub tendsto_const_nhds)).div_const 2⟩
  let hN : IsStieltjesGenerator a b (TINT_DEF_00044_negVar a F) := ⟨hJ.2.2.1, fun x hx => by
    have heq : TINT_DEF_00044_negVar a F = fun t => (TINT_DEF_00044_varCum a F t - (F t - F a)) / 2 :=
      funext fun t => by unfold TINT_DEF_00044_negVar; rfl
    rw [heq]; exact ((hrcT x hx).sub ((hrc x hx).sub tendsto_const_nhds)).div_const 2⟩
  let hT : IsStieltjesGenerator a b (TINT_DEF_00044_varCum a F) := ⟨hJ.1, hrcT⟩
  let μP := stieltjesMeasure hab hP
  let μN := stieltjesMeasure hab hN
  let μT := stieltjesMeasure hab hT
  let νF := signedOfPosFin μP μN (stieltjesMeasure_isFinite hab hN)
  have hνF_fin : TINT_DEF_00047_IsFiniteSigned νF := fun E _ => by
    obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
    exact ⟨rp - (μN E).toReal, by dsimp [νF, signedOfPosFin]; rw [hrp]⟩
  have hνF_a : νF (leftAtom a b hab) = .finite 0 := by
    dsimp [νF, signedOfPosFin]; rw [stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN]
    simp [zero_def]
  have hνF_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u) :=
    fun u v hu huv hv => by
      dsimp [νF, signedOfPosFin]
      rw [stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
          ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
          ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
      show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u) -
        (TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u)) = .finite (F v - F u)
      congr 1
      have hdecomp_v := hJ.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩
      have hdecomp_u := hJ.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩
      linarith
  have hj := TINT_THM_00060_jordan_decomposition νF
  have hpos_le : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_posVarMeasure νF E ≤ μP E :=
    fun E hE => ((hj.2.2.2.2.2.2.1 μP μN (stieltjesMeasure_isFinite hab hN) (fun A _ => by
      obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
      obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μN ‹_›) (stieltjesMeasure_isFinite hab hN))
      exact Or.inr ⟨r1, r2, hr1, hr2, h1, h2, by dsimp [νF, signedOfPosFin]; rw [h1, h2]; rfl⟩)).1 E hE).1
  have hneg_le : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_negVarMeasure νF E ≤ μN E :=
    fun E hE => ((hj.2.2.2.2.2.2.1 μP μN (stieltjesMeasure_isFinite hab hN) (fun A _ => by
      obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μP ‹_›) (stieltjesMeasure_isFinite hab hP))
      obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μN ‹_›) (stieltjesMeasure_isFinite hab hN))
      exact Or.inr ⟨r1, r2, hr1, hr2, h1, h2, by dsimp [νF, signedOfPosFin]; rw [h1, h2]; rfl⟩)).1 E hE).2
  have hIic_m : ∀ w : ℝ, { t : Set.Icc a b | t.1 ≤ w } ∈ (borelSigmaIcc a b hab).sets := fun w => by
    change Subtype.val ⁻¹' Set.Iic w ∈ (borelSigmaIcc a b hab).sets
    have hw : Set.Iic w ∈ TINT_DEF_00019_borelSigmaR.sets := by
      have ho : IsOpen (Set.Iic w)ᶜ := isClosed_Iic.isOpen_compl
      simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hM => hM ho)
    exact borelR_preimage_mem_borelIcc hab hw
  let g : ℝ → ℝ := fun x => (TINT_DEF_00048_posVarMeasure νF { t : Set.Icc a b | t.1 ≤ x }).toReal
  let h : ℝ → ℝ := fun x => (TINT_DEF_00048_negVarMeasure νF { t : Set.Icc a b | t.1 ≤ x }).toReal
  have hgm : MonotoneOn g (Set.Icc a b) := fun u _ v _ huv =>
    toReal_le_toReal (lt_of_le_of_lt (hpos_le { t : Set.Icc a b | t.1 ≤ v } (hIic_m v))
      (lt_of_le_of_lt (measure_le_univ_rn μP (hIic_m v)) (stieltjesMeasure_isFinite hab hP)))
      (measure_mono_rn _ (hIic_m u) (hIic_m v) fun _ ht => le_trans ht huv)
  have hhm : MonotoneOn h (Set.Icc a b) := fun u _ v _ huv =>
    toReal_le_toReal (lt_of_le_of_lt (hneg_le { t : Set.Icc a b | t.1 ≤ v } (hIic_m v))
      (lt_of_le_of_lt (measure_le_univ_rn μN (hIic_m v)) (stieltjesMeasure_isFinite hab hN)))
      (measure_mono_rn _ (hIic_m u) (hIic_m v) fun _ ht => le_trans ht huv)
  have hgh_eq : ∀ x ∈ Set.Icc a b, F x - F a = g x - h x := fun x hx => by
    have hI_m := hIic_m x
    have h1 : νF { t : Set.Icc a b | t.1 ≤ x } = .finite (F x - F a) := by
      dsimp [νF, signedOfPosFin]
      rw [stieltjesMeasure_Icc_left hab hP hx, stieltjesMeasure_Icc_left hab hN hx,
          ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨le_rfl, le_of_lt hab⟩ hx hx.1)),
          ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨le_rfl, le_of_lt hab⟩ hx hx.1))]
      show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F x - TINT_DEF_00044_posVar a F a) -
        (TINT_DEF_00044_negVar a F x - TINT_DEF_00044_negVar a F a)) = .finite (F x - F a)
      congr 1; linarith [hJ.2.2.2.2.2.2.1 x hx, hJ.2.2.2.2.1, hJ.2.2.2.2.2.1]
    rcases hj.2.2.1 _ hI_m with ⟨hpi, _⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
    · have := hpos_le _ hI_m; rw [hpi] at this
      exact False.elim (not_lt_of_ge this (lt_of_le_of_lt (measure_le_univ_rn μP hI_m) (stieltjesMeasure_isFinite hab hP)))
    · have hre : F x - F a = rp - rn := congrArg Chapter6.DominatedConvergence.extToReal (h1.symm.trans hv)
      have hg' : g x = rp := by dsimp [g]; rw [hrpe]; rfl
      have hh' : h x = rn := by dsimp [h]; rw [hrne]; rfl
      rw [hg', hh']; exact hre
  have hmin := (hJ.2.2.2.2.2.2.2.2 (fun x => g x + F a) h (hgm.add_const _) hhm (fun x hx => by linarith [hgh_eq x hx])).1
  have hpos_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_posVarMeasure νF E = μP E :=
    fun E hE => (borelIcc_measure_unique hab μP (TINT_DEF_00048_posVarMeasure νF)
      (stieltjesMeasure_isFinite hab hP) (fun S hS => by
        rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
        · rw [μP.empty, (TINT_DEF_00048_posVarMeasure νF).empty]
        · rw [stieltjesMeasure_leftAtom hab hP]
          exact (le_antisymm (le_trans (hpos_le _ (fun _ hM => hM (Or.inl (Or.inr rfl)))) (le_of_eq (stieltjesMeasure_leftAtom hab hP))) (TINT_DEF_00015_NNExtReal.zero_le _)).symm
        · refine le_antisymm ?_ (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
          rw [stieltjesMeasure_ioc hab hP hu huv hv,
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
          have hm := (hmin u ⟨hu, le_trans (le_of_lt huv) hv⟩ v ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)).1
          have hgu : (TINT_DEF_00048_posVarMeasure νF (iocSub a b u v)).toReal = g v - g u := by
            have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
              ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
              · intro htv; rcases le_or_gt t u with h1' | h1'; exact Or.inl h1'; exact Or.inr ⟨h1', htv⟩
              · rintro (h1' | ⟨_, h1'⟩); exact le_trans h1' (le_of_lt huv); exact h1'
            have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
              Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2'.1
            have hun := TINT_PRO_00026_union_disjoint (μ := TINT_DEF_00048_posVarMeasure νF)
              (hIic_m u) (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hd
            rw [← hsp] at hun
            have hfp := lt_of_le_of_lt (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
              (lt_of_le_of_lt (measure_le_univ_rn μP (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hP))
            have hfu := lt_of_le_of_lt (hpos_le _ (hIic_m u))
              (lt_of_le_of_lt (measure_le_univ_rn μP (hIic_m u)) (stieltjesMeasure_isFinite hab hP))
            obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hfu
            obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfp
            simp [g, hun, hr1, hr2]
          have hfin_i := lt_of_le_of_lt (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
            (lt_of_le_of_lt (measure_le_univ_rn μP (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hP))
          obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
          rw [hri] at hgu ⊢
          change TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u ≤ ri
          have hgu_r : ri = g v - g u := hgu
          linarith [hm]) E hE).symm
  have hneg_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_negVarMeasure νF E = μN E :=
    fun E hE => (borelIcc_measure_unique hab μN (TINT_DEF_00048_negVarMeasure νF)
      (stieltjesMeasure_isFinite hab hN) (fun S hS => by
        rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
        · rw [μN.empty, (TINT_DEF_00048_negVarMeasure νF).empty]
        · rw [stieltjesMeasure_leftAtom hab hN]
          exact (le_antisymm (le_trans (hneg_le _ (fun _ hM => hM (Or.inl (Or.inr rfl)))) (le_of_eq (stieltjesMeasure_leftAtom hab hN))) (TINT_DEF_00015_NNExtReal.zero_le _)).symm
        · refine le_antisymm ?_ (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
          rw [stieltjesMeasure_ioc hab hN hu huv hv,
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
          have hm := (hmin u ⟨hu, le_trans (le_of_lt huv) hv⟩ v ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)).2
          have hhu : (TINT_DEF_00048_negVarMeasure νF (iocSub a b u v)).toReal = h v - h u := by
            have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
              ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
              · intro htv; rcases le_or_gt t u with h1' | h1'; exact Or.inl h1'; exact Or.inr ⟨h1', htv⟩
              · rintro (h1' | ⟨_, h1'⟩); exact le_trans h1' (le_of_lt huv); exact h1'
            have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
              Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2'.1
            have hun := TINT_PRO_00026_union_disjoint (μ := TINT_DEF_00048_negVarMeasure νF)
              (hIic_m u) (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hd
            rw [← hsp] at hun
            have hfp := lt_of_le_of_lt (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
              (lt_of_le_of_lt (measure_le_univ_rn μN (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hN))
            have hfu := lt_of_le_of_lt (hneg_le _ (hIic_m u))
              (lt_of_le_of_lt (measure_le_univ_rn μN (hIic_m u)) (stieltjesMeasure_isFinite hab hN))
            obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hfu
            obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfp
            simp [h, hun, hr1, hr2]
          have hfin_i := lt_of_le_of_lt (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
            (lt_of_le_of_lt (measure_le_univ_rn μN (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hN))
          obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
          rw [hri] at hhu ⊢
          change TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u ≤ ri
          have hhu_r : ri = h v - h u := hhu
          linarith [hm]) E hE).symm
  have htv_eq_T : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_totalVarMeasure νF E = μT E :=
    fun E hE => (borelIcc_measure_unique hab μT (TINT_DEF_00048_totalVarMeasure νF)
      (stieltjesMeasure_isFinite hab hT) (fun S hS => by
        rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
        · rw [μT.empty, (TINT_DEF_00048_totalVarMeasure νF).empty]
        · change μT _ = TINT_DEF_00048_posVarMeasure νF _ + TINT_DEF_00048_negVarMeasure νF _
          rw [stieltjesMeasure_leftAtom hab hT, hpos_eq _ (fun _ hM => hM (Or.inl (Or.inr rfl))),
              hneg_eq _ (fun _ hM => hM (Or.inl (Or.inr rfl))),
              stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN, add_zero]
        · change μT _ = TINT_DEF_00048_posVarMeasure νF _ + TINT_DEF_00048_negVarMeasure νF _
          rw [stieltjesMeasure_ioc hab hT hu huv hv, hpos_eq _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)),
              hneg_eq _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)),
              stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
          exact ext_finite (by linarith [hJ.2.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩, hJ.2.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩])) E hE).symm
  have hsing : TINT_DEF_00048_MutuallySingular μP μN := by
    obtain ⟨A, B, hA, hB, hd, hunion, h1, h2⟩ := hj.2.2.2.1
    exact ⟨A, B, hA, hB, hd, hunion, by rwa [← hpos_eq B hB], by rwa [← hneg_eq A hA]⟩
  have hAC_iff : TINT_DEF_00045_IsACOnIcc a b F ↔ TINT_DEF_00049_AbsContSigned νF (lebesgueIcc a b hab) := by
    constructor
    · intro hAC E hE hlam0
      -- `|νF|(E) = μT(E) = ∫_{E} |F'| dλ₁ = 0` por `TINT-THM-00056` y unicidad de Borel
      let fp : ℝ → ℝ := fun x =>
        if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt F L x } then deriv F x else 0
      let g : ℝ → TINT_DEF_00015_NNExtReal := fun t => ofReal |fp t|
      have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hf
      have hg_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D g := by
        have h1 := (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D h54.2.2.1 h54.2.2.1).2.2.2.1
        convert h1 using 1
        funext x; dsimp [g, ofRealFun, extAbs]; rw [ofReal_of_nonneg (abs_nonneg _)]
      let μind := TINT_COR_00007_inducedMeasure TINT_DEF_00022_lebesgueMeasure1D hg_m
      let μabs : TINT_DEF_00020_Measure (borelSigmaIcc a b hab) :=
        { toFun := fun A => μind (Subtype.val '' A)
          empty := by simp [μind.empty]
          iUnion_disjoint := fun A hA hd => by
            rw [Set.image_iUnion]
            exact μind.iUnion_disjoint (fun n => Subtype.val '' A n)
              (fun n => borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (hA n)))
              (fun i j hij => Set.disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ =>
                Set.disjoint_left.mp (hd hij) hx (Subtype.ext (hxe.trans hye.symm) ▸ hy)) }
      have hftc_T := (TINT_THM_00056_lebesgue_ftc hab F).2.1 hAC
      have hμT_eq_abs : ∀ A ∈ (borelSigmaIcc a b hab).sets, μT A = μabs A :=
        borelIcc_measure_unique hab μT μabs (stieltjesMeasure_isFinite hab hT) fun S hS => by
          rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
          · rw [μT.empty, μabs.empty]
          · rw [stieltjesMeasure_leftAtom hab hT]
            have himg : Subtype.val '' leftAtom a b hab = Set.Icc a a := by
              ext t; simp [leftAtom, le_antisymm_iff]
            have h0 : μabs (leftAtom a b hab) = 0 := by
              change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' leftAtom a b hab) g = 0
              rw [himg, Set.Icc_self]
              exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D g g).2.2.2 {a}
                (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2
            exact h0.symm
          · rw [stieltjesMeasure_ioc hab hT hu huv hv]
            have hTv := hftc_T v ⟨le_trans hu (le_of_lt huv), hv⟩
            have hTu := hftc_T u ⟨hu, le_trans (le_of_lt huv) hv⟩
            have hTu_nn : 0 ≤ TINT_DEF_00044_varCum a F u := by
              have ha0 : TINT_DEF_00044_varCum a F a = 0 := TINT_DEF_00011_totalVar_self a F
              rw [← ha0]; exact hJ.1 ⟨le_rfl, le_of_lt hab⟩ ⟨hu, le_trans (le_of_lt huv) hv⟩ hu
            have hTv_le : TINT_DEF_00044_varCum a F u ≤ TINT_DEF_00044_varCum a F v :=
              hJ.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)
            have hsp : Set.Icc a v = Set.Icc a u ∪ Set.Ioc u v := by
              ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]; constructor
              · rintro ⟨hta, htv⟩; rcases le_or_gt t u with h1' | h1'; exact Or.inl ⟨hta, h1'⟩; exact Or.inr ⟨h1', htv⟩
              · rintro (⟨hta, htu⟩ | ⟨htu, htv⟩); exact ⟨hta, le_trans htu (le_of_lt huv)⟩; exact ⟨le_trans hu (le_of_lt htu), htv⟩
            have hdisj_au : Disjoint (Set.Icc a u) (Set.Ioc u v) :=
              Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1'.2 h2'.1
            have hIau_m := (lebesgue1D_Icc_mem_and_vol hu).1
            have hIoc_m : Set.Ioc u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
              have h1' := (lebesgue1D_Icc_mem_and_vol (le_of_lt huv)).1
              have heq : Set.Ioc u v = Set.Icc u v \ {u} := by
                ext t; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
                exact ⟨fun ⟨h1, h2⟩ => ⟨⟨le_of_lt h1, h2⟩, ne_of_gt h1⟩, fun ⟨⟨h1, h2⟩, hne⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
              rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem h1'
                (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_singleton u).1)
            have hadd_m : μind (Set.Icc a v) = μind (Set.Icc a u) + μind (Set.Ioc u v) := by
              rw [hsp]; exact TINT_PRO_00026_union_disjoint (μ := μind) hIau_m hIoc_m hdisj_au
            have hμv : μind (Set.Icc a v) = ofReal (TINT_DEF_00044_varCum a F v) := hTv.symm
            have hμu : μind (Set.Icc a u) = ofReal (TINT_DEF_00044_varCum a F u) := hTu.symm
            have himg : Subtype.val '' iocSub a b u v = Set.Ioc u v := by
              ext t; simp only [Set.mem_image, iocSub, Set.mem_setOf_eq, Set.mem_Ioc]
              exact ⟨fun ⟨⟨_, _⟩, h, e⟩ => e ▸ h, fun h => ⟨⟨t, ⟨le_trans hu (le_of_lt h.1), le_trans h.2 hv⟩⟩, h, rfl⟩⟩
            change ofReal (TINT_DEF_00044_varCum a F v - TINT_DEF_00044_varCum a F u) = μind (Subtype.val '' iocSub a b u v)
            rw [himg]
            rw [hμv, hμu, ofReal_of_nonneg (le_trans hTu_nn hTv_le), ofReal_of_nonneg hTu_nn] at hadd_m
            rw [ofReal_of_nonneg (sub_nonneg.mpr hTv_le)]
            cases hI : μind (Set.Ioc u v) with
            | posInf =>
              rw [hI] at hadd_m
              cases hadd_m
            | finite rv hrv =>
              rw [hI] at hadd_m
              have hre : TINT_DEF_00044_varCum a F v = TINT_DEF_00044_varCum a F u + rv :=
                congrArg TINT_DEF_00015_NNExtReal.toReal hadd_m
              exact ext_finite (by linarith)
      have h0 : μT E = 0 := by
        rw [hμT_eq_abs E hE]
        change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E) g = 0
        exact (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D g g).2.2.2
          (Subtype.val '' E) (borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab hE)) hlam0
      have htv0 : TINT_DEF_00048_totalVarMeasure νF E = 0 := by rw [htv_eq_T E hE, h0]
      have hp0 : TINT_DEF_00048_posVarMeasure νF E = 0 :=
        le_antisymm (le_trans (nn_le_add_right_rn _ _) (le_of_eq htv0)) (zero_le _)
      have hn0 : TINT_DEF_00048_negVarMeasure νF E = 0 :=
        le_antisymm (le_trans (nn_le_add_left_rn _ _) (le_of_eq htv0)) (zero_le _)
      rcases hj.2.2.1 E hE with ⟨hpi, _⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
      · rw [hp0] at hpi; cases hpi
      · rw [hp0] at hrpe; rw [hn0] at hrne
        have hrp0 : rp = 0 := (congrArg TINT_DEF_00015_NNExtReal.toReal hrpe).symm
        have hrn0 : rn = 0 := (congrArg TINT_DEF_00015_NNExtReal.toReal hrne).symm
        rw [hv, hrp0, hrn0, sub_self]
    · intro hAC
      have hεδ := ((TINT_PRO_00055_absCont_eps_delta νF (lebesgueIcc a b hab)).2.1 hνF_fin).mp hAC
      intro ε hε
      obtain ⟨δ, hδ, hδp⟩ := hεδ ε hε
      refine ⟨δ, hδ, fun k u v hsub hdisj hsum => ?_⟩
      let S : Set (Set.Icc a b) := ⋃ j : Fin k, iocSub a b (u j) (v j)
      have hSm : S ∈ (borelSigmaIcc a b hab).sets := by
        have hfin : ∀ j : Fin k, iocSub a b (u j) (v j) ∈ (borelSigmaIcc a b hab).sets :=
          fun j => fun _ hM => hM (Or.inr ⟨u j, v j, (hsub j).1, (hsub j).2.1, (hsub j).2.2, rfl⟩)
        have heq : S = ⋃ n : ℕ, if hn : n < k then iocSub a b (u ⟨n, hn⟩) (v ⟨n, hn⟩) else ∅ := by
          ext x; simp only [S, Set.mem_iUnion]; constructor
          · rintro ⟨j, hj⟩; exact ⟨j.val, by simp [j.isLt, hj]⟩
          · rintro ⟨n, hn⟩; split_ifs at hn with hlt; exact ⟨⟨n, hlt⟩, hn⟩; cases hn
        rw [heq]; exact (borelSigmaIcc a b hab).iUnion_mem _ fun n => by
          split_ifs with hlt; exact hfin ⟨n, hlt⟩
          simpa [Set.compl_univ] using (borelSigmaIcc a b hab).compl_mem (borelSigmaIcc a b hab).univ_mem
      have hpd : Pairwise fun i j : Fin k => Disjoint (iocSub a b (u i) (v i)) (iocSub a b (u j) (v j)) :=
        fun i j hij => Set.disjoint_left.mpr fun ⟨t, _⟩ h1 h2 => by
          rcases le_or_gt (v i) (u j) with hle | hlt
          · linarith [h1.2, h2.1]
          · rcases le_or_gt (v j) (u i) with hle' | hlt'
            · linarith [h2.2, h1.1]
            · have hmm : max (u i) (u j) < min (v i) (v j) :=
                max_lt (lt_min (hsub i).2.1 hlt') (lt_min hlt (hsub j).2.1)
              have hm := (Set.disjoint_left.mp (hdisj i j hij)) (a := (max (u i) (u j) + min (v i) (v j)) / 2)
                ⟨by linarith [le_max_left (u i) (u j)], by linarith [min_le_left (v i) (v j)]⟩
              exact hm ⟨by linarith [le_max_right (u i) (u j)], by linarith [min_le_right (v i) (v j)]⟩
      have hsum_fin_m : ∀ (μ : TINT_DEF_00020_Measure (borelSigmaIcc a b hab)),
          μ S = ∑ j : Fin k, μ (iocSub a b (u j) (v j)) := fun μ => by
        let G : ℕ → Set (Set.Icc a b) := fun n => if hn : n < k then iocSub a b (u ⟨n, hn⟩) (v ⟨n, hn⟩) else ∅
        have hGm : ∀ n, G n ∈ (borelSigmaIcc a b hab).sets := fun n => by
          dsimp [G]; split_ifs with hlt
          · exact fun _ hM => hM (Or.inr ⟨u ⟨n, hlt⟩, v ⟨n, hlt⟩, (hsub ⟨n, hlt⟩).1, (hsub ⟨n, hlt⟩).2.1, (hsub ⟨n, hlt⟩).2.2, rfl⟩)
          · simpa [Set.compl_univ] using (borelSigmaIcc a b hab).compl_mem (borelSigmaIcc a b hab).univ_mem
        have hGd : Pairwise (Function.onFun Disjoint G) := fun i j hij => by
          dsimp [Function.onFun, G]; split_ifs with hi hj
          · exact hpd (fun e => hij (congrArg Fin.val e))
          · exact Set.disjoint_empty _
          · exact Set.empty_disjoint _
          · exact Set.empty_disjoint _
        have hS_eq : S = ⋃ n, G n := by
          ext x; simp only [S, G, Set.mem_iUnion]; constructor
          · rintro ⟨j, hj⟩; exact ⟨j.val, by simp [j.isLt, hj]⟩
          · rintro ⟨n, hn⟩; split_ifs at hn with hlt; exact ⟨⟨n, hlt⟩, hn⟩; cases hn
        rw [hS_eq, μ.iUnion_disjoint G hGm hGd]
        have hterm0 : ∀ n, k ≤ n → μ (G n) = 0 := fun n hn => by
          dsimp [G]; rw [dif_neg (by omega)]; exact μ.empty
        have hseq_eq : TINT_DEF_00016_extSeries (fun n => μ (G n)) = ∑ n ∈ Finset.range k, μ (G n) := by
          have hps_mono : ∀ m n : ℕ, m ≤ n →
              ∑ i ∈ Finset.range m, μ (G i) ≤ ∑ i ∈ Finset.range n, μ (G i) := fun m n hmn => by
            induction hmn with
            | refl => exact le_rfl
            | step _ ih => rw [Finset.sum_range_succ]; exact le_trans ih (nn_le_add_right_rn _ _)
          refine le_antisymm (nnSup_le fun _ ⟨N, hN⟩ => by
            rw [← hN]; unfold TINT_DEF_00016_partialSum
            rcases le_or_gt (N + 1) k with hle | hgt
            · exact hps_mono (N + 1) k hle
            · have heqs : ∑ n ∈ Finset.range (N + 1), μ (G n) = ∑ n ∈ Finset.range k, μ (G n) := by
                symm; exact Finset.sum_subset (Finset.range_mono (le_of_lt hgt)) fun n _ hnk =>
                  hterm0 n (by simpa using hnk)
              rw [show (∑ n ∈ Finset.range (N + 1), (fun n => μ (G n)) n) = ∑ n ∈ Finset.range (N + 1), μ (G n) from rfl, heqs]) ?_
          have h1 : TINT_DEF_00016_partialSum (fun n => μ (G n)) k = ∑ n ∈ Finset.range k, μ (G n) := by
            unfold TINT_DEF_00016_partialSum
            symm; exact Finset.sum_subset (Finset.range_mono (Nat.le_succ k)) fun n _ hnk =>
              hterm0 n (by simpa using hnk)
          rw [← h1]; exact TINT_DEF_00016_partialSum_le_extSeries (fun n => μ (G n)) k
        rw [hseq_eq]
        refine Finset.sum_bij (fun n hn => ⟨n, Finset.mem_range.mp hn⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Fin.val h) (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩)
          (fun n hn => by dsimp [G]; rw [dif_pos (Finset.mem_range.mp hn)])
      have hlamS : lebesgueIcc a b hab S = ofReal (∑ j : Fin k, (v j - u j)) := by
        rw [hsum_fin_m (lebesgueIcc a b hab)]
        have hnn : ∀ j : Fin k, 0 ≤ v j - u j := fun j => sub_nonneg.mpr (le_of_lt (hsub j).2.1)
        simp_rw [lebesgueIcc_ioc a b _ _ hab (hsub _).1 (le_of_lt (hsub _).2.1) (hsub _).2.2]
        have hgen : ∀ s : Finset (Fin k),
            ∑ j ∈ s, ofReal (v j - u j) = ofReal (∑ j ∈ s, (v j - u j)) := fun s => by
          induction s using Finset.induction with
          | empty => simp [zero_def]
          | insert j t hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, ih,
                ofReal_of_nonneg (hnn j), ofReal_of_nonneg (Finset.sum_nonneg fun r _ => hnn r),
                ofReal_of_nonneg (add_nonneg (hnn j) (Finset.sum_nonneg fun r _ => hnn r))]
            rfl
        exact hgen Finset.univ
      have hlamS_lt : lebesgueIcc a b hab S < ofReal δ := by
        rw [hlamS, ofReal_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (le_of_lt (hsub j).2.1)),
            ofReal_of_nonneg (le_of_lt hδ)]
        exact hsum
      have htv_lt : TINT_DEF_00048_totalVarMeasure νF S < ofReal ε := hδp S hSm hlamS_lt
      have hsum_le : ∑ j : Fin k, |F (v j) - F (u j)| ≤ (TINT_DEF_00048_totalVarMeasure νF S).toReal := by
        rw [hsum_fin_m (TINT_DEF_00048_totalVarMeasure νF)]
        have hfin_tv : ∀ j : Fin k, TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u j) (v j)) < posInf := fun j =>
          lt_of_le_of_lt (measure_le_univ_rn _ (fun _ hM => hM (Or.inr ⟨u j, v j, (hsub j).1, (hsub j).2.1, (hsub j).2.2, rfl⟩)))
            (hj.2.2.2.2.1.mp hνF_fin)
        have hterm_le : ∀ j : Fin k, |F (v j) - F (u j)| ≤ (TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u j) (v j))).toReal := fun j => by
          have hj_m : iocSub a b (u j) (v j) ∈ (borelSigmaIcc a b hab).sets :=
            fun _ hM => hM (Or.inr ⟨u j, v j, (hsub j).1, (hsub j).2.1, (hsub j).2.2, rfl⟩)
          rw [htv_eq_T _ hj_m, stieltjesMeasure_ioc hab hT (hsub j).1 (hsub j).2.1 (hsub j).2.2]
          have hTv_le : TINT_DEF_00044_varCum a F (u j) ≤ TINT_DEF_00044_varCum a F (v j) :=
            hJ.1 ⟨(hsub j).1, le_trans (le_of_lt (hsub j).2.1) (hsub j).2.2⟩ ⟨le_trans (hsub j).1 (le_of_lt (hsub j).2.1), (hsub j).2.2⟩ (le_of_lt (hsub j).2.1)
          rw [ofReal_of_nonneg (sub_nonneg.mpr hTv_le)]
          show |F (v j) - F (u j)| ≤ TINT_DEF_00044_varCum a F (v j) - TINT_DEF_00044_varCum a F (u j)
          have hPv := hJ.2.1 ⟨(hsub j).1, le_trans (le_of_lt (hsub j).2.1) (hsub j).2.2⟩ ⟨le_trans (hsub j).1 (le_of_lt (hsub j).2.1), (hsub j).2.2⟩ (le_of_lt (hsub j).2.1)
          have hNv := hJ.2.2.1 ⟨(hsub j).1, le_trans (le_of_lt (hsub j).2.1) (hsub j).2.2⟩ ⟨le_trans (hsub j).1 (le_of_lt (hsub j).2.1), (hsub j).2.2⟩ (le_of_lt (hsub j).2.1)
          have hdu := hJ.2.2.2.2.2.2.1 (u j) ⟨(hsub j).1, le_trans (le_of_lt (hsub j).2.1) (hsub j).2.2⟩
          have hdv := hJ.2.2.2.2.2.2.1 (v j) ⟨le_trans (hsub j).1 (le_of_lt (hsub j).2.1), (hsub j).2.2⟩
          have htu := hJ.2.2.2.2.2.2.2.1 (u j) ⟨(hsub j).1, le_trans (le_of_lt (hsub j).2.1) (hsub j).2.2⟩
          have htv := hJ.2.2.2.2.2.2.2.1 (v j) ⟨le_trans (hsub j).1 (le_of_lt (hsub j).2.1), (hsub j).2.2⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc ∑ j : Fin k, |F (v j) - F (u j)|
            ≤ ∑ j : Fin k, (TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u j) (v j))).toReal :=
              Finset.sum_le_sum fun j _ => hterm_le j
          _ = (∑ j : Fin k, TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u j) (v j))).toReal := by
              have hfs : ∀ s : Finset (Fin k),
                  ∑ r ∈ s, TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u r) (v r)) < posInf := fun s => by
                induction s using Finset.induction with
                | empty => simp [zero_def]
                | insert r t hr iht =>
                  rw [Finset.sum_insert hr]; exact add_lt_posInf (hfin_tv r) iht
              have hgen : ∀ s : Finset (Fin k),
                  ∑ j ∈ s, (TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u j) (v j))).toReal =
                  (∑ j ∈ s, TINT_DEF_00048_totalVarMeasure νF (iocSub a b (u j) (v j))).toReal := fun s => by
                induction s using Finset.induction with
                | empty => simp [zero_def]
                | insert j t hj ih =>
                  rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
                  obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp (hfin_tv j)
                  obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp (hfs t)
                  rw [hr1, hr2]; rfl
              exact hgen Finset.univ
      obtain ⟨rtv, _, hrtv⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_lt_of_le htv_lt (le_posInf _))
      rw [hrtv, ofReal_of_nonneg (le_of_lt hε)] at htv_lt
      rw [hrtv] at hsum_le
      exact lt_of_le_of_lt hsum_le htv_lt
  exact ⟨νF, μP, μN, μT, hνF_fin, hνF_a, hνF_ioc,
    fun u v hu huv hv => ⟨stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv, stieltjesMeasure_ioc hab hT hu huv hv⟩,
    fun E hE => ⟨hpos_eq E hE, hneg_eq E hE, htv_eq_T E hE⟩, hsing, hAC_iff⟩

/-! ### Auxiliares para Partes 2b y 2c de `TINT-THM-00064` -/

private lemma signedStieltjesMeasure_spec {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) :
    let hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
    let hT : IsStieltjesGenerator a b (TINT_DEF_00044_varCum a F) :=
      ⟨hJ.1, varCum_rightContinuous hab hf hrc⟩
    let νF := signedStieltjesMeasure hab hf hrc
    TINT_DEF_00047_IsFiniteSigned νF ∧
    νF (leftAtom a b hab) = .finite 0 ∧
    (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u)) ∧
    (∀ E ∈ (borelSigmaIcc a b hab).sets,
      TINT_DEF_00048_totalVarMeasure νF E = stieltjesMeasure hab hT E) := by
  intro hJ hT νF
  have hrcT := varCum_rightContinuous hab hf hrc
  let hP : IsStieltjesGenerator a b (TINT_DEF_00044_posVar a F) := ⟨hJ.2.1, fun x hx => by
    have heq : TINT_DEF_00044_posVar a F = fun t => (TINT_DEF_00044_varCum a F t + (F t - F a)) / 2 :=
      funext fun t => by unfold TINT_DEF_00044_posVar; ring
    rw [heq]; exact ((hrcT x hx).add ((hrc x hx).sub_const (F a))).div_const 2⟩
  let hN : IsStieltjesGenerator a b (TINT_DEF_00044_negVar a F) := ⟨hJ.2.2.1, fun x hx => by
    have heq : TINT_DEF_00044_negVar a F = fun t => (TINT_DEF_00044_varCum a F t - (F t - F a)) / 2 :=
      funext fun t => by unfold TINT_DEF_00044_negVar; ring
    rw [heq]; exact ((hrcT x hx).sub ((hrc x hx).sub_const (F a))).div_const 2⟩
  have hνF_fin : TINT_DEF_00047_IsFiniteSigned νF := fun A hA => by
    obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_of_le_of_lt (measure_le_univ_rn (stieltjesMeasure hab hP) hA) (stieltjesMeasure_isFinite hab hP))
    exact ⟨rp - (stieltjesMeasure hab hN A).toReal, by dsimp [νF, signedStieltjesMeasure, signedOfPosFin]; rw [hrp]⟩
  have hνF_a : νF (leftAtom a b hab) = .finite 0 := by
    dsimp [νF, signedStieltjesMeasure, signedOfPosFin]
    rw [stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN]; simp [zero_def]
  have hνF_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νF (iocSub a b u v) = .finite (F v - F u) :=
    fun u v hu huv hv => by
      dsimp [νF, signedStieltjesMeasure, signedOfPosFin]
      rw [stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
          ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
          ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
      show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u) -
        (TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u)) = .finite (F v - F u)
      congr 1; linarith [hJ.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩, hJ.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩]
  -- `totalVarMeasure νF = stieltjesMeasure hab hT`
  have htv_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets,
      TINT_DEF_00048_totalVarMeasure νF E = stieltjesMeasure hab hT E := by
    let hj := TINT_THM_00060_jordan_decomposition νF
    let μPm := stieltjesMeasure hab hP
    let μNm := stieltjesMeasure hab hN
    let μTm := stieltjesMeasure hab hT
    have hpos_le : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_posVarMeasure νF E ≤ μPm E :=
      fun E hE => ((hj.2.2.2.2.2.2.1 μPm μNm (stieltjesMeasure_isFinite hab hN) (fun A _ => by
        obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μPm ‹_›) (stieltjesMeasure_isFinite hab hP))
        obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μNm ‹_›) (stieltjesMeasure_isFinite hab hN))
        exact Or.inr ⟨r1, r2, hr1, hr2, h1, h2, by dsimp [νF, signedStieltjesMeasure, signedOfPosFin]; rw [h1, h2]; rfl⟩)).1 E hE).1
    have hneg_le : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_negVarMeasure νF E ≤ μNm E :=
      fun E hE => ((hj.2.2.2.2.2.2.1 μPm μNm (stieltjesMeasure_isFinite hab hN) (fun A _ => by
        obtain ⟨r1, hr1, h1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μPm ‹_›) (stieltjesMeasure_isFinite hab hP))
        obtain ⟨r2, hr2, h2⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μNm ‹_›) (stieltjesMeasure_isFinite hab hN))
        exact Or.inr ⟨r1, r2, hr1, hr2, h1, h2, by dsimp [νF, signedStieltjesMeasure, signedOfPosFin]; rw [h1, h2]; rfl⟩)).1 E hE).2
    have hIic_m : ∀ w : ℝ, { t : Set.Icc a b | t.1 ≤ w } ∈ (borelSigmaIcc a b hab).sets := fun w => by
      change Subtype.val ⁻¹' Set.Iic w ∈ (borelSigmaIcc a b hab).sets
      have hw : Set.Iic w ∈ TINT_DEF_00019_borelSigmaR.sets := by
        have ho : IsOpen (Set.Iic w)ᶜ := isClosed_Iic.isOpen_compl
        simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hM => hM ho)
      exact borelR_preimage_mem_borelIcc hab hw
    let g : ℝ → ℝ := fun x => (TINT_DEF_00048_posVarMeasure νF { t : Set.Icc a b | t.1 ≤ x }).toReal
    let h : ℝ → ℝ := fun x => (TINT_DEF_00048_negVarMeasure νF { t : Set.Icc a b | t.1 ≤ x }).toReal
    have hgm : MonotoneOn g (Set.Icc a b) := fun u _ v _ huv =>
      toReal_le_toReal (lt_of_le_of_lt (hpos_le { t : Set.Icc a b | t.1 ≤ v } (hIic_m v))
        (lt_of_le_of_lt (measure_le_univ_rn μPm (hIic_m v)) (stieltjesMeasure_isFinite hab hP)))
        (measure_mono_rn _ (hIic_m u) (hIic_m v) fun _ ht => le_trans ht huv)
    have hhm : MonotoneOn h (Set.Icc a b) := fun u _ v _ huv =>
      toReal_le_toReal (lt_of_le_of_lt (hneg_le { t : Set.Icc a b | t.1 ≤ v } (hIic_m v))
        (lt_of_le_of_lt (measure_le_univ_rn μNm (hIic_m v)) (stieltjesMeasure_isFinite hab hN)))
        (measure_mono_rn _ (hIic_m u) (hIic_m v) fun _ ht => le_trans ht huv)
    have hgh_eq : ∀ x ∈ Set.Icc a b, F x - F a = g x - h x := fun x hx => by
      have hI_m := hIic_m x
      have h1 : νF { t : Set.Icc a b | t.1 ≤ x } = .finite (F x - F a) := by
        dsimp [νF, signedStieltjesMeasure, signedOfPosFin]
        rw [stieltjesMeasure_Icc_left hab hP hx, stieltjesMeasure_Icc_left hab hN hx,
            ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨le_rfl, le_of_lt hab⟩ hx hx.1)),
            ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨le_rfl, le_of_lt hab⟩ hx hx.1))]
        show TINT_DEF_00015_ExtReal.finite ((TINT_DEF_00044_posVar a F x - TINT_DEF_00044_posVar a F a) -
          (TINT_DEF_00044_negVar a F x - TINT_DEF_00044_negVar a F a)) = .finite (F x - F a)
        congr 1; linarith [hJ.2.2.2.2.2.2.1 x hx, hJ.2.2.2.2.1, hJ.2.2.2.2.2.1]
      rcases hj.2.2.1 _ hI_m with ⟨hpi, _⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
      · have := hpos_le _ hI_m; rw [hpi] at this
        exact False.elim (not_lt_of_ge this (lt_of_le_of_lt (measure_le_univ_rn μPm hI_m) (stieltjesMeasure_isFinite hab hP)))
      · have hre : F x - F a = rp - rn := congrArg Chapter6.DominatedConvergence.extToReal (h1.symm.trans hv)
        have hg' : g x = rp := by dsimp [g]; rw [hrpe]; rfl
        have hh' : h x = rn := by dsimp [h]; rw [hrne]; rfl
        rw [hg', hh']; exact hre
    have hmin := (hJ.2.2.2.2.2.2.2.2 (fun x => g x + F a) h (hgm.add_const _) hhm (fun x hx => by linarith [hgh_eq x hx])).1
    have hpos_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_posVarMeasure νF E = μPm E :=
      fun E hE => (borelIcc_measure_unique hab μPm (TINT_DEF_00048_posVarMeasure νF)
        (stieltjesMeasure_isFinite hab hP) (fun S hS => by
          rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
          · rw [μPm.empty, (TINT_DEF_00048_posVarMeasure νF).empty]
          · rw [stieltjesMeasure_leftAtom hab hP]
            exact (le_antisymm (le_trans (hpos_le _ (fun _ hM => hM (Or.inl (Or.inr rfl)))) (le_of_eq (stieltjesMeasure_leftAtom hab hP))) (TINT_DEF_00015_NNExtReal.zero_le _)).symm
          · refine le_antisymm ?_ (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
            rw [stieltjesMeasure_ioc hab hP hu huv hv,
                ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
            have hm := (hmin u ⟨hu, le_trans (le_of_lt huv) hv⟩ v ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)).1
            have hgu : (TINT_DEF_00048_posVarMeasure νF (iocSub a b u v)).toReal = g v - g u := by
              have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
                ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
                · intro htv; rcases le_or_gt t u with h1' | h1'; exact Or.inl h1'; exact Or.inr ⟨h1', htv⟩
                · rintro (h1' | ⟨_, h1'⟩); exact le_trans h1' (le_of_lt huv); exact h1'
              have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
                Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2'.1
              have hun := TINT_PRO_00026_union_disjoint (μ := TINT_DEF_00048_posVarMeasure νF)
                (hIic_m u) (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hd
              rw [← hsp] at hun
              have hfp := lt_of_le_of_lt (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
                (lt_of_le_of_lt (measure_le_univ_rn μPm (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hP))
              have hfu := lt_of_le_of_lt (hpos_le _ (hIic_m u))
                (lt_of_le_of_lt (measure_le_univ_rn μPm (hIic_m u)) (stieltjesMeasure_isFinite hab hP))
              obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hfu
              obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfp
              simp [g, hun, hr1, hr2]
            have hfin_i := lt_of_le_of_lt (hpos_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
              (lt_of_le_of_lt (measure_le_univ_rn μPm (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hP))
            obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
            rw [hri] at hgu ⊢
            change TINT_DEF_00044_posVar a F v - TINT_DEF_00044_posVar a F u ≤ ri
            have hgu_r : ri = g v - g u := hgu
            linarith [hm]) E hE).symm
    have hneg_eq : ∀ E ∈ (borelSigmaIcc a b hab).sets, TINT_DEF_00048_negVarMeasure νF E = μNm E :=
      fun E hE => (borelIcc_measure_unique hab μNm (TINT_DEF_00048_negVarMeasure νF)
        (stieltjesMeasure_isFinite hab hN) (fun S hS => by
          rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
          · rw [μNm.empty, (TINT_DEF_00048_negVarMeasure νF).empty]
          · rw [stieltjesMeasure_leftAtom hab hN]
            exact (le_antisymm (le_trans (hneg_le _ (fun _ hM => hM (Or.inl (Or.inr rfl)))) (le_of_eq (stieltjesMeasure_leftAtom hab hN))) (TINT_DEF_00015_NNExtReal.zero_le _)).symm
          · refine le_antisymm ?_ (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
            rw [stieltjesMeasure_ioc hab hN hu huv hv,
                ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
            have hm := (hmin u ⟨hu, le_trans (le_of_lt huv) hv⟩ v ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)).2
            have hhu : (TINT_DEF_00048_negVarMeasure νF (iocSub a b u v)).toReal = h v - h u := by
              have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
                ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
                · intro htv; rcases le_or_gt t u with h1' | h1'; exact Or.inl h1'; exact Or.inr ⟨h1', htv⟩
                · rintro (h1' | ⟨_, h1'⟩); exact le_trans h1' (le_of_lt huv); exact h1'
              have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
                Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2'.1
              have hun := TINT_PRO_00026_union_disjoint (μ := TINT_DEF_00048_negVarMeasure νF)
                (hIic_m u) (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)) hd
              rw [← hsp] at hun
              have hfp := lt_of_le_of_lt (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
                (lt_of_le_of_lt (measure_le_univ_rn μNm (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hN))
              have hfu := lt_of_le_of_lt (hneg_le _ (hIic_m u))
                (lt_of_le_of_lt (measure_le_univ_rn μNm (hIic_m u)) (stieltjesMeasure_isFinite hab hN))
              obtain ⟨r1, _, hr1⟩ := (lt_posInf_iff_exists_finite _).mp hfu
              obtain ⟨r2, _, hr2⟩ := (lt_posInf_iff_exists_finite _).mp hfp
              simp [h, hun, hr1, hr2]
            have hfin_i := lt_of_le_of_lt (hneg_le _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)))
              (lt_of_le_of_lt (measure_le_univ_rn μNm (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))) (stieltjesMeasure_isFinite hab hN))
            obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
            rw [hri] at hhu ⊢
            change TINT_DEF_00044_negVar a F v - TINT_DEF_00044_negVar a F u ≤ ri
            have hhu_r : ri = h v - h u := hhu
            linarith [hm]) E hE).symm
    exact fun E hE => (borelIcc_measure_unique hab μTm (TINT_DEF_00048_totalVarMeasure νF)
      (stieltjesMeasure_isFinite hab hT) (fun S hS => by
        rcases hS with (rfl | rfl) | ⟨u, v, hu, huv, hv, rfl⟩
        · rw [μTm.empty, (TINT_DEF_00048_totalVarMeasure νF).empty]
        · change μTm _ = TINT_DEF_00048_posVarMeasure νF _ + TINT_DEF_00048_negVarMeasure νF _
          rw [stieltjesMeasure_leftAtom hab hT, hpos_eq _ (fun _ hM => hM (Or.inl (Or.inr rfl))),
              hneg_eq _ (fun _ hM => hM (Or.inl (Or.inr rfl))),
              stieltjesMeasure_leftAtom hab hP, stieltjesMeasure_leftAtom hab hN, add_zero]
        · change μTm _ = TINT_DEF_00048_posVarMeasure νF _ + TINT_DEF_00048_negVarMeasure νF _
          rw [stieltjesMeasure_ioc hab hT hu huv hv, hpos_eq _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)),
              hneg_eq _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)),
              stieltjesMeasure_ioc hab hP hu huv hv, stieltjesMeasure_ioc hab hN hu huv hv,
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv))),
              ofReal_of_nonneg (sub_nonneg.mpr (hJ.2.2.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]
          exact ext_finite (by linarith [hJ.2.2.2.2.2.2.2.1 v ⟨le_trans hu (le_of_lt huv), hv⟩, hJ.2.2.2.2.2.2.2.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩])) E hE).symm
  exact ⟨hνF_fin, hνF_a, hνF_ioc, htv_eq⟩

private lemma signedStieltjesMeasure_eq_of_ioc {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x)))
    (ν' : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab))
    (hν'_fin : TINT_DEF_00047_IsFiniteSigned ν')
    (hν'_a : ν' (leftAtom a b hab) = .finite 0)
    (hν'_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ν' (iocSub a b u v) = .finite (F v - F u)) :
    ∀ E ∈ (borelSigmaIcc a b hab).sets, ν' E = signedStieltjesMeasure hab hf hrc E := by
  obtain ⟨hνF_fin, hνF_a, hνF_ioc, _⟩ := signedStieltjesMeasure_spec hab hf hrc
  obtain ⟨ν0, _, h0a, h0ioc, _, _, huniq⟩ := (TINT_THM_00064_bv_lebesgue_stieltjes_bridge hab).2.1 F hf hrc
  intro E hE
  exact (huniq ν' hν'_fin hν'_a hν'_ioc E hE).trans (huniq _ hνF_fin hνF_a hνF_ioc E hE).symm

private lemma extPosPart_mul_extInd {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (E : Set X) :
    (fun x => extPosPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator E x))) =
      fun x => extPosPart (f x) * TINT_DEF_00024_nnIndicator E x := funext fun x => by
  by_cases hx : x ∈ E
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx,
      TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one]
    cases f x <;> simp [extPosPart, mul_one]
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
      TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    cases f x with
    | negInf => simp [extPosPart, zero_def]
    | finite r => dsimp [extPosPart]; rw [mul_zero, ofReal_zero_rn, mul_zero]
    | posInf => simp [extPosPart, zero_def]

private lemma extNegPart_mul_extInd {X : Type*} (f : X → TINT_DEF_00015_ExtReal) (E : Set X) :
    (fun x => extNegPart (TINT_CNV_00002_mulMeasure (f x) (extIndicator E x))) =
      fun x => extNegPart (f x) * TINT_DEF_00024_nnIndicator E x := funext fun x => by
  by_cases hx : x ∈ E
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_pos hx,
      TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, mul_one]
    cases f x <;> simp [extNegPart, mul_one]
  · simp only [extIndicator, TINT_DEF_00024_indicator, TINT_DEF_00024_nnIndicator, if_neg hx,
      TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
    cases f x with
    | negInf => simp [extNegPart, zero_def]
    | finite r => dsimp [extNegPart]; rw [mul_zero, neg_zero, ofReal_zero_rn, mul_zero]
    | posInf => simp [extNegPart, zero_def]

private lemma pair_null_1d (a b : ℝ) :
    ({a, b} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets ∧
    TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 := by
  have h1 := lebesgue1D_singleton a
  have h2 := lebesgue1D_singleton b
  have heq : ({a, b} : Set ℝ) = {a} ∪ {b} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  have hm : ({a, b} : Set ℝ) ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
    rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.union_mem h1.1 h2.1
  have h0 : TINT_DEF_00022_lebesgueMeasure1D {a, b} = 0 := by
    rw [heq]
    have hle := measure_union_le_rn TINT_DEF_00022_lebesgueMeasure1D h1.1 h2.1
    rw [h1.2, h2.2, add_zero] at hle; exact le_antisymm hle (zero_le _)
  exact ⟨hm, h0⟩

private lemma nnIntegral_zero_1d :
    TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (fun _ => 0) = 0 :=
  (TINT_PRO_00032_consistent_simple TINT_DEF_00022_lebesgueMeasure1D
    { toFun := fun _ => 0, nonneg := fun _ => le_rfl,
      measurable := fun r => by
        change { x : ℝ | TINT_DEF_00015_ExtReal.finite r < .finite 0 } ∈ _
        by_cases hr : r < 0
        · convert TINT_DEF_00022_lebesgueSigma1D.univ_mem using 1; ext; simp [hr]
        · convert TINT_DEF_00022_lebesgueSigma1D.empty_mem using 1; ext; simp [hr],
      finite_range := (Set.finite_singleton 0).subset fun _ ⟨_, h⟩ => h.symm }).trans (by
        unfold TINT_DEF_00025_simpleIntegral
        exact Finset.sum_eq_zero fun c hc => by
          have hc0 : c = 0 := by
            have hm : c ∈ Set.range (fun _ : ℝ => (0 : ℝ)) := by
              simpa [TINT_DEF_00024_SimpleNNFun.canonicalValues] using hc
            obtain ⟨_, hx⟩ := hm; exact hx.symm
          rw [hc0, ofReal_zero_rn, zero_mul])

private lemma exists_borel_null_superset {Z : Set ℝ}
    (hZ0 : TINT_DEF_00022_lebesgueOuter1D Z = 0) :
    ∃ G ∈ TINT_DEF_00019_borelSigmaR.sets, Z ⊆ G ∧ TINT_DEF_00022_lebesgueMeasure1D G = 0 := by
  have hcov : ∀ m : ℕ, ∃ B ∈ TINT_DEF_00019_borelSigmaR.sets,
      Z ⊆ B ∧ TINT_DEF_00022_lebesgueMeasure1D B ≤ ofReal (1 / ((m : ℝ) + 1)) := fun m => by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hlt : TINT_DEF_00022_lebesgueOuterVal (n := 1) (TINT_DEF_00022_embed1D '' Z) <
        finite (1 / ((m : ℝ) + 1)) (le_of_lt hpos) := by
      have h0 : TINT_DEF_00022_lebesgueOuterVal (n := 1) (TINT_DEF_00022_embed1D '' Z) = 0 := hZ0
      rw [h0]; exact hpos
    have hex : ∃ U : ℕ → Option (TratadoIntegracion.Chapter3.MultipleRiemann.TINT_DEF_00008_Rect 1),
        TINT_DEF_00022_embed1D '' Z ⊆ (⋃ k, TINT_DEF_00022_boxSet (U k)) ∧
        TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) <
          finite (1 / ((m : ℝ) + 1)) (le_of_lt hpos) := by
      obtain ⟨_, ⟨U, hUsub, hUeq⟩, hlt'⟩ := exists_lt_of_nnInf_lt hlt
      exact ⟨U, hUsub, hUeq ▸ hlt'⟩
    obtain ⟨U, hUsub, hUsum⟩ := hex
    let B : Set ℝ := ⋃ k, TINT_DEF_00022_embed1D ⁻¹' TINT_DEF_00022_boxSet (U k)
    have hB_open : IsOpen B := isOpen_iUnion fun k => by
      cases hUk : U k with
      | none => simp [TINT_DEF_00022_boxSet]
      | some R =>
        simp only [TINT_DEF_00022_boxSet]
        have heq : TINT_DEF_00022_embed1D ⁻¹' R.toOpenSet = Set.Ioo (R.lower 0) (R.upper 0) := by
          ext x; constructor
          · intro hx; exact hx 0
          · intro hx i; fin_cases i; exact hx
        rw [heq]; exact isOpen_Ioo
    have hZ_sub_B : Z ⊆ B := fun x hx => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hUsub ⟨x, hx, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have hB_le : TINT_DEF_00022_lebesgueMeasure1D B ≤ ofReal (1 / ((m : ℝ) + 1)) := by
      have h1 : TINT_DEF_00022_lebesgueOuterVal (n := 1) (TINT_DEF_00022_embed1D '' B) ≤
          TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (U k)) := by
        refine nnInf_le ⟨U, fun v ⟨x, hx, hxv⟩ => ?_, rfl⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨k, by rw [← hxv]; exact hk⟩
      refine le_trans h1 (le_of_lt ?_)
      rwa [ofReal_of_nonneg (le_of_lt hpos)]
    exact ⟨B, fun _ hM => hM hB_open, hZ_sub_B, hB_le⟩
  choose B hBm hZB hBle using hcov
  let G : Set ℝ := ⋂ m : ℕ, B m
  have hGm : G ∈ TINT_DEF_00019_borelSigmaR.sets := by
    have heq : G = (⋃ m : ℕ, (B m)ᶜ)ᶜ := by ext x; simp [G]
    rw [heq]; exact TINT_DEF_00019_borelSigmaR.compl_mem
      (TINT_DEF_00019_borelSigmaR.iUnion_mem _ fun m => TINT_DEF_00019_borelSigmaR.compl_mem (hBm m))
  have hZG : Z ⊆ G := fun x hx => Set.mem_iInter.mpr fun m => hZB m hx
  have hG0 : TINT_DEF_00022_lebesgueMeasure1D G = 0 := by
    refine le_antisymm ?_ (zero_le _)
    cases hGv : TINT_DEF_00022_lebesgueMeasure1D G with
    | posInf =>
      have hle := le_trans (measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D
        (borelR_subset_lebesgue1D hGm) (borelR_subset_lebesgue1D (hBm 0)) (Set.iInter_subset B 0)) (hBle 0)
      rw [hGv, ofReal_of_nonneg (by positivity)] at hle; cases hle
    | finite r hr =>
      have hr0 : r = 0 := by
        by_contra hne
        have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
        have hle := le_trans (measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D
          (borelR_subset_lebesgue1D hGm) (borelR_subset_lebesgue1D (hBm m)) (Set.iInter_subset B m)) (hBle m)
        rw [hGv, ofReal_of_nonneg (by positivity)] at hle
        have h1 : r ≤ 1 / ((m : ℝ) + 1) := hle
        have h2 : 1 / ((m : ℝ) + 1) < r := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have : 1 < (m : ℝ) * r := by rwa [div_lt_iff₀ hrpos] at hm
          linarith
        linarith
      subst hr0; exact le_rfl
  exact ⟨G, hGm, hZG, hG0⟩

private noncomputable def liftIccNN {a b : ℝ} (g : Set.Icc a b → TINT_DEF_00015_NNExtReal) :
    ℝ → TINT_DEF_00015_NNExtReal :=
  fun x => if hx : x ∈ Set.Icc a b then g ⟨x, hx⟩ else 0

private lemma liftIccNN_measurable {a b : ℝ} (hab : a < b)
    {g : Set.Icc a b → TINT_DEF_00015_NNExtReal}
    (hg : TINT_DEF_00023_NNMeasurable (borelSigmaIcc a b hab) g) :
    TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (liftIccNN g) := fun r => by
  have hS : { x : ℝ | ∃ hx : x ∈ Set.Icc a b, TINT_DEF_00015_ExtReal.finite r < (g ⟨x, hx⟩).toExtReal } =
      Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (g y).toExtReal } := by
    ext x; constructor
    · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩
    · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩
  have hSm : Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (g y).toExtReal } ∈
      TINT_DEF_00022_lebesgueSigma1D.sets :=
    borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (hg r))
  rcases lt_or_ge r 0 with hr | hr
  · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (liftIccNN g x).toExtReal } =
        (Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (g y).toExtReal }) ∪
        (Set.Icc a b)ᶜ := by
      rw [← hS]; ext x; by_cases hx : x ∈ Set.Icc a b
      · simp only [liftIccNN, dif_pos hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
        exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim (fun ⟨_, h1⟩ => h1) (fun hc => (hc hx).elim)⟩
      · simp only [liftIccNN, dif_neg hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
        exact ⟨fun _ => Or.inr hx, fun _ => hr⟩
    rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.union_mem hSm
      (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)
  · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < (liftIccNN g x).toExtReal } =
        Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < (g y).toExtReal } := by
      rw [← hS]; ext x; by_cases hx : x ∈ Set.Icc a b
      · simp only [liftIccNN, dif_pos hx, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩
      · simp only [liftIccNN, dif_neg hx, Set.mem_setOf_eq]
        exact ⟨fun h => (not_lt_of_ge hr h).elim, fun ⟨h, _⟩ => (hx h).elim⟩
    rw [heq]; exact hSm

private noncomputable def liftSimpleIcc {a b : ℝ} (hab : a < b)
    (s : TINT_DEF_00024_SimpleNNFun (borelSigmaIcc a b hab)) :
    TINT_DEF_00024_SimpleNNFun TINT_DEF_00022_lebesgueSigma1D where
  toFun x := if hx : x ∈ Set.Icc a b then s ⟨x, hx⟩ else 0
  nonneg x := by split_ifs with hx; exact s.nonneg ⟨x, hx⟩; exact le_rfl
  measurable := fun r => by
    have h := liftIccNN_measurable hab s.toNNFun_measurable r
    convert h using 1; ext x; by_cases hx : x ∈ Set.Icc a b
    · simp only [liftIccNN, TINT_DEF_00024_SimpleNNFun.toNNFun, dif_pos hx, Set.mem_setOf_eq]
      exact Iff.rfl
    · simp only [liftIccNN, dif_neg hx, Set.mem_setOf_eq]; rfl
  finite_range := by
    refine (s.finite_range.union (Set.finite_singleton (0 : ℝ))).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Set.Icc a b
    · exact Or.inl ⟨⟨x, hx⟩, by simp [hx]⟩
    · exact Or.inr (by simp [hx])

private lemma simpleIntegral_liftSimpleIcc {a b : ℝ} (hab : a < b)
    (s : TINT_DEF_00024_SimpleNNFun (borelSigmaIcc a b hab)) :
    TINT_DEF_00025_simpleIntegral TINT_DEF_00022_lebesgueMeasure1D (liftSimpleIcc hab s) =
      TINT_DEF_00025_simpleIntegral (lebesgueIcc a b hab) s := by
  unfold TINT_DEF_00025_simpleIntegral
  have hfib : ∀ c : ℝ, c ≠ 0 →
      (liftSimpleIcc hab s).fiber c = Subtype.val '' (s.fiber c) := fun c hc => by
    ext x; simp only [TINT_DEF_00024_SimpleNNFun.fiber, liftSimpleIcc, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro h; by_cases hx : x ∈ Set.Icc a b
      · rw [dif_pos hx] at h; exact ⟨⟨x, hx⟩, h, rfl⟩
      · rw [dif_neg hx] at h; exact (hc h.symm).elim
    · rintro ⟨⟨y, hy⟩, h, rfl⟩; rw [dif_pos hy]; exact h
  have hsub1 : (liftSimpleIcc hab s).canonicalValues ⊆ insert 0 s.canonicalValues := fun c hc => by
    obtain ⟨x, hx⟩ := (liftSimpleIcc hab s).finite_range.mem_toFinset.mp hc
    by_cases hxI : x ∈ Set.Icc a b
    · refine Finset.mem_insert_of_mem (s.finite_range.mem_toFinset.mpr ⟨⟨x, hxI⟩, ?_⟩)
      exact (dif_pos hxI : (if h : x ∈ Set.Icc a b then s.toFun ⟨x, h⟩ else 0) = s.toFun ⟨x, hxI⟩).symm.trans hx
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      exact hx.symm.trans (dif_neg hxI)
  have hsub2 : s.canonicalValues ⊆ insert 0 (liftSimpleIcc hab s).canonicalValues := fun c hc => by
    obtain ⟨⟨y, hy⟩, h⟩ := s.finite_range.mem_toFinset.mp hc
    refine Finset.mem_insert_of_mem ((liftSimpleIcc hab s).finite_range.mem_toFinset.mpr ⟨y, ?_⟩)
    exact (dif_pos hy : (if h' : y ∈ Set.Icc a b then s.toFun ⟨y, h'⟩ else 0) = s.toFun ⟨y, hy⟩).trans h
  have h1 : ∑ c ∈ (liftSimpleIcc hab s).canonicalValues,
        ofReal c * TINT_DEF_00022_lebesgueMeasure1D ((liftSimpleIcc hab s).fiber c) =
      ∑ c ∈ insert 0 ((liftSimpleIcc hab s).canonicalValues ∪ s.canonicalValues),
        ofReal c * TINT_DEF_00022_lebesgueMeasure1D ((liftSimpleIcc hab s).fiber c) :=
    Finset.sum_subset (fun c hc => Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)) fun c hc hnot => by
      have h0 : c = 0 := by
        rcases Finset.mem_insert.mp hc with rfl | hcu
        · rfl
        · rcases Finset.mem_union.mp hcu with hL | hR
          · exact (hnot hL).elim
          · obtain ⟨⟨y, hy⟩, hyc⟩ := s.finite_range.mem_toFinset.mp hR
            exact (hnot ((liftSimpleIcc hab s).finite_range.mem_toFinset.mpr ⟨y,
              (dif_pos hy : (if h' : y ∈ Set.Icc a b then s.toFun ⟨y, h'⟩ else 0) = s.toFun ⟨y, hy⟩).trans hyc⟩)).elim
      rw [h0, ofReal_zero_rn, zero_mul]
  have h2 : ∑ c ∈ s.canonicalValues, ofReal c * lebesgueIcc a b hab (s.fiber c) =
      ∑ c ∈ insert 0 ((liftSimpleIcc hab s).canonicalValues ∪ s.canonicalValues),
        ofReal c * lebesgueIcc a b hab (s.fiber c) :=
    Finset.sum_subset (fun c hc => Finset.mem_insert_of_mem (Finset.mem_union_right _ hc)) fun c hc hnot => by
      have h0 : c = 0 := by
        rcases Finset.mem_insert.mp hc with rfl | hcu
        · rfl
        · rcases Finset.mem_union.mp hcu with hL | hR
          · rcases Finset.mem_insert.mp (hsub1 hL) with rfl | hR'
            · rfl
            · exact (hnot hR').elim
          · exact (hnot hR).elim
      rw [h0, ofReal_zero_rn, zero_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c = 0
  · rw [hc, ofReal_zero_rn, zero_mul, zero_mul]
  · rw [hfib c hc]; rfl

private lemma nnIntegralOn_liftIccNN {a b : ℝ} (hab : a < b)
    {g : Set.Icc a b → TINT_DEF_00015_NNExtReal}
    (hg : TINT_DEF_00023_NNMeasurable (borelSigmaIcc a b hab) g)
    {E : Set (Set.Icc a b)} (hE : E ∈ (borelSigmaIcc a b hab).sets) :
    TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E) (liftIccNN g) =
      TINT_DEF_00026_nnIntegralOn (lebesgueIcc a b hab) E g := by
  let gE : Set.Icc a b → TINT_DEF_00015_NNExtReal := fun y => g y * TINT_DEF_00024_nnIndicator E y
  have hgE_m : TINT_DEF_00023_NNMeasurable (borelSigmaIcc a b hab) gE :=
    nnMeasurable_mul hg (nnMeasurable_nnIndicator hE)
  have heq_fun : (fun x : ℝ => liftIccNN g x * TINT_DEF_00024_nnIndicator (Subtype.val '' E) x) =
      liftIccNN gE := funext fun x => by
    by_cases hx : x ∈ Set.Icc a b
    · by_cases hxe : (⟨x, hx⟩ : Set.Icc a b) ∈ E
      · have hxm : x ∈ Subtype.val '' E := ⟨⟨x, hx⟩, hxe, rfl⟩
        simp [liftIccNN, gE, TINT_DEF_00024_nnIndicator, hx, hxe, hxm]
      · have hxm : x ∉ Subtype.val '' E := fun ⟨⟨_, _⟩, h, e⟩ => hxe (by cases e; exact h)
        simp only [liftIccNN, TINT_DEF_00024_nnIndicator, dif_pos hx, if_neg hxm, mul_zero]
        dsimp [gE]; simp only [TINT_DEF_00024_nnIndicator, if_neg hxe, mul_zero]
    · have hxm : x ∉ Subtype.val '' E := fun ⟨⟨_, hy⟩, _, e⟩ => hx (e ▸ hy)
      simp [liftIccNN, TINT_DEF_00024_nnIndicator, hx, hxm]
  unfold TINT_DEF_00026_nnIntegralOn
  rw [heq_fun]
  let s := TINT_THM_00028_dyadicApprox gE hgE_m
  have hs := TINT_THM_00028_simple_approximation gE hgE_m
  have hsup1 : nnSeqSup (fun k => (s k).toNNFun) = gE := funext fun y => hs.2.2.2.1 y
  have hsup2 : nnSeqSup (fun k => (liftSimpleIcc hab (s k)).toNNFun) = liftIccNN gE := funext fun x => by
    by_cases hx : x ∈ Set.Icc a b
    · have hrange : (fun k => (liftSimpleIcc hab (s k)).toNNFun x) = fun k => (s k).toNNFun ⟨x, hx⟩ :=
        funext fun k => ext_finite (dif_pos hx)
      unfold nnSeqSup; rw [hrange]; dsimp [liftIccNN]; rw [dif_pos hx]; exact hs.2.2.2.1 ⟨x, hx⟩
    · have hrange : (fun k => (liftSimpleIcc hab (s k)).toNNFun x) = fun _ => 0 :=
        funext fun k => ext_finite (dif_neg hx)
      unfold nnSeqSup; rw [hrange]; dsimp [liftIccNN]; rw [dif_neg hx]
      exact le_antisymm (nnSup_le fun _ ⟨_, h⟩ => h ▸ le_rfl) (zero_le _)
  have hm1 := (TINT_THM_00029_monotone_convergence (lebesgueIcc a b hab)
    (fun k => (s k).toNNFun) (fun k => (s k).toNNFun_measurable) (fun k y => by
      change TINT_DEF_00015_NNExtReal.finite (s k y) ((s k).nonneg y) ≤
        TINT_DEF_00015_NNExtReal.finite (s (k + 1) y) ((s (k + 1)).nonneg y)
      exact hs.2.1 k y)).2
  have hm2 := (TINT_THM_00029_monotone_convergence TINT_DEF_00022_lebesgueMeasure1D
    (fun k => (liftSimpleIcc hab (s k)).toNNFun) (fun k => (liftSimpleIcc hab (s k)).toNNFun_measurable)
    (fun k x => by
      change TINT_DEF_00015_NNExtReal.finite (liftSimpleIcc hab (s k) x) ((liftSimpleIcc hab (s k)).nonneg x) ≤
        TINT_DEF_00015_NNExtReal.finite (liftSimpleIcc hab (s (k + 1)) x) ((liftSimpleIcc hab (s (k + 1))).nonneg x)
      show liftSimpleIcc hab (s k) x ≤ liftSimpleIcc hab (s (k + 1)) x
      dsimp [liftSimpleIcc]; split_ifs with hx; exact hs.2.1 k ⟨x, hx⟩; exact le_rfl)).2
  have hlhs : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (liftIccNN gE) =
      TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (liftSimpleIcc hab (s k)).toNNFun) := by
    rw [← hsup2]; exact hm2
  have hrhs : TINT_DEF_00026_nnIntegral (lebesgueIcc a b hab) gE =
      TINT_PRO_00023_nnSup (Set.range fun k => TINT_DEF_00026_nnIntegral (lebesgueIcc a b hab) (s k).toNNFun) := by
    rw [← hsup1]; exact hm1
  rw [hlhs, hrhs]
  congr 1; ext v; simp only [Set.mem_range]; constructor
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
    rw [TINT_PRO_00032_consistent_simple, TINT_PRO_00032_consistent_simple, simpleIntegral_liftSimpleIcc]
  · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
    rw [TINT_PRO_00032_consistent_simple, TINT_PRO_00032_consistent_simple, simpleIntegral_liftSimpleIcc]

private lemma rn_decomp_unique_fin {X : Type*} {M : TINT_DEF_00017_SigmaAlgebra X}
    (μ : TINT_DEF_00020_Measure M)
    (ν νa1 νs1 νa2 νs2 : TINT_DEF_00047_SignedMeasure M)
    (h1a : TINT_DEF_00047_IsFiniteSigned νa1) (h1s : TINT_DEF_00047_IsFiniteSigned νs1)
    (h2a : TINT_DEF_00047_IsFiniteSigned νa2) (h2s : TINT_DEF_00047_IsFiniteSigned νs2)
    (ha1 : TINT_DEF_00049_AbsContSigned νa1 μ) (hs1 : TINT_DEF_00048_MutuallySingularSignedPos νs1 μ)
    (ha2 : TINT_DEF_00049_AbsContSigned νa2 μ) (hs2 : TINT_DEF_00048_MutuallySingularSignedPos νs2 μ)
    (heq1 : ∀ E ∈ M.sets, ∃ r1 r2 : ℝ, νa1 E = .finite r1 ∧ νs1 E = .finite r2 ∧ ν E = .finite (r1 + r2))
    (heq2 : ∀ E ∈ M.sets, ∃ r1 r2 : ℝ, νa2 E = .finite r1 ∧ νs2 E = .finite r2 ∧ ν E = .finite (r1 + r2)) :
    ∀ E ∈ M.sets, νa1 E = νa2 E ∧ νs1 E = νs2 E := by
  obtain ⟨A1, B1, hA1, hB1, _, hU1, htv1, hμ1⟩ := hs1
  obtain ⟨A2, B2, hA2, hB2, _, hU2, htv2, hμ2⟩ := hs2
  let S := A1 ∪ A2
  let T := B1 ∩ B2
  have hS : S ∈ M.sets := M.union_mem hA1 hA2
  have hT : T ∈ M.sets := M.inter_mem hB1 hB2
  have hST_d : Disjoint S T := Set.disjoint_left.mpr fun x hxS ⟨hxB1, hxB2⟩ => by
    rcases hxS with hxA1 | hxA2
    · exact Set.disjoint_left.mp ‹Disjoint A1 B1› hxA1 hxB1
    · exact Set.disjoint_left.mp ‹Disjoint A2 B2› hxA2 hxB2
  have hST_u : S ∪ T = Set.univ := by
    ext x; simp only [S, T, Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
    rcases (Set.eq_univ_iff_forall.mp hU1 x) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases (Set.eq_univ_iff_forall.mp hU2 x) with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hμS : μ S = 0 := by
    have hle := measure_union_le_rn μ hA1 hA2
    rw [hμ1, hμ2, add_zero] at hle; exact le_antisymm hle (zero_le _)
  have htv1T : TINT_DEF_00048_totalVarMeasure νs1 T = 0 :=
    le_antisymm (le_trans (measure_mono_rn _ hT hB1 Set.inter_subset_left) (le_of_eq htv1)) (zero_le _)
  have htv2T : TINT_DEF_00048_totalVarMeasure νs2 T = 0 :=
    le_antisymm (le_trans (measure_mono_rn _ hT hB2 Set.inter_subset_right) (le_of_eq htv2)) (zero_le _)
  have hzero_of_tv0 : ∀ (σ : TINT_DEF_00047_SignedMeasure M) (C : Set X), C ∈ M.sets →
      TINT_DEF_00048_totalVarMeasure σ C = 0 → σ C = .finite 0 := fun σ C hC h0 => by
    have hj := TINT_THM_00060_jordan_decomposition σ
    have hp0 : TINT_DEF_00048_posVarMeasure σ C = 0 :=
      le_antisymm (le_trans (nn_le_add_right_rn _ _) (le_of_eq h0)) (zero_le _)
    have hn0 : TINT_DEF_00048_negVarMeasure σ C = 0 :=
      le_antisymm (le_trans (nn_le_add_left_rn _ _) (le_of_eq h0)) (zero_le _)
    rcases hj.2.2.1 C hC with ⟨hpi, _⟩ | ⟨rp, rn, _, _, hrpe, hrne, hv⟩
    · rw [hp0] at hpi; cases hpi
    · rw [hp0] at hrpe; rw [hn0] at hrne
      have hrp0 : rp = 0 := (congrArg TINT_DEF_00015_NNExtReal.toReal hrpe).symm
      have hrn0 : rn = 0 := (congrArg TINT_DEF_00015_NNExtReal.toReal hrne).symm
      rw [hv, hrp0, hrn0, sub_self]
  intro E hE
  have hES : E ∩ S ∈ M.sets := M.inter_mem hE hS
  have hET : E ∩ T ∈ M.sets := M.inter_mem hE hT
  have hμES : μ (E ∩ S) = 0 :=
    le_antisymm (le_trans (measure_mono_rn μ hES hS Set.inter_subset_right) (le_of_eq hμS)) (zero_le _)
  have ha1_ES : νa1 (E ∩ S) = .finite 0 := ha1 (E ∩ S) hES hμES
  have ha2_ES : νa2 (E ∩ S) = .finite 0 := ha2 (E ∩ S) hES hμES
  have hs1_ET : νs1 (E ∩ T) = .finite 0 := hzero_of_tv0 νs1 (E ∩ T) hET
    (le_antisymm (le_trans (measure_mono_rn _ hET hT Set.inter_subset_right) (le_of_eq htv1T)) (zero_le _))
  have hs2_ET : νs2 (E ∩ T) = .finite 0 := hzero_of_tv0 νs2 (E ∩ T) hET
    (le_antisymm (le_trans (measure_mono_rn _ hET hT Set.inter_subset_right) (le_of_eq htv2T)) (zero_le _))
  have hs_ES : νs1 (E ∩ S) = νs2 (E ∩ S) := by
    obtain ⟨r1, r2, h1, h2, h3⟩ := heq1 (E ∩ S) hES
    obtain ⟨q1, q2, g1, g2, g3⟩ := heq2 (E ∩ S) hES
    have hr1 : r1 = 0 := congrArg Chapter6.DominatedConvergence.extToReal (h1.symm.trans ha1_ES)
    have hq1 : q1 = 0 := congrArg Chapter6.DominatedConvergence.extToReal (g1.symm.trans ha2_ES)
    have heq_v : r1 + r2 = q1 + q2 := congrArg Chapter6.DominatedConvergence.extToReal (h3.symm.trans g3)
    rw [h2, g2]; exact congrArg TINT_DEF_00015_ExtReal.finite (by linarith)
  have ha_ET : νa1 (E ∩ T) = νa2 (E ∩ T) := by
    obtain ⟨r1, r2, h1, h2, h3⟩ := heq1 (E ∩ T) hET
    obtain ⟨q1, q2, g1, g2, g3⟩ := heq2 (E ∩ T) hET
    have hr2 : r2 = 0 := congrArg Chapter6.DominatedConvergence.extToReal (h2.symm.trans hs1_ET)
    have hq2 : q2 = 0 := congrArg Chapter6.DominatedConvergence.extToReal (g2.symm.trans hs2_ET)
    have heq_v : r1 + r2 = q1 + q2 := congrArg Chapter6.DominatedConvergence.extToReal (h3.symm.trans g3)
    rw [h1, g1]; exact congrArg TINT_DEF_00015_ExtReal.finite (by linarith)
  have hadd_split : ∀ (σ : TINT_DEF_00047_SignedMeasure M), TINT_DEF_00047_IsFiniteSigned σ →
      ∃ u v : ℝ, σ (E ∩ S) = .finite u ∧ σ (E ∩ T) = .finite v ∧ σ E = .finite (u + v) := fun σ hfin => by
    obtain ⟨r, hr⟩ := hfin E hE
    obtain ⟨u, hu, hdiff⟩ := (TINT_PRO_00053_fin_additivity_and_finite_heredity σ).2.1 hES hE Set.inter_subset_left r hr
    have heq_d : E \ (E ∩ S) = E ∩ T := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; constructor
      · rintro ⟨hxE, hn⟩
        rcases Set.eq_univ_iff_forall.mp hST_u x with h1 | h2
        · exact (hn ⟨hxE, h1⟩).elim
        · exact ⟨hxE, h2⟩
      · rintro ⟨hxE, hxT⟩; exact ⟨hxE, fun ⟨_, hxS⟩ => Set.disjoint_left.mp hST_d hxS hxT⟩
    rw [heq_d] at hdiff
    exact ⟨u, r - u, hu, hdiff, by rw [show u + (r - u) = r by ring]; exact hr⟩
  constructor
  · obtain ⟨u1, v1, hu1, hv1, he1⟩ := hadd_split νa1 h1a
    obtain ⟨u2, v2, hu2, hv2, he2⟩ := hadd_split νa2 h2a
    have h1 : u1 = u2 := congrArg Chapter6.DominatedConvergence.extToReal (hu1.symm.trans (ha1_ES.trans (ha2_ES.symm.trans hu2)))
    have h2 : v1 = v2 := congrArg Chapter6.DominatedConvergence.extToReal (hv1.symm.trans (ha_ET.trans hv2))
    rw [he1, he2, h1, h2]
  · obtain ⟨u1, v1, hu1, hv1, he1⟩ := hadd_split νs1 h1s
    obtain ⟨u2, v2, hu2, hv2, he2⟩ := hadd_split νs2 h2s
    have h1 : u1 = u2 := congrArg Chapter6.DominatedConvergence.extToReal (hu1.symm.trans (hs_ES.trans hu2))
    have h2 : v1 = v2 := congrArg Chapter6.DominatedConvergence.extToReal (hv1.symm.trans (hs1_ET.trans (hs2_ET.symm.trans hv2)))
    rw [he1, he2, h1, h2]

private lemma stieltjes_singular_of_monotone {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    (hH : IsStieltjesGenerator a b H) (hH_sing : TINT_DEF_00046_IsSingularBV a b H) :
    TINT_DEF_00048_MutuallySingular (stieltjesMeasure hab hH) (lebesgueIcc a b hab) := by
  let μH := stieltjesMeasure hab hH
  obtain ⟨νa, νs, h, _, _, hadd, _, hsing, hrn, hhint⟩ :=
    TINT_THM_00061_lebesgue_radon_nikodym_vonNeumann (lebesgueIcc a b hab) μH
      (lebesgueIcc_isFinite a b hab) (stieltjesMeasure_isFinite hab hH)
  let hR : ℝ → TINT_DEF_00015_ExtReal := fun x => (liftIccNN h x).toExtReal
  have hhR_nn : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D (liftIccNN h) :=
    liftIccNN_measurable hab hrn.1
  have hhR_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D hR := hhR_nn
  have hhR_pos : (fun x => extPosPart (hR x)) = liftIccNN h := funext fun x => by
    dsimp [hR]; cases liftIccNN h x with
    | finite r hr => dsimp [extPosPart, TINT_DEF_00015_NNExtReal.toExtReal]; exact ofReal_of_nonneg hr
    | posInf => rfl
  have hhR_neg : (fun x => extNegPart (hR x)) = fun _ => 0 := funext fun x => by
    dsimp [hR]; cases liftIccNN h x with
    | finite r hr =>
      dsimp [extNegPart, TINT_DEF_00015_NNExtReal.toExtReal, ofReal]
      exact ext_finite (max_eq_right (neg_nonpos.mpr hr))
    | posInf => rfl
  have hIcc_eq_univ : Subtype.val '' (Set.univ : Set (Set.Icc a b)) = Set.Icc a b := by ext t; simp
  have hhR_L1 : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D hR := by
    refine ⟨hhR_m, ?_, ?_⟩
    · rw [hhR_pos]
      have h1 := nnIntegralOn_liftIccNN hab hrn.1 (borelSigmaIcc a b hab).univ_mem
      rw [hIcc_eq_univ] at h1
      have h2 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (liftIccNN h) =
          TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (liftIccNN h) := by
        unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x
        by_cases hx : x ∈ Set.Icc a b <;> simp [liftIccNN, TINT_DEF_00024_nnIndicator, hx]
      have h3 : TINT_DEF_00026_nnIntegralOn (lebesgueIcc a b hab) Set.univ h =
          TINT_DEF_00026_nnIntegral (lebesgueIcc a b hab) h := by
        unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext y; simp [TINT_DEF_00024_nnIndicator]
      rw [h2, h1, h3]; exact hhint
    · rw [hhR_neg, nnIntegral_zero_1d]; exact finite_lt_posInf 0 le_rfl
  have hhR_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
      (fun x => TINT_CNV_00002_mulMeasure (hR x) (extIndicator (Set.Icc a b) x)) := by
    have heq : (fun x => TINT_CNV_00002_mulMeasure (hR x) (extIndicator (Set.Icc a b) x)) = hR :=
      funext fun x => by
        by_cases hx : x ∈ Set.Icc a b
        · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          cases hR x <;> simp [mul_one]
        · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
          dsimp [hR, liftIccNN]; rw [dif_neg hx]
          cases hR x <;> simp [TINT_DEF_00015_NNExtReal.toExtReal]
    rwa [heq]
  let A : ℝ → ℝ := fun x => TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) hR
  have hA_eq_nn : ∀ {w : ℝ},
      A w = (TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a w) (liftIccNN h)).toReal :=
    fun {w} => by
      unfold A TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      rw [extPosPart_mul_extInd hR (Set.Icc a w), extNegPart_mul_extInd hR (Set.Icc a w)]
      simp_rw [congrFun hhR_pos, congrFun hhR_neg]
      simp only [zero_mul]
      rw [nnIntegral_zero_1d]
      rw [show (0 : TINT_DEF_00015_NNExtReal).toReal = 0 from rfl, sub_zero]; rfl
  have hA_a : A a = 0 := by
    rw [hA_eq_nn, Set.Icc_self,
        (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D (liftIccNN h) (liftIccNN h)).2.2.2 {a}
          (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2]; rfl
  have hA_d : TINT_DEF_00027_AlmostEverywhere TINT_DEF_00022_lebesgueMeasure1D
      (fun x => x ∈ Set.Icc a b → HasDerivAt A (extToReal (hR x)) x) :=
    (TINT_THM_00056_lebesgue_ftc hab A).1.2.1 hR hhR_L1I (fun x _ => by rw [hA_a, zero_add])
  have hA_le_H : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → A v - A u ≤ H v - H u := fun u v hu huv hv => by
    have hdiff_eq : ∀ {w : ℝ}, a ≤ w → w ≤ b →
        ofReal (A w) = νa { y : Set.Icc a b | y.1 ≤ w } := fun {w} haw hwb => by
      have himg : Subtype.val '' { y : Set.Icc a b | y.1 ≤ w } = Set.Icc a w := by
        ext t; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, ha', _⟩, h1, e⟩ => e ▸ ⟨ha', h1⟩, fun ⟨h1, h2⟩ => ⟨⟨t, ⟨h1, le_trans h2 hwb⟩⟩, h2, rfl⟩⟩
      have hIm : { y : Set.Icc a b | y.1 ≤ w } ∈ (borelSigmaIcc a b hab).sets := by
        change Subtype.val ⁻¹' Set.Iic w ∈ (borelSigmaIcc a b hab).sets
        exact borelR_preimage_mem_borelIcc hab (by
          have ho : IsOpen (Set.Iic w)ᶜ := isClosed_Iic.isOpen_compl
          simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hM => hM ho))
      have hnn := nnIntegralOn_liftIccNN hab hrn.1 hIm
      rw [himg, ← hrn.2 _ hIm] at hnn
      have hfin_a : νa { y : Set.Icc a b | y.1 ≤ w } < posInf :=
        lt_of_le_of_lt (le_trans (nn_le_add_right_rn _ _) (le_of_eq (hadd _ hIm)))
          (lt_of_le_of_lt (measure_le_univ_rn μH hIm) (stieltjesMeasure_isFinite hab hH))
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp hfin_a
      rw [hA_eq_nn, hnn, hreq]; exact ofReal_of_nonneg hr
    have hsp : { t : Set.Icc a b | t.1 ≤ v } = { t : Set.Icc a b | t.1 ≤ u } ∪ iocSub a b u v := by
      ext ⟨t, _⟩; simp only [Set.mem_setOf_eq, Set.mem_union, iocSub]; constructor
      · intro htv; rcases le_or_gt t u with h1' | h1'; exact Or.inl h1'; exact Or.inr ⟨h1', htv⟩
      · rintro (h1' | ⟨_, h1'⟩); exact le_trans h1' (le_of_lt huv); exact h1'
    have hd : Disjoint { t : Set.Icc a b | t.1 ≤ u } (iocSub a b u v) :=
      Set.disjoint_left.mpr fun _ h1' h2' => not_lt_of_ge h1' h2'.1
    have hIu_m : { t : Set.Icc a b | t.1 ≤ u } ∈ (borelSigmaIcc a b hab).sets := by
      change Subtype.val ⁻¹' Set.Iic u ∈ (borelSigmaIcc a b hab).sets
      exact borelR_preimage_mem_borelIcc hab (by
        have ho : IsOpen (Set.Iic u)ᶜ := isClosed_Iic.isOpen_compl
        simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hM => hM ho))
    have hioc_m : iocSub a b u v ∈ (borelSigmaIcc a b hab).sets :=
      fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)
    have hun := TINT_PRO_00026_union_disjoint (μ := νa) hIu_m hioc_m hd
    rw [← hsp] at hun
    have hle_ioc : νa (iocSub a b u v) ≤ ofReal (H v - H u) := by
      rw [← stieltjesMeasure_ioc hab hH hu huv hv, ← hadd _ hioc_m]
      exact nn_le_add_right_rn _ _
    have hAu := hdiff_eq hu (le_trans (le_of_lt huv) hv)
    have hAv := hdiff_eq (le_trans hu (le_of_lt huv)) hv
    have hA_nn : ∀ {w : ℝ}, 0 ≤ A w := fun {w} => by
      rw [hA_eq_nn]
      cases TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a w) (liftIccNN h) with
      | finite _ hr => exact hr
      | posInf => exact le_rfl
    have hfin_i : νa (iocSub a b u v) < posInf :=
      lt_of_le_of_lt hle_ioc (by rw [ofReal_of_nonneg (sub_nonneg.mpr (hH.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))]; exact finite_lt_posInf _ _)
    obtain ⟨ri, _, hri⟩ := (lt_posInf_iff_exists_finite _).mp hfin_i
    rw [← hAv, ← hAu, hri, ofReal_of_nonneg hA_nn, ofReal_of_nonneg hA_nn] at hun
    rw [hri, ofReal_of_nonneg (sub_nonneg.mpr (hH.1 ⟨hu, le_trans (le_of_lt huv) hv⟩ ⟨le_trans hu (le_of_lt huv), hv⟩ (le_of_lt huv)))] at hle_ioc
    have hre : A v = A u + ri := congrArg TINT_DEF_00015_NNExtReal.toReal hun
    have hle_r : ri ≤ H v - H u := hle_ioc
    linarith
  have hA_mono : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → 0 ≤ A v - A u := fun u v _ huv hv => by
    rw [hA_eq_nn (w := v), hA_eq_nn (w := u)]
    have hfin_v : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a v) (liftIccNN h) < posInf :=
      lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D (liftIccNN h) (liftIccNN h)).2.1 _ _
        (Set.Icc_subset_Icc_right hv)) (by
          have h1 := nnIntegralOn_liftIccNN hab hrn.1 (borelSigmaIcc a b hab).univ_mem
          rw [hIcc_eq_univ] at h1; rw [h1]
          have h3 : TINT_DEF_00026_nnIntegralOn (lebesgueIcc a b hab) Set.univ h =
              TINT_DEF_00026_nnIntegral (lebesgueIcc a b hab) h := by
            unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext y; simp [TINT_DEF_00024_nnIndicator]
          rw [h3]; exact hhint)
    exact sub_nonneg.mpr (toReal_le_toReal hfin_v
      ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D (liftIccNN h) (liftIccNN h)).2.1 _ _
        (Set.Icc_subset_Icc_right (le_of_lt huv))))
  -- `h = 0` `λ₁`-c.t.p. en `[a, b]`
  obtain ⟨ZA, hZAm, hZA0, hZAc⟩ := hA_d
  obtain ⟨ZH, hZHm, hZH0, hZHc⟩ := hH_sing
  have hh_fin_ae := (TINT_PRO_00032_zero_and_finite_ae (lebesgueIcc a b hab) hrn.1).2 hhint
  obtain ⟨ZF, hZFm, hZF0, hZFc⟩ := hh_fin_ae
  have hZ1 := exists_borel_null_superset hZA0
  have hZ2 := exists_borel_null_superset hZH0
  have hZ3 := exists_borel_null_superset (pair_null_1d a b).2
  obtain ⟨G1, hG1m, hZ1G, hG10⟩ := hZ1
  obtain ⟨G2, hG2m, hZ2G, hG20⟩ := hZ2
  obtain ⟨G3, hG3m, hZ3G, hG30⟩ := hZ3
  let N : Set (Set.Icc a b) := ZF ∪ (Subtype.val ⁻¹' (G1 ∪ G2 ∪ G3))
  have hNm : N ∈ (borelSigmaIcc a b hab).sets :=
    (borelSigmaIcc a b hab).union_mem hZFm
      (borelR_preimage_mem_borelIcc hab
        (TINT_DEF_00019_borelSigmaR.union_mem (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m) hG3m))
  have hN0 : lebesgueIcc a b hab N = 0 := by
    have hU0 : TINT_DEF_00022_lebesgueMeasure1D (G1 ∪ G2 ∪ G3) = 0 := by
      have h1 := measure_union_le_rn TINT_DEF_00022_lebesgueMeasure1D
        (borelR_subset_lebesgue1D (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m))
        (borelR_subset_lebesgue1D hG3m)
      have h2 := measure_union_le_rn TINT_DEF_00022_lebesgueMeasure1D
        (borelR_subset_lebesgue1D hG1m) (borelR_subset_lebesgue1D hG2m)
      rw [hG10, hG20, add_zero] at h2; rw [le_antisymm h2 (zero_le _), hG30, add_zero] at h1
      exact le_antisymm h1 (zero_le _)
    have hpre0 : lebesgueIcc a b hab (Subtype.val ⁻¹' (G1 ∪ G2 ∪ G3)) = 0 := by
      change TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' (Subtype.val ⁻¹' (G1 ∪ G2 ∪ G3))) = 0
      exact le_antisymm (le_trans (measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D
        (borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (borelR_preimage_mem_borelIcc hab
          (TINT_DEF_00019_borelSigmaR.union_mem (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m) hG3m))))
        (borelR_subset_lebesgue1D (TINT_DEF_00019_borelSigmaR.union_mem (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m) hG3m))
        (Set.image_preimage_subset _ _)) (le_of_eq hU0)) (zero_le _)
    have hle := measure_union_le_rn (lebesgueIcc a b hab) hZFm
      (borelR_preimage_mem_borelIcc hab (TINT_DEF_00019_borelSigmaR.union_mem (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m) hG3m))
    rw [hZF0, hpre0, add_zero] at hle; exact le_antisymm hle (zero_le _)
  have hh_zero_ae : TINT_DEF_00027_AlmostEverywhere (lebesgueIcc a b hab) (fun y => h y = 0) :=
    ⟨N, hNm, hN0, fun ⟨x, hxI⟩ hxN => by
      have hxZF : (⟨x, hxI⟩ : Set.Icc a b) ∉ ZF := fun hm => hxN (Or.inl hm)
      have hxG1 : x ∉ G1 := fun hm => hxN (Or.inr (Or.inl (Or.inl hm)))
      have hxG2 : x ∉ G2 := fun hm => hxN (Or.inr (Or.inl (Or.inr hm)))
      have hxG3 : x ∉ G3 := fun hm => hxN (Or.inr (Or.inr hm))
      have hxO : x ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hxI.1 (fun e => hxG3 (hZ3G (Or.inl e.symm))),
         lt_of_le_of_ne hxI.2 (fun e => hxG3 (hZ3G (Or.inr e)))⟩
      have hdA := (hZAc x (fun hm => hxG1 (hZ1G hm)) hxI).tendsto_slope_zero_right
      have hdH := (hZHc x (fun hm => hxG2 (hZ2G hm)) hxI).tendsto_slope_zero_right
      have hge0 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ t⁻¹ • (A (x + t) - A x) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hxO.2)) fun t ht => by
          rw [smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht.1))
            (hA_mono x (x + t) hxI.1 (by linarith [ht.1]) (by linarith [ht.2]))
      have hleH : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          t⁻¹ • (A (x + t) - A x) ≤ t⁻¹ • (H (x + t) - H x) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hxO.2)) fun t ht => by
          rw [smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (hA_le_H x (x + t) hxI.1 (by linarith [ht.1]) (by linarith [ht.2]))
            (inv_nonneg.mpr (le_of_lt ht.1))
      have h0le := ge_of_tendsto hdA hge0
      have hle0 := le_of_tendsto_of_tendsto hdA hdH hleH
      have hval0 : extToReal (hR x) = 0 := le_antisymm hle0 h0le
      obtain ⟨r, hr, hreq⟩ := (lt_posInf_iff_exists_finite _).mp (hZFc ⟨x, hxI⟩ hxZF)
      have hr0 : r = 0 := by
        dsimp [hR, liftIccNN] at hval0; rw [dif_pos hxI, hreq] at hval0; exact hval0
      change h ⟨x, hxI⟩ = 0; rw [hreq]; exact ext_finite hr0⟩
  have hνa_zero : ∀ E ∈ (borelSigmaIcc a b hab).sets, νa E = 0 := fun E hE => by
    rw [hrn.2 E hE]
    have h0_all : TINT_DEF_00026_nnIntegral (lebesgueIcc a b hab) h = 0 :=
      (TINT_PRO_00032_zero_and_finite_ae (lebesgueIcc a b hab) hrn.1).1.mpr hh_zero_ae
    exact le_antisymm (le_trans ((TINT_PRO_00032_mono_homog_null (lebesgueIcc a b hab) _ h).1
      (fun y => by by_cases hy : y ∈ E <;> simp [TINT_DEF_00024_nnIndicator, hy])) (le_of_eq h0_all)) (zero_le _)
  obtain ⟨A', B', hA', hB', hd', hU', hνsB, hlamA⟩ := hsing
  exact ⟨A', B', hA', hB', hd', hU', by rw [← hadd B' hB', hνa_zero B' hB', zero_add, hνsB], hlamA⟩

private lemma signedStieltjes_singular_of_isSingularBV {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x)))
    (hF_sing : TINT_DEF_00046_IsSingularBV a b F) :
    TINT_DEF_00048_MutuallySingularSignedPos (signedStieltjesMeasure hab hf hrc) (lebesgueIcc a b hab) := by
  have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
  let hT : IsStieltjesGenerator a b (TINT_DEF_00044_varCum a F) :=
    ⟨hJ.1, varCum_rightContinuous hab hf hrc⟩
  have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hf
  have hT_sing : TINT_DEF_00046_IsSingularBV a b (TINT_DEF_00044_varCum a F) := by
    obtain ⟨Z1, hZ1m, hZ10, hZ1c⟩ := hF_sing
    obtain ⟨Z2, hZ2m, hZ20, hZ2c⟩ := h54.2.2.2.2
    refine ⟨Z1 ∪ Z2, TINT_DEF_00022_lebesgueSigma1D.union_mem hZ1m hZ2m, ?_, fun x hx hxI => ?_⟩
    · have hle := measure_union_le_rn TINT_DEF_00022_lebesgueMeasure1D hZ1m hZ2m
      rw [hZ10, hZ20, add_zero] at hle; exact le_antisymm hle (zero_le _)
    · have hd0 : deriv F x = 0 := (hZ1c x (fun hm => hx (Or.inl hm)) hxI).deriv
      have hdT := hZ2c x (fun hm => hx (Or.inr hm)) hxI
      rwa [hd0, abs_zero] at hdT
  have hms := stieltjes_singular_of_monotone hab hT hT_sing
  have htv_eq := (signedStieltjesMeasure_spec hab hf hrc).2.2.2
  obtain ⟨A, B, hA, hB, hd, hU, h1, h2⟩ := hms
  exact ⟨A, B, hA, hB, hd, hU, by rwa [htv_eq B hB], h2⟩

/-- `TINT-THM-00064` (Partes 2b y 2c — equivalencia general de singularidad en `BV([a, b])`
e identificación explícita con la descomposición de Lebesgue–Radon–Nikodym):
para toda `F ∈ BV([a, b])` continua por la derecha en `[a, b)`, con descomposición canónica
`F(x) = F(a) + F_ac(x) + F_s(x)` (`TINT-THM-00058`):
- **(2b)** `F` es singular en `BV([a, b])` si y solo si `|ν_F| ⊥ λ₁` sobre `ℬ([a, b])`;
- **(2c)** `F_ac` y `F_s` son de variación acotada y continuas por la derecha en `[a, b)`,
  `F_s` es singular, y la descomposición de Lebesgue–Radon–Nikodym `ν_F = ν_a + ν_s`
  respecto de `λ₁|_{[a, b]}` es única y satisface `ν_a = ν_{F_ac} = ∫ F' dλ₁` (con densidad
  `dν_a/dλ₁ = F'` `λ₁`-c.t.p.) y `ν_s = ν_{F_s}` (con `|ν_{F_s}| ⊥ λ₁`). -/
theorem TINT_THM_00064_singular_iff_and_rn_bridge {a b : ℝ} (hab : a < b)
    (F : ℝ → ℝ) (hf : TINT_DEF_00011_IsBV hab F)
    (hrc : ∀ x ∈ Set.Ico a b, Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x))) :
    let Fp : ℝ → ℝ := fun x =>
      if x ∈ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L : ℝ, HasDerivAt F L x } then deriv F x else 0
    let F_ac : ℝ → ℝ := fun x =>
      TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) (ofRealFun Fp)
    let F_s : ℝ → ℝ := fun x => F x - F a - F_ac x
    let νF := signedStieltjesMeasure hab hf hrc
    (TINT_DEF_00046_IsSingularBV a b F ↔
      TINT_DEF_00048_MutuallySingularSignedPos νF (lebesgueIcc a b hab)) ∧
    (∃ (hFac_bv : TINT_DEF_00011_IsBV hab F_ac)
       (hFac_rc : ∀ x ∈ Set.Ico a b, Tendsto F_ac (nhdsWithin x (Set.Ioi x)) (nhds (F_ac x)))
       (hFs_bv : TINT_DEF_00011_IsBV hab F_s)
       (hFs_rc : ∀ x ∈ Set.Ico a b, Tendsto F_s (nhdsWithin x (Set.Ioi x)) (nhds (F_s x)))
       (νa νs : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab))
       (g : Set.Icc a b → TINT_DEF_00015_ExtReal),
      F_ac a = 0 ∧ F_s a = 0 ∧ TINT_DEF_00046_IsSingularBV a b F_s ∧
      TINT_DEF_00047_IsFiniteSigned νa ∧ TINT_DEF_00047_IsFiniteSigned νs ∧
      TINT_DEF_00049_AbsContSigned νa (lebesgueIcc a b hab) ∧
      TINT_DEF_00048_MutuallySingularSignedPos νs (lebesgueIcc a b hab) ∧
      TINT_DEF_00049_IsRNDerivSigned νa (lebesgueIcc a b hab) g ∧
      TINT_DEF_00028_L1Integrable (lebesgueIcc a b hab) g ∧
      (∀ E ∈ (borelSigmaIcc a b hab).sets, νa E = signedStieltjesMeasure hab hFac_bv hFac_rc E) ∧
      (∀ E ∈ (borelSigmaIcc a b hab).sets, νs E = signedStieltjesMeasure hab hFs_bv hFs_rc E) ∧
      (∀ E ∈ (borelSigmaIcc a b hab).sets,
        ∃ r1 r2 : ℝ, νa E = .finite r1 ∧ νs E = .finite r2 ∧ νF E = .finite (r1 + r2)) ∧
      (∀ E ∈ (borelSigmaIcc a b hab).sets,
        νa E = .finite (TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E) (ofRealFun Fp))) ∧
      TINT_DEF_00027_AlmostEverywhere (lebesgueIcc a b hab) (fun y => g y = .finite (Fp y.1)) ∧
      (∀ νa' νs' : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab),
        TINT_DEF_00047_IsFiniteSigned νa' → TINT_DEF_00047_IsFiniteSigned νs' →
        TINT_DEF_00049_AbsContSigned νa' (lebesgueIcc a b hab) →
        TINT_DEF_00048_MutuallySingularSignedPos νs' (lebesgueIcc a b hab) →
        (∀ E ∈ (borelSigmaIcc a b hab).sets,
          ∃ r1 r2 : ℝ, νa' E = .finite r1 ∧ νs' E = .finite r2 ∧ νF E = .finite (r1 + r2)) →
        ∀ E ∈ (borelSigmaIcc a b hab).sets, νa' E = νa E ∧ νs' E = νs E)) := by
  intro Fp F_ac F_s νF
  have h58 := (TINT_THM_00058_lebesgue_decomposition_bv hab hf).1
  have hFac_ac : TINT_DEF_00045_IsACOnIcc a b F_ac := h58.1
  have hFs_bv : TINT_DEF_00011_IsBV hab F_s := h58.2.1
  have hFs_sing : TINT_DEF_00046_IsSingularBV a b F_s := h58.2.2.1
  have hFac_a : F_ac a = 0 := h58.2.2.2.1
  have hFs_a : F_s a = 0 := h58.2.2.2.2.1
  have hFac_cb := (TINT_PRO_00051_lip_subset_ac_subset_cont_bv hab F_ac).2 hFac_ac
  have hFac_bv : TINT_DEF_00011_IsBV hab F_ac := hFac_cb.2.2
  have hFac_rc : ∀ x ∈ Set.Ico a b, Tendsto F_ac (nhdsWithin x (Set.Ioi x)) (nhds (F_ac x)) :=
    fun x hx => ((hFac_cb.2.1 x ⟨hx.1, le_of_lt hx.2⟩).mono
      (show Set.Ioo x b ⊆ Set.Icc a b from fun _ ht => ⟨le_trans hx.1 (le_of_lt ht.1), le_of_lt ht.2⟩)).mono_left
      (le_of_eq (nhdsWithin_Ioo_eq_nhdsGT hx.2).symm)
  have hFs_rc : ∀ x ∈ Set.Ico a b, Tendsto F_s (nhdsWithin x (Set.Ioi x)) (nhds (F_s x)) :=
    fun x hx => ((hrc x hx).sub_const (F a)).sub (hFac_rc x hx)
  -- `ν_int` inducida por `Fp` sobre `ℬ([a, b])` coincide con `ν_{F_ac}`
  have h54 := TINT_THM_00054_bv_diff_and_var_deriv hab hf
  let gp : ℝ → TINT_DEF_00015_NNExtReal := fun t => extPosPart (ofRealFun Fp t)
  let gn : ℝ → TINT_DEF_00015_NNExtReal := fun t => extNegPart (ofRealFun Fp t)
  have hgp_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D gp :=
    (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D h54.2.2.1 h54.2.2.1).2.2.2.2.1
  have hgn_m : TINT_DEF_00023_NNMeasurable TINT_DEF_00022_lebesgueSigma1D gn :=
    (TINT_PRO_00030_algebra TINT_DEF_00022_lebesgueSigma1D h54.2.2.1 h54.2.2.1).2.2.2.2.2.1
  have htv_nn : 0 ≤ TINT_DEF_00011_totalVar a b F := by
    have hJ := TINT_PRO_00049_jordan_minimal_decomp hab hf
    have h1 := hJ.1 ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hab)
    have h2 : TINT_DEF_00044_varCum a F a = 0 := TINT_DEF_00011_totalVar_self a F
    change 0 ≤ TINT_DEF_00044_varCum a F b; linarith
  have hgp_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) gp < posInf :=
    lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
      by_cases ht : t ∈ Set.Icc a b
      · simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one]
        dsimp [gp, extPosPart, ofRealFun]
        rw [ofReal_of_nonneg (abs_nonneg (Fp t))]
        exact max_le (le_abs_self (Fp t)) (abs_nonneg (Fp t))
      · simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]; exact le_rfl)
      (lt_of_le_of_lt h54.2.2.2.1 (by rw [ofReal_of_nonneg htv_nn]; exact finite_lt_posInf _ _))
  have hgn_fin : TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) gn < posInf :=
    lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D _ _).1 fun t => by
      by_cases ht : t ∈ Set.Icc a b
      · simp only [TINT_DEF_00024_nnIndicator, if_pos ht, mul_one]
        dsimp [gn, extNegPart, ofRealFun]
        rw [ofReal_of_nonneg (abs_nonneg (Fp t))]
        exact max_le (neg_le_abs (Fp t)) (abs_nonneg (Fp t))
      · simp only [TINT_DEF_00024_nnIndicator, if_neg ht, mul_zero]; exact le_rfl)
      (lt_of_le_of_lt h54.2.2.2.1 (by rw [ofReal_of_nonneg htv_nn]; exact finite_lt_posInf _ _))
  let μp_ind := TINT_COR_00007_inducedMeasure TINT_DEF_00022_lebesgueMeasure1D hgp_m
  let μn_ind := TINT_COR_00007_inducedMeasure TINT_DEF_00022_lebesgueMeasure1D hgn_m
  let μp : TINT_DEF_00020_Measure (borelSigmaIcc a b hab) :=
    { toFun := fun E => μp_ind (Subtype.val '' E)
      empty := by simp [μp_ind.empty]
      iUnion_disjoint := fun E hE hd => by
        rw [Set.image_iUnion]
        exact μp_ind.iUnion_disjoint (fun n => Subtype.val '' E n)
          (fun n => borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (hE n)))
          (fun i j hij => Set.disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ =>
            Set.disjoint_left.mp (hd hij) hx (Subtype.ext (hxe.trans hye.symm) ▸ hy)) }
  let μn : TINT_DEF_00020_Measure (borelSigmaIcc a b hab) :=
    { toFun := fun E => μn_ind (Subtype.val '' E)
      empty := by simp [μn_ind.empty]
      iUnion_disjoint := fun E hE hd => by
        rw [Set.image_iUnion]
        exact μn_ind.iUnion_disjoint (fun n => Subtype.val '' E n)
          (fun n => borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (hE n)))
          (fun i j hij => Set.disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ =>
            Set.disjoint_left.mp (hd hij) hx (Subtype.ext (hxe.trans hye.symm) ▸ hy)) }
  have hIcc_u : Subtype.val '' (Set.univ : Set (Set.Icc a b)) = Set.Icc a b := by ext t; simp
  have hμp_fin : TINT_DEF_00020_IsFinite μp := by
    change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' Set.univ) gp < posInf
    rw [hIcc_u]; exact hgp_fin
  have hμn_fin : TINT_DEF_00020_IsFinite μn := by
    change TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' Set.univ) gn < posInf
    rw [hIcc_u]; exact hgn_fin
  let νint := signedOfPosFin μp μn hμn_fin
  have hνint_fin : TINT_DEF_00047_IsFiniteSigned νint := fun E _ => by
    obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μp ‹_›) hμp_fin)
    exact ⟨rp - (μn E).toReal, by dsimp [νint, signedOfPosFin]; rw [hrp]⟩
  have hνint_eq_l1 : ∀ E ∈ (borelSigmaIcc a b hab).sets,
      νint E = .finite (TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E) (ofRealFun Fp)) :=
    fun E hE => by
      obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μp hE) hμp_fin)
      dsimp [νint, signedOfPosFin]; rw [hrp]
      unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
      rw [extPosPart_mul_extInd (ofRealFun Fp) (Subtype.val '' E),
          extNegPart_mul_extInd (ofRealFun Fp) (Subtype.val '' E)]
      have h1 : μp E = TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E) gp := rfl
      have h2 : μn E = TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' E) gn := rfl
      have hpe : (fun x => extPosPart (ofRealFun Fp x)) = gp := rfl
      have hne : (fun x => extNegPart (ofRealFun Fp x)) = gn := rfl
      simp_rw [congrFun hpe, congrFun hne]
      exact congrArg TINT_DEF_00015_ExtReal.finite (by
        change rp - (μn E).toReal = (μp E).toReal - (μn E).toReal
        rw [hrp]; rfl)
  have hνint_a : νint (leftAtom a b hab) = .finite 0 := by
    rw [hνint_eq_l1 _ (fun _ hM => hM (Or.inl (Or.inr rfl)))]
    have himg : Subtype.val '' leftAtom a b hab = {a} := by ext t; simp [leftAtom]
    rw [himg]; congr 1; unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
    rw [extPosPart_mul_extInd (ofRealFun Fp) {a}, extNegPart_mul_extInd (ofRealFun Fp) {a}]
    have hpe : (fun x => extPosPart (ofRealFun Fp x)) = gp := rfl
    have hne : (fun x => extNegPart (ofRealFun Fp x)) = gn := rfl
    simp_rw [congrFun hpe, congrFun hne]
    have h0p := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D gp gp).2.2.2 {a}
      (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2
    have h0n := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D gn gn).2.2.2 {a}
      (lebesgue1D_singleton a).1 (lebesgue1D_singleton a).2
    change (TINT_DEF_00026_nnIntegralOn _ {a} gp).toReal - (TINT_DEF_00026_nnIntegralOn _ {a} gn).toReal = 0
    rw [h0p, h0n]; exact sub_self (0 : TINT_DEF_00015_NNExtReal).toReal
  have hνint_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νint (iocSub a b u v) = .finite (F_ac v - F_ac u) :=
    fun u v hu huv hv => by
      have hsp : Set.Icc a v = Set.Icc a u ∪ Set.Ioc u v := by
        ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]; constructor
        · rintro ⟨h1, h2⟩; rcases le_or_gt t u with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, le_trans h2 (le_of_lt huv)⟩; exact ⟨le_trans hu (le_of_lt h1), h2⟩
      have hd : Disjoint (Set.Icc a u) (Set.Ioc u v) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
      have hIau_m := (lebesgue1D_Icc_mem_and_vol hu).1
      have hIoc_m : Set.Ioc u v ∈ TINT_DEF_00022_lebesgueSigma1D.sets := by
        have heq : Set.Ioc u v = Set.Icc u v \ {u} := by
          ext t; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨le_of_lt h1, h2⟩, ne_of_gt h1⟩, fun ⟨⟨h1, h2⟩, hne⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
        rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.inter_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt huv)).1
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_singleton u).1)
      have haddp := TINT_PRO_00026_union_disjoint (μ := μp_ind) hIau_m hIoc_m hd
      have haddn := TINT_PRO_00026_union_disjoint (μ := μn_ind) hIau_m hIoc_m hd
      rw [← hsp] at haddp haddn
      have himg : Subtype.val '' iocSub a b u v = Set.Ioc u v := by
        ext t; simp only [Set.mem_image, iocSub, Set.mem_setOf_eq, Set.mem_Ioc]
        exact ⟨fun ⟨⟨_, _⟩, h, e⟩ => e ▸ h, fun h => ⟨⟨t, ⟨le_trans hu (le_of_lt h.1), le_trans h.2 hv⟩⟩, h, rfl⟩⟩
      have hfinp : ∀ {S : Set ℝ}, S ⊆ Set.Icc a b → μp_ind S < posInf := fun hS =>
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D gp gp).2.1 _ _ hS) hgp_fin
      have hfinn : ∀ {S : Set ℝ}, S ⊆ Set.Icc a b → μn_ind S < posInf := fun hS =>
        lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D gn gn).2.1 _ _ hS) hgn_fin
      obtain ⟨p0, _, hp0⟩ := (lt_posInf_iff_exists_finite _).mp (hfinp (Set.Icc_subset_Icc_right (le_trans (le_of_lt huv) hv)))
      obtain ⟨p2, _, hp2⟩ := (lt_posInf_iff_exists_finite _).mp (hfinp (show Set.Ioc u v ⊆ Set.Icc a b from fun _ ht => ⟨le_trans hu (le_of_lt ht.1), le_trans ht.2 hv⟩))
      obtain ⟨n0, _, hn0⟩ := (lt_posInf_iff_exists_finite _).mp (hfinn (Set.Icc_subset_Icc_right (le_trans (le_of_lt huv) hv)))
      obtain ⟨n2, _, hn2⟩ := (lt_posInf_iff_exists_finite _).mp (hfinn (show Set.Ioc u v ⊆ Set.Icc a b from fun _ ht => ⟨le_trans hu (le_of_lt ht.1), le_trans ht.2 hv⟩))
      have haddp_r : (μp_ind (Set.Icc a v)).toReal = p0 + p2 := by
        rw [haddp, hp0, hp2]; rfl
      have haddn_r : (μn_ind (Set.Icc a v)).toReal = n0 + n2 := by
        rw [haddn, hn0, hn2]; rfl
      have hsub_eq : ∀ {w : ℝ}, F_ac w = (μp_ind (Set.Icc a w)).toReal - (μn_ind (Set.Icc a w)).toReal := fun {w} => by
        unfold F_ac TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [extPosPart_mul_extInd (ofRealFun Fp) (Set.Icc a w),
            extNegPart_mul_extInd (ofRealFun Fp) (Set.Icc a w)]; rfl
      rw [hνint_eq_l1 _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩)), himg]
      have hioc_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Ioc u v) (ofRealFun Fp) = p2 - n2 := by
        unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [extPosPart_mul_extInd (ofRealFun Fp) (Set.Ioc u v),
            extNegPart_mul_extInd (ofRealFun Fp) (Set.Ioc u v)]
        change (μp_ind (Set.Ioc u v)).toReal - (μn_ind (Set.Ioc u v)).toReal = p2 - n2
        rw [hp2, hn2]; rfl
      rw [hioc_eq, hsub_eq (w := v), hsub_eq (w := u), haddp_r, haddn_r, hp0, hn0]
      exact congrArg TINT_DEF_00015_ExtReal.finite (by
        change p2 - n2 = p0 + p2 - (n0 + n2) - (p0 - n0); ring)
  have hνint_eq_Fac := signedStieltjesMeasure_eq_of_ioc hab hFac_bv hFac_rc νint hνint_fin hνint_a hνint_ioc
  have hνint_ac : TINT_DEF_00049_AbsContSigned νint (lebesgueIcc a b hab) := fun E hE hlam0 => by
    have h0p := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D gp gp).2.2.2
      (Subtype.val '' E) (borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab hE)) hlam0
    have h0n := (TINT_PRO_00032_mono_homog_null TINT_DEF_00022_lebesgueMeasure1D gn gn).2.2.2
      (Subtype.val '' E) (borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab hE)) hlam0
    dsimp [νint, signedOfPosFin]; change _ = TINT_DEF_00015_ExtReal.finite 0
    have h1 : μp E = 0 := h0p
    have h2 : μn E = 0 := h0n
    rw [h1, h2]; simp [zero_def]
  have hνFs_sing : TINT_DEF_00048_MutuallySingularSignedPos (signedStieltjesMeasure hab hFs_bv hFs_rc) (lebesgueIcc a b hab) :=
    signedStieltjes_singular_of_isSingularBV hab hFs_bv hFs_rc hFs_sing
  obtain ⟨hνFs_fin, hνFs_a, hνFs_ioc, _⟩ := signedStieltjesMeasure_spec hab hFs_bv hFs_rc
  obtain ⟨hνF_fin, hνF_a, hνF_ioc, _⟩ := signedStieltjesMeasure_spec hab hf hrc
  have hsum_eq_νF : ∀ E ∈ (borelSigmaIcc a b hab).sets,
      ∃ r1 r2 : ℝ, νint E = .finite r1 ∧ signedStieltjesMeasure hab hFs_bv hFs_rc E = .finite r2 ∧ νF E = .finite (r1 + r2) := by
    let hJ_s := TINT_PRO_00049_jordan_minimal_decomp hab hFs_bv
    let hrcT_s := varCum_rightContinuous hab hFs_bv hFs_rc
    let hP_s : IsStieltjesGenerator a b (TINT_DEF_00044_posVar a F_s) := ⟨hJ_s.2.1, fun x hx => by
      have heq : TINT_DEF_00044_posVar a F_s = fun t => (TINT_DEF_00044_varCum a F_s t + (F_s t - F_s a)) / 2 :=
        funext fun t => by unfold TINT_DEF_00044_posVar; ring
      rw [heq]; exact ((hrcT_s x hx).add ((hFs_rc x hx).sub_const (F_s a))).div_const 2⟩
    let hN_s : IsStieltjesGenerator a b (TINT_DEF_00044_negVar a F_s) := ⟨hJ_s.2.2.1, fun x hx => by
      have heq : TINT_DEF_00044_negVar a F_s = fun t => (TINT_DEF_00044_varCum a F_s t - (F_s t - F_s a)) / 2 :=
        funext fun t => by unfold TINT_DEF_00044_negVar; ring
      rw [heq]; exact ((hrcT_s x hx).sub ((hFs_rc x hx).sub_const (F_s a))).div_const 2⟩
    let νsum := signedOfPosFin (addMeasure μp (stieltjesMeasure hab hP_s))
      (addMeasure μn (stieltjesMeasure hab hN_s)) (add_lt_posInf hμn_fin (stieltjesMeasure_isFinite hab hN_s))
    have hsum_val : ∀ E ∈ (borelSigmaIcc a b hab).sets,
        ∃ r1 r2 : ℝ, νint E = .finite r1 ∧ signedStieltjesMeasure hab hFs_bv hFs_rc E = .finite r2 ∧ νsum E = .finite (r1 + r2) :=
      fun E hE => by
        obtain ⟨rp1, _, hrp1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μp hE) hμp_fin)
        obtain ⟨rn1, _, hrn1⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_le_of_lt (measure_le_univ_rn μn hE) hμn_fin)
        obtain ⟨rp2, _, hrp2⟩ := (lt_posInf_iff_exists_finite _).mp
          (lt_of_le_of_lt (measure_le_univ_rn (stieltjesMeasure hab hP_s) hE) (stieltjesMeasure_isFinite hab hP_s))
        obtain ⟨rn2, _, hrn2⟩ := (lt_posInf_iff_exists_finite _).mp
          (lt_of_le_of_lt (measure_le_univ_rn (stieltjesMeasure hab hN_s) hE) (stieltjesMeasure_isFinite hab hN_s))
        refine ⟨rp1 - rn1, rp2 - rn2, ?_, ?_, ?_⟩
        · dsimp [νint, signedOfPosFin]; rw [hrp1, hrn1]; rfl
        · dsimp [signedStieltjesMeasure, signedOfPosFin]; rw [hrp2, hrn2]; rfl
        · dsimp [νsum, signedOfPosFin, addMeasure]; rw [hrp1, hrn1, hrp2, hrn2]
          show TINT_DEF_00015_ExtReal.finite ((rp1 + rp2) - (rn1 + rn2)) = .finite ((rp1 - rn1) + (rp2 - rn2))
          congr 1; ring
    have hνsum_fin : TINT_DEF_00047_IsFiniteSigned νsum := fun E hE => by
      obtain ⟨r1, r2, _, _, hr⟩ := hsum_val E hE; exact ⟨r1 + r2, hr⟩
    have hνsum_a : νsum (leftAtom a b hab) = .finite 0 := by
      obtain ⟨r1, r2, h1, h2, h3⟩ := hsum_val _ (fun _ hM => hM (Or.inl (Or.inr rfl)))
      have : r1 = 0 := congrArg Chapter6.DominatedConvergence.extToReal (h1.symm.trans hνint_a)
      have : r2 = 0 := congrArg Chapter6.DominatedConvergence.extToReal (h2.symm.trans hνFs_a)
      rw [h3]; congr 1; linarith
    have hνsum_ioc : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → νsum (iocSub a b u v) = .finite (F v - F u) :=
      fun u v hu huv hv => by
        obtain ⟨r1, r2, h1, h2, h3⟩ := hsum_val _ (fun _ hM => hM (Or.inr ⟨u, v, hu, huv, hv, rfl⟩))
        have hr1 : r1 = F_ac v - F_ac u := congrArg Chapter6.DominatedConvergence.extToReal (h1.symm.trans (hνint_ioc u v hu huv hv))
        have hr2 : r2 = F_s v - F_s u := congrArg Chapter6.DominatedConvergence.extToReal (h2.symm.trans (hνFs_ioc u v hu huv hv))
        rw [h3]; congr 1; dsimp [F_s] at hr2; linarith
    have hνsum_eq := signedStieltjesMeasure_eq_of_ioc hab hf hrc νsum hνsum_fin hνsum_a hνsum_ioc
    intro E hE
    obtain ⟨r1, r2, h1, h2, h3⟩ := hsum_val E hE
    exact ⟨r1, r2, h1, h2, (hνsum_eq E hE).symm.trans h3⟩
  -- Aplicar `TINT_THM_00062` y unicidad
  obtain ⟨νa, νs, g, _, _, hνa_ac, hνs_sing, hgrn, hdec, hfin_part⟩ :=
    (TINT_THM_00062_radon_nikodym_signed_and_complex (lebesgueIcc a b hab)
      ⟨fun _ => Set.univ, fun _ => (borelSigmaIcc a b hab).univ_mem,
        by ext x; simp, fun _ => lebesgueIcc_isFinite a b hab⟩).1 νF
      (by
        refine ⟨fun _ => Set.univ, fun _ => (borelSigmaIcc a b hab).univ_mem,
          by ext x; simp, fun _ => hνF_fin Set.univ (borelSigmaIcc a b hab).univ_mem⟩)
  have hg_L1 : TINT_DEF_00028_L1Integrable (lebesgueIcc a b hab) g := (hfin_part hνF_fin).1
  have hνa_fin : TINT_DEF_00047_IsFiniteSigned νa := fun E hE => by
    obtain ⟨rp, _, hrp⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null (lebesgueIcc a b hab) (fun y => extPosPart (g y)) (fun y => extPosPart (g y))).2.1 E Set.univ (Set.subset_univ _))
        (by simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00024_nnIndicator] using hg_L1.2.1))
    obtain ⟨rn, _, hrn⟩ := (lt_posInf_iff_exists_finite _).mp
      (lt_of_le_of_lt ((TINT_PRO_00032_mono_homog_null (lebesgueIcc a b hab) (fun y => extNegPart (g y)) (fun y => extNegPart (g y))).2.1 E Set.univ (Set.subset_univ _))
        (by simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00024_nnIndicator] using hg_L1.2.2))
    rcases hgrn.2.2 E hE with ⟨hpi, _⟩ | ⟨r1, r2, _, _, h1, h2, hv⟩
    · rw [hrp] at hpi; cases hpi
    · exact ⟨r1 - r2, hv⟩
  have hνs_fin : TINT_DEF_00047_IsFiniteSigned νs := fun E hE => by
    rcases hdec E hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, r2, _, hr2, _⟩
    · obtain ⟨r, hr⟩ := hνF_fin E hE; rw [hr] at h2; cases h2
    · obtain ⟨r, hr⟩ := hνF_fin E hE; rw [hr] at h2; cases h2
    · exact ⟨r2, hr2⟩
  have hdec_fin : ∀ E ∈ (borelSigmaIcc a b hab).sets,
      ∃ r1 r2 : ℝ, νa E = .finite r1 ∧ νs E = .finite r2 ∧ νF E = .finite (r1 + r2) := fun E hE => by
    rcases hdec E hE with ⟨_, h2⟩ | ⟨_, h2⟩ | h
    · obtain ⟨r, hr⟩ := hνF_fin E hE; rw [hr] at h2; cases h2
    · obtain ⟨r, hr⟩ := hνF_fin E hE; rw [hr] at h2; cases h2
    · exact h
  have huniq_rn := rn_decomp_unique_fin (lebesgueIcc a b hab) νF νa νs νint
    (signedStieltjesMeasure hab hFs_bv hFs_rc)
    hνa_fin hνs_fin hνint_fin hνFs_fin hνa_ac hνs_sing hνint_ac hνFs_sing hdec_fin hsum_eq_νF
  have hνa_eq_int : ∀ E ∈ (borelSigmaIcc a b hab).sets, νa E = νint E := fun E hE => (huniq_rn E hE).1
  have hνs_eq_Fs : ∀ E ∈ (borelSigmaIcc a b hab).sets, νs E = signedStieltjesMeasure hab hFs_bv hFs_rc E :=
    fun E hE => (huniq_rn E hE).2
  -- `g = .finite (Fp y.1)` `λ₁|_{[a, b]}`-c.t.p.
  have hg_ae_Fp : TINT_DEF_00027_AlmostEverywhere (lebesgueIcc a b hab) (fun y => g y = .finite (Fp y.1)) := by
    let gpos : Set.Icc a b → TINT_DEF_00015_NNExtReal := fun y => extPosPart (g y)
    let gneg : Set.Icc a b → TINT_DEF_00015_NNExtReal := fun y => extNegPart (g y)
    have hgpos_m := (TINT_PRO_00030_algebra (borelSigmaIcc a b hab) hgrn.1 hgrn.1).2.2.2.2.1
    have hgneg_m := (TINT_PRO_00030_algebra (borelSigmaIcc a b hab) hgrn.1 hgrn.1).2.2.2.2.2.1
    let gR : ℝ → TINT_DEF_00015_ExtReal := fun x => if hx : x ∈ Set.Icc a b then g ⟨x, hx⟩ else .finite 0
    have hgR_m : TINT_DEF_00023_ExtMeasurable TINT_DEF_00022_lebesgueSigma1D gR := fun r => by
      have hS : Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < g y } ∈
          TINT_DEF_00022_lebesgueSigma1D.sets :=
        borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (hgrn.1 r))
      by_cases hr : r < 0
      · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < gR x } =
            (Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < g y }) ∪ (Set.Icc a b)ᶜ := by
          ext x; by_cases hx : x ∈ Set.Icc a b
          · simp only [gR, dif_pos hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
            exact ⟨fun h => Or.inl ⟨⟨x, hx⟩, h, rfl⟩,
              fun h => h.elim (fun ⟨⟨_, _⟩, hy, e⟩ => by cases e; exact hy) (fun hc => (hc hx).elim)⟩
          · simp only [gR, dif_neg hx, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]
            exact ⟨fun _ => Or.inr hx, fun _ => hr⟩
        rw [heq]; exact TINT_DEF_00022_lebesgueSigma1D.union_mem hS
          (TINT_DEF_00022_lebesgueSigma1D.compl_mem (lebesgue1D_Icc_mem_and_vol (le_of_lt hab)).1)
      · have heq : { x : ℝ | TINT_DEF_00015_ExtReal.finite r < gR x } =
            Subtype.val '' { y : Set.Icc a b | TINT_DEF_00015_ExtReal.finite r < g y } := by
          ext x; by_cases hx : x ∈ Set.Icc a b
          · simp only [gR, dif_pos hx, Set.mem_setOf_eq, Set.mem_image]
            exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨_, _⟩, hy, e⟩ => by cases e; exact hy⟩
          · simp only [gR, dif_neg hx, Set.mem_setOf_eq, Set.mem_image]
            exact ⟨fun h => (hr h).elim, fun ⟨⟨_, hy⟩, _, e⟩ => (hx (e ▸ hy)).elim⟩
        rw [heq]; exact hS
    have hgR_pos : (fun x => extPosPart (gR x)) = liftIccNN gpos := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · dsimp [gR, gpos, liftIccNN]; rw [dif_pos hx, dif_pos hx]
      · dsimp [gR, gpos, liftIccNN]; rw [dif_neg hx, dif_neg hx]; exact ofReal_zero_rn
    have hgR_neg : (fun x => extNegPart (gR x)) = liftIccNN gneg := funext fun x => by
      by_cases hx : x ∈ Set.Icc a b
      · dsimp [gR, gneg, liftIccNN]; rw [dif_pos hx, dif_pos hx]
      · dsimp [gR, gneg, liftIccNN]; rw [dif_neg hx, dif_neg hx]; dsimp [extNegPart]; rw [neg_zero]; exact ofReal_zero_rn
    have hgR_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (gR x) (extIndicator (Set.Icc a b) x)) := by
      have heq : (fun x => TINT_CNV_00002_mulMeasure (gR x) (extIndicator (Set.Icc a b) x)) = gR :=
        funext fun x => by
          by_cases hx : x ∈ Set.Icc a b
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            cases gR x <;> simp [mul_one]
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial]
            dsimp [gR]; rw [dif_neg hx]; simp
      rw [heq]; refine ⟨hgR_m, ?_, ?_⟩
      · rw [hgR_pos]
        have h1 := nnIntegralOn_liftIccNN hab hgpos_m (borelSigmaIcc a b hab).univ_mem
        rw [hIcc_u] at h1
        have h2 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (liftIccNN gpos) =
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (liftIccNN gpos) := by
          unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x
          by_cases hx : x ∈ Set.Icc a b <;> simp [liftIccNN, TINT_DEF_00024_nnIndicator, hx]
        rw [h2, h1]; simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00024_nnIndicator] using hg_L1.2.1
      · rw [hgR_neg]
        have h1 := nnIntegralOn_liftIccNN hab hgneg_m (borelSigmaIcc a b hab).univ_mem
        rw [hIcc_u] at h1
        have h2 : TINT_DEF_00026_nnIntegral TINT_DEF_00022_lebesgueMeasure1D (liftIccNN gneg) =
            TINT_DEF_00026_nnIntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a b) (liftIccNN gneg) := by
          unfold TINT_DEF_00026_nnIntegralOn; congr 1; funext x
          by_cases hx : x ∈ Set.Icc a b <;> simp [liftIccNN, TINT_DEF_00024_nnIndicator, hx]
        rw [h2, h1]; simpa [TINT_DEF_00026_nnIntegralOn, TINT_DEF_00024_nnIndicator] using hg_L1.2.2
    have hFac_eq_gR : ∀ x ∈ Set.Icc a b,
        F_ac x = F_ac a + TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) gR := fun x hx => by
      rw [hFac_a, zero_add]
      have hIm : { y : Set.Icc a b | y.1 ≤ x } ∈ (borelSigmaIcc a b hab).sets := by
        change Subtype.val ⁻¹' Set.Iic x ∈ (borelSigmaIcc a b hab).sets
        exact borelR_preimage_mem_borelIcc hab (by
          have ho : IsOpen (Set.Iic x)ᶜ := isClosed_Iic.isOpen_compl
          simpa [compl_compl] using TINT_DEF_00019_borelSigmaR.compl_mem (fun _ hM => hM ho))
      have himg : Subtype.val '' { y : Set.Icc a b | y.1 ≤ x } = Set.Icc a x := by
        ext t; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, ha', _⟩, h1, e⟩ => e ▸ ⟨ha', h1⟩, fun ⟨h1, h2⟩ => ⟨⟨t, ⟨h1, le_trans h2 hx.2⟩⟩, h2, rfl⟩⟩
      have hp1 := nnIntegralOn_liftIccNN hab hgpos_m hIm
      have hn1 := nnIntegralOn_liftIccNN hab hgneg_m hIm
      rw [himg] at hp1 hn1
      have hl1_eq : TINT_DEF_00028_l1IntegralOn TINT_DEF_00022_lebesgueMeasure1D (Set.Icc a x) gR =
          (TINT_DEF_00026_nnIntegralOn (lebesgueIcc a b hab) { y : Set.Icc a b | y.1 ≤ x } gpos).toReal -
          (TINT_DEF_00026_nnIntegralOn (lebesgueIcc a b hab) { y : Set.Icc a b | y.1 ≤ x } gneg).toReal := by
        unfold TINT_DEF_00028_l1IntegralOn TINT_DEF_00028_l1Integral
        rw [extPosPart_mul_extInd gR (Set.Icc a x), extNegPart_mul_extInd gR (Set.Icc a x)]
        simp_rw [congrFun hgR_pos, congrFun hgR_neg]
        change (TINT_DEF_00026_nnIntegralOn _ _ _).toReal - (TINT_DEF_00026_nnIntegralOn _ _ _).toReal = _
        rw [hp1, hn1]
      rw [hl1_eq]
      have hν_left := hνa_eq_int { y : Set.Icc a b | y.1 ≤ x } hIm
      rw [hνint_eq_l1 _ hIm, himg] at hν_left
      rcases hgrn.2.2 { y : Set.Icc a b | y.1 ≤ x } hIm with ⟨_, hv⟩ | ⟨rp, rn, _, _, h1, h2, hv⟩
      · rw [hv] at hν_left; cases hν_left
      · have hre := congrArg Chapter6.DominatedConvergence.extToReal (hv.symm.trans hν_left)
        rw [h1, h2]; exact hre.symm
    have hd_gR := (TINT_THM_00056_lebesgue_ftc hab F_ac).1.2.1 gR hgR_L1I hFac_eq_gR
    have hFp_L1I : TINT_DEF_00028_L1Integrable TINT_DEF_00022_lebesgueMeasure1D
        (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc a b) x)) := by
      have heq : (fun x => TINT_CNV_00002_mulMeasure (ofRealFun Fp x) (extIndicator (Set.Icc a b) x)) = ofRealFun Fp :=
        funext fun x => by
          by_cases hx : x ∈ Set.Icc a b
          · simp only [extIndicator, TINT_DEF_00024_indicator, if_pos hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, ofRealFun]
            simp
          · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
            simp only [extIndicator, TINT_DEF_00024_indicator, if_neg hx, TINT_CNV_00002_mulMeasure, TINT_DEF_00015_mulPartial, ofRealFun]
            dsimp [Fp]; rw [if_neg hnot]; simp
      rw [heq]; refine ⟨h54.2.2.1, ?_, ?_⟩
      · have : (fun x => extPosPart (ofRealFun Fp x)) = fun x => gp x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x :=
          funext fun x => by
            by_cases hx : x ∈ Set.Icc a b
            · simp only [gp, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
            · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
              simp only [gp, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
              dsimp [extPosPart, ofRealFun, Fp]; rw [if_neg hnot]; exact ofReal_zero_rn
        rw [this]; exact hgp_fin
      · have : (fun x => extNegPart (ofRealFun Fp x)) = fun x => gn x * TINT_DEF_00024_nnIndicator (Set.Icc a b) x :=
          funext fun x => by
            by_cases hx : x ∈ Set.Icc a b
            · simp only [gn, TINT_DEF_00024_nnIndicator, if_pos hx, mul_one]
            · have hnot : x ∉ Set.Icc a b \ { x ∈ Set.Icc a b | ¬ ∃ L, HasDerivAt F L x } := fun h => hx h.1
              simp only [gn, TINT_DEF_00024_nnIndicator, if_neg hx, mul_zero]
              dsimp [extNegPart, ofRealFun, Fp]; rw [if_neg hnot, neg_zero]; exact ofReal_zero_rn
        rw [this]; exact hgn_fin
    have hd_Fp := (TINT_THM_00056_lebesgue_ftc hab F_ac).1.2.1 (ofRealFun Fp) hFp_L1I (fun x _ => by rw [hFac_a, zero_add])
    obtain ⟨Z1, hZ1m, hZ10, hZ1c⟩ := hd_gR
    obtain ⟨Z2, hZ2m, hZ20, hZ2c⟩ := hd_Fp
    obtain ⟨Zfp, hZfpm, hZfp0, hZfpc⟩ := (TINT_PRO_00032_zero_and_finite_ae (lebesgueIcc a b hab) hgpos_m).2 hg_L1.2.1
    obtain ⟨Zfn, hZfnm, hZfn0, hZfnc⟩ := (TINT_PRO_00032_zero_and_finite_ae (lebesgueIcc a b hab) hgneg_m).2 hg_L1.2.2
    obtain ⟨G1, hG1m, hZ1G, hG10⟩ := exists_borel_null_superset hZ10
    obtain ⟨G2, hG2m, hZ2G, hG20⟩ := exists_borel_null_superset hZ20
    let N : Set (Set.Icc a b) := (Zfp ∪ Zfn) ∪ (Subtype.val ⁻¹' (G1 ∪ G2))
    have hNm : N ∈ (borelSigmaIcc a b hab).sets :=
      (borelSigmaIcc a b hab).union_mem ((borelSigmaIcc a b hab).union_mem hZfpm hZfnm)
        (borelR_preimage_mem_borelIcc hab (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m))
    have hN0 : lebesgueIcc a b hab N = 0 := by
      have h12 : lebesgueIcc a b hab (Zfp ∪ Zfn) = 0 := by
        have hle := measure_union_le_rn (lebesgueIcc a b hab) hZfpm hZfnm
        rw [hZfp0, hZfn0, add_zero] at hle; exact le_antisymm hle (zero_le _)
      have hG12 : TINT_DEF_00022_lebesgueMeasure1D (G1 ∪ G2) = 0 := by
        have hle := measure_union_le_rn TINT_DEF_00022_lebesgueMeasure1D
          (borelR_subset_lebesgue1D hG1m) (borelR_subset_lebesgue1D hG2m)
        rw [hG10, hG20, add_zero] at hle; exact le_antisymm hle (zero_le _)
      have hpre0 : lebesgueIcc a b hab (Subtype.val ⁻¹' (G1 ∪ G2)) = 0 := by
        change TINT_DEF_00022_lebesgueMeasure1D (Subtype.val '' (Subtype.val ⁻¹' (G1 ∪ G2))) = 0
        exact le_antisymm (le_trans (measure_mono_rn TINT_DEF_00022_lebesgueMeasure1D
          (borelR_subset_lebesgue1D (borelIcc_image_mem_borelR hab (borelR_preimage_mem_borelIcc hab (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m))))
          (borelR_subset_lebesgue1D (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m))
          (Set.image_preimage_subset _ _)) (le_of_eq hG12)) (zero_le _)
      have hle := measure_union_le_rn (lebesgueIcc a b hab) ((borelSigmaIcc a b hab).union_mem hZfpm hZfnm)
        (borelR_preimage_mem_borelIcc hab (TINT_DEF_00019_borelSigmaR.union_mem hG1m hG2m))
      rw [h12, hpre0, add_zero] at hle; exact le_antisymm hle (zero_le _)
    refine ⟨N, hNm, hN0, fun ⟨x, hxI⟩ hxN => ?_⟩
    have hfin_p := hZfpc ⟨x, hxI⟩ (fun hm => hxN (Or.inl (Or.inl hm)))
    have hfin_n := hZfnc ⟨x, hxI⟩ (fun hm => hxN (Or.inl (Or.inr hm)))
    have hd1 := hZ1c x (fun hm => hxN (Or.inr (Or.inl (hZ1G hm)))) hxI
    have hd2 := hZ2c x (fun hm => hxN (Or.inr (Or.inr (hZ2G hm)))) hxI
    have hre : extToReal (gR x) = Fp x := hd1.unique hd2
    have hre' : extToReal (g ⟨x, hxI⟩) = Fp x := by
      dsimp [gR] at hre; rwa [dif_pos hxI] at hre
    cases hgv : g ⟨x, hxI⟩ with
    | posInf =>
      have : extPosPart (g ⟨x, hxI⟩) = posInf := by rw [hgv]; rfl
      exact False.elim (not_lt_of_ge (le_of_eq this.symm) hfin_p)
    | negInf =>
      have : extNegPart (g ⟨x, hxI⟩) = posInf := by rw [hgv]; rfl
      exact False.elim (not_lt_of_ge (le_of_eq this.symm) hfin_n)
    | finite r =>
      have hr : r = Fp x := by
        rw [hgv] at hre'; exact hre'
      change g ⟨x, hxI⟩ = .finite (Fp x)
      rw [hgv, hr]
  -- Ahora Parte (2b) bidireccional
  have h2b : TINT_DEF_00046_IsSingularBV a b F ↔
      TINT_DEF_00048_MutuallySingularSignedPos νF (lebesgueIcc a b hab) := by
    constructor
    · exact signedStieltjes_singular_of_isSingularBV hab hf hrc
    · intro hνF_sing
      let νzero : TINT_DEF_00047_SignedMeasure (borelSigmaIcc a b hab) :=
        { toFun := fun _ => .finite 0
          empty := rfl
          no_negInf := fun _ _ h => by cases h
          sigma_add := fun _ _ _ =>
            ⟨fun r hr => ⟨fun _ => 0, fun _ => rfl, by simp,
              by
                have hr0 : r = 0 := by cases hr; rfl
                subst hr0
                exact hasSum_zero⟩,
             fun h => by cases h⟩ }
      have hzero_fin : TINT_DEF_00047_IsFiniteSigned νzero := fun _ _ => ⟨0, rfl⟩
      have hzero_ac : TINT_DEF_00049_AbsContSigned νzero (lebesgueIcc a b hab) := fun _ _ _ => rfl
      have htriv_dec : ∀ E ∈ (borelSigmaIcc a b hab).sets,
          ∃ r1 r2 : ℝ, νzero E = .finite r1 ∧ νF E = .finite r2 ∧ νF E = .finite (r1 + r2) :=
        fun E hE => by obtain ⟨r, hr⟩ := hνF_fin E hE; exact ⟨0, r, rfl, hr, by rw [zero_add, hr]⟩
      have huniq0 := rn_decomp_unique_fin (lebesgueIcc a b hab) νF νzero νF νint
        (signedStieltjesMeasure hab hFs_bv hFs_rc)
        hzero_fin hνF_fin hνint_fin hνFs_fin hzero_ac hνF_sing hνint_ac hνFs_sing htriv_dec hsum_eq_νF
      have hFac_zero : ∀ x ∈ Set.Icc a b, F_ac x = 0 := fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact hFac_a
        · have h0 := (huniq0 (iocSub a b a x) (fun _ hM => hM (Or.inr ⟨a, x, le_rfl, hax, hx.2, rfl⟩))).1
          rw [hνint_ioc a x le_rfl hax hx.2, hFac_a, sub_zero] at h0
          exact (congrArg Chapter6.DominatedConvergence.extToReal h0).symm
      obtain ⟨Zs, hZsm, hZs0, hZsc⟩ := hFs_sing
      have hpair := pair_null_1d a b
      refine ⟨Zs ∪ {a, b}, TINT_DEF_00022_lebesgueSigma1D.union_mem hZsm hpair.1, ?_, fun x hx hxI => ?_⟩
      · have hle := measure_union_le_rn TINT_DEF_00022_lebesgueMeasure1D hZsm hpair.1
        rw [hZs0, hpair.2, add_zero] at hle; exact le_antisymm hle (zero_le _)
      · have hxO : x ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hxI.1 (fun e => hx (Or.inr (Or.inl e.symm))),
           lt_of_le_of_ne hxI.2 (fun e => hx (Or.inr (Or.inr e)))⟩
        have hd := (hasDerivAt_const x (F a)).add (hZsc x (fun hm => hx (Or.inl hm)) hxI)
        rw [add_zero] at hd
        have hev : F =ᶠ[nhds x] fun t => F a + F_s t :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxO) fun t ht => by
            have htI : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
            dsimp [F_s]; rw [hFac_zero t htI]; ring
        exact hd.congr_of_eventuallyEq hev
  exact ⟨h2b, hFac_bv, hFac_rc, hFs_bv, hFs_rc, νa, νs, g,
    hFac_a, hFs_a, hFs_sing, hνa_fin, hνs_fin, hνa_ac, hνs_sing, hgrn, hg_L1,
    fun E hE => (hνa_eq_int E hE).trans (hνint_eq_Fac E hE),
    hνs_eq_Fs, hdec_fin,
    fun E hE => (hνa_eq_int E hE).trans (hνint_eq_l1 E hE),
    hg_ae_Fp,
    fun νa' νs' h1 h2 h3 h4 h5 E hE =>
      rn_decomp_unique_fin (lebesgueIcc a b hab) νF νa' νs' νa νs h1 h2 hνa_fin hνs_fin h3 h4 hνa_ac hνs_sing h5 hdec_fin E hE⟩

end TratadoIntegracion.Chapter11.LebesgueStieltjesBridge
