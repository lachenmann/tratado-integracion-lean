import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter5.LebesgueMeasure
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import TratadoIntegracion.Chapter16.RadonMeasures
import TratadoIntegracion.Chapter16.RieszMarkovKakutani
import TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef
import TratadoIntegracion.Chapter17.HaarUniquenessModular

/-!
# Capítulo 17, Secciones 17.6.3–17.7 — Modelos canónicos unimodulares, contraejemplo no unimodular
  `Aff⁺(ℝ)` y convolución de funciones continuas de soporte compacto

Certificación en nivel `lean-structural` sobre `ℝ` de los tres resultados de §§17.6.3–17.7 de
`TINT-C17 v1.0.0` (cero `BPI` y cero `AC` pleno; cero imports directos ni transitivos de módulos
con elección plena ni de existencia vía filtros maximales):

- `TINT-EXA-00009` (`AC_omega`, §17.6.3): Medidas de Haar bi-invariantes explícitas en los cuatro
  modelos canónicos unimodulares `(ℝⁿ, +)`, `((0, +∞), ·)` con `dx / x`, `(ℝ \ {0}, ·)` con
  `dx / |x|` y el círculo `(𝕋, ⊕)` con `λ₁|_{[0, 1)}` de masa total `1`.
- `TINT-CEX-00040` (`DC`, §17.6.4): El grupo afín `Aff⁺(ℝ) = (0, +∞) × ℝ` es LCH segundo-numerable
  no unimodular, con medida de Haar izquierda `a⁻² dλ₂`, medida de Haar derecha `a⁻¹ dλ₂`, función
  modular `Δ(a, b) = a⁻¹` e imposibilidad de que `μ_R` sea múltiplo constante de `μ_L`.
- `TINT-PRO-00079` (`DC`, §17.7): Convolución `(f * g)(x) = ∫ f(y) g(y⁻¹ x) dμ(y)` en `C_c(G)`:
  pertenencia a `C_c(G)` con `supp(f * g) ⊆ supp(f) · supp(g)`, bilinealidad, desigualdad `L¹`,
  asociatividad y conmutatividad en grupos abelianos.
-/

namespace TratadoIntegracion.Chapter17.HaarExamplesConvolution

open TratadoIntegracion.Chapter3.MultipleRiemann
open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter5.LebesgueMeasure
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.MonotoneFatou
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn
open TratadoIntegracion.Chapter16.RadonMeasures
open TratadoIntegracion.Chapter16.RieszMarkovKakutani
open TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef
open TratadoIntegracion.Chapter17.HaarUniquenessModular

/-! ### Auxiliares sobre subespacios abiertos de espacios LCH y escalamiento elemental de `λ_n` -/

/-- Topología de subespacio sobre `Subtype P` inducida por `T`. -/
def openSubspaceTop {X : Type*} (T : TINT_DEF_00060_TopSpace X) (P : X → Prop) :
    TINT_DEF_00060_TopSpace (Subtype P) where
  IsOpen U := ∃ O : Set X, T.IsOpen O ∧ U = Subtype.val ⁻¹' O
  isOpen_empty := ⟨∅, T.isOpen_empty, rfl⟩
  isOpen_univ := ⟨Set.univ, T.isOpen_univ, rfl⟩
  isOpen_inter := by
    rintro U V ⟨O₁, hO₁, rfl⟩ ⟨O₂, hO₂, rfl⟩
    exact ⟨O₁ ∩ O₂, T.isOpen_inter hO₁ hO₂, rfl⟩
  isOpen_sUnion := by
    classical
    intro 𝒰 h𝒰
    let pick : Set (Subtype P) → Set X := fun U =>
      if h : ∃ O : Set X, T.IsOpen O ∧ U = Subtype.val ⁻¹' O then h.choose else ∅
    refine ⟨⋃ U ∈ 𝒰, pick U, isOpen_iUnion T fun U => isOpen_iUnion T fun hU => by
      have h := h𝒰 U hU; dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec.1, ?_⟩
    ext x; simp only [Set.mem_sUnion, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨U, hU, hxU⟩
      have h := h𝒰 U hU
      refine ⟨U, hU, ?_⟩
      dsimp only [pick]; rw [dif_pos h]
      have hx' : x ∈ Subtype.val ⁻¹' h.choose := h.choose_spec.2 ▸ hxU
      exact hx'
    · rintro ⟨U, hU, hx⟩
      have h := h𝒰 U hU
      dsimp only [pick] at hx; rw [dif_pos h] at hx
      exact ⟨U, hU, h.choose_spec.2.symm ▸ hx⟩

lemma openSubspaceTop_val_cont {X : Type*} (T : TINT_DEF_00060_TopSpace X) (P : X → Prop) :
    TINT_DEF_00063_IsContinuousMap (openSubspaceTop T P) T Subtype.val :=
  fun O hO => ⟨O, hO, rfl⟩

lemma openSubspaceTop_isOpen_image {X : Type*} (T : TINT_DEF_00060_TopSpace X) {P : X → Prop}
    (hPo : T.IsOpen { x | P x }) {U : Set (Subtype P)}
    (hU : (openSubspaceTop T P).IsOpen U) : T.IsOpen (Subtype.val '' U) := by
  obtain ⟨O, hOo, rfl⟩ := hU
  have hEq : Subtype.val '' (Subtype.val ⁻¹' O : Set (Subtype P)) = O ∩ { x | P x } := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hyO, rfl⟩; exact ⟨hyO, y.2⟩
    · rintro ⟨hxO, hxP⟩; exact ⟨⟨x, hxP⟩, hxO, rfl⟩
  rw [hEq]; exact T.isOpen_inter hOo hPo

lemma openSubspaceTop_isLCH {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (hLCH : TINT_DEF_00060_IsLCH T) {P : X → Prop} (hPo : T.IsOpen { x | P x }) :
    TINT_DEF_00060_IsLCH (openSubspaceTop T P) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := hLCH.1 x.1 y.1 hne
    refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, ⟨U, hUo, rfl⟩, ⟨V, hVo, rfl⟩, hxU, hyV, ?_⟩
    exact Set.disjoint_left.mpr fun z hzU hzV => Set.disjoint_left.mp hdisj hzU hzV
  · intro x
    obtain ⟨V, hVpre, hxV, hclVP⟩ := TINT_PRO_00070_precompact_between T hLCH
      (isCompact_singleton T x.1) hPo (Set.singleton_subset_iff.mpr x.2)
    let U : Set (Subtype P) := Subtype.val ⁻¹' V
    refine ⟨U, hxV rfl, ⟨V, hVpre.1, rfl⟩, ?_⟩
    -- `cl_sub(U) ⊆ Subtype.val ⁻¹' cl_T(V)`, que es compacto en `Subtype P`
    let K : Set (Subtype P) := Subtype.val ⁻¹' TINT_DEF_00060_closure T V
    have hKclosed : TINT_DEF_00060_IsClosed (openSubspaceTop T P) K :=
      ⟨(TINT_DEF_00060_closure T V)ᶜ, isClosed_closure T V, rfl⟩
    have hcl_sub : TINT_DEF_00060_closure (openSubspaceTop T P) U ⊆ K :=
      closure_minimal (openSubspaceTop T P)
        (fun z hz => Chapter16.LCHTopologyUrysohn.subset_closure T V hz) hKclosed
    have hKc : TINT_DEF_00060_IsCompact (openSubspaceTop T P) K := by
      classical
      intro 𝒰 h𝒰 hcov
      let 𝒱 : Set (Set X) := { W | ∃ U' ∈ 𝒰, W = Subtype.val '' U' }
      have h𝒱o : ∀ W ∈ 𝒱, T.IsOpen W := by
        rintro W ⟨U', hU', rfl⟩; exact openSubspaceTop_isOpen_image T hPo (h𝒰 U' hU')
      have hcovT : TINT_DEF_00060_closure T V ⊆ ⋃₀ 𝒱 := by
        intro z hz
        have hzP : P z := hclVP hz
        obtain ⟨U', hU', hzU'⟩ := hcov (show (⟨z, hzP⟩ : Subtype P) ∈ K from hz)
        exact ⟨Subtype.val '' U', ⟨U', hU', rfl⟩, ⟨⟨z, hzP⟩, hzU', rfl⟩⟩
      obtain ⟨ℱ, hℱsub, hKfin⟩ := hVpre.2 𝒱 h𝒱o hcovT
      let pick : Set X → Set (Subtype P) := fun W =>
        if h : ∃ U' ∈ 𝒰, W = Subtype.val '' U' then h.choose else ∅
      refine ⟨ℱ.image pick, ?_, ?_⟩
      · intro U' hU'
        obtain ⟨W, hWℱ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU')
        have h : ∃ U' ∈ 𝒰, W = Subtype.val '' U' := hℱsub W hWℱ
        dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec.1
      · intro z hzK
        obtain ⟨W, hWℱ, hzW⟩ := Set.mem_iUnion₂.mp (hKfin hzK)
        have h : ∃ U' ∈ 𝒰, W = Subtype.val '' U' := hℱsub W hWℱ
        refine Set.mem_iUnion₂.mpr ⟨pick W, Finset.mem_image_of_mem pick hWℱ, ?_⟩
        dsimp only [pick]; rw [dif_pos h]
        rw [h.choose_spec.2] at hzW
        obtain ⟨y, hy, hyz⟩ := hzW
        exact (Subtype.ext hyz) ▸ hy
    exact (TINT_PRO_00070_compact_closed_and_extrema (openSubspaceTop T P)).2.1
      hKc (isClosed_closure (openSubspaceTop T P) _) hcl_sub

lemma openSubspaceTop_isSecondCountable {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    (h2nd : TINT_DEF_00060_IsSecondCountable T) (P : X → Prop) :
    TINT_DEF_00060_IsSecondCountable (openSubspaceTop T P) := by
  obtain ⟨B, hBo, hBbase⟩ := h2nd
  refine ⟨fun k => Subtype.val ⁻¹' B k, fun k => ⟨B k, hBo k, rfl⟩, ?_⟩
  rintro U ⟨O, hOo, rfl⟩ x hxO
  obtain ⟨k, hxk, hBkO⟩ := hBbase O hOo x.1 hxO
  exact ⟨k, hxk, fun y hy => hBkO hy⟩

lemma openSubspaceTop_borel_image {X : Type*} (T : TINT_DEF_00060_TopSpace X) {P : X → Prop}
    (hPo : T.IsOpen { x | P x }) {E : Set (Subtype P)}
    (hE : E ∈ (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).sets) :
    Subtype.val '' E ∈ (TINT_DEF_00061_borelSigmaTop T).sets := by
  let M : TINT_DEF_00017_SigmaAlgebra (Subtype P) := {
    sets := { A : Set (Subtype P) | Subtype.val '' A ∈ (TINT_DEF_00061_borelSigmaTop T).sets }
    univ_mem := by
      have hEq : Subtype.val '' (Set.univ : Set (Subtype P)) = { x | P x } := by
        ext x; exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
      show Subtype.val '' Set.univ ∈ (TINT_DEF_00061_borelSigmaTop T).sets
      rw [hEq]
      exact isOpen_mem_borelSigmaTop T hPo
    compl_mem := by
      intro A hA
      have hEq : Subtype.val '' Aᶜ = { x | P x } \ (Subtype.val '' A) := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨y, hyA, rfl⟩; exact ⟨y.2, fun ⟨z, hzA, hzy⟩ => hyA (Subtype.ext hzy ▸ hzA)⟩
        · rintro ⟨hxP, hxnot⟩; exact ⟨⟨x, hxP⟩, fun h => hxnot ⟨⟨x, hxP⟩, h, rfl⟩, rfl⟩
      show Subtype.val '' Aᶜ ∈ (TINT_DEF_00061_borelSigmaTop T).sets
      rw [hEq]
      exact (TINT_DEF_00061_borelSigmaTop T).sdiff_mem (isOpen_mem_borelSigmaTop T hPo) hA
    iUnion_mem := by
      intro A hA
      show Subtype.val '' (⋃ n, A n) ∈ (TINT_DEF_00061_borelSigmaTop T).sets
      rw [Set.image_iUnion]
      exact (TINT_DEF_00061_borelSigmaTop T).iUnion_mem _ hA
  }
  exact hE M fun U hUo => isOpen_mem_borelSigmaTop T (openSubspaceTop_isOpen_image T hPo hUo)

lemma openSubspaceTop_borel_preimage {X : Type*} (T : TINT_DEF_00060_TopSpace X) (P : X → Prop)
    {E : Set X} (hE : E ∈ (TINT_DEF_00061_borelSigmaTop T).sets) :
    Subtype.val ⁻¹' E ∈ (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).sets := by
  let M : TINT_DEF_00017_SigmaAlgebra X := {
    sets := { A : Set X | Subtype.val ⁻¹' A ∈ (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).sets }
    univ_mem := (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).univ_mem
    compl_mem := fun hA => (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).compl_mem hA
    iUnion_mem := fun A hA => by
      show Subtype.val ⁻¹' (⋃ n, A n) ∈ (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).sets
      rw [Set.preimage_iUnion]
      exact (TINT_DEF_00061_borelSigmaTop (openSubspaceTop T P)).iUnion_mem _ hA
  }
  exact hE M fun O hOo => isOpen_mem_borelSigmaTop (openSubspaceTop T P) ⟨O, hOo, rfl⟩

/-- Auxiliar: escalamiento 1D `x ↦ a x` (`a ≠ 0`) de la medida exterior `λ₁*` en `ZF + AC_omega`. -/
lemma lebesgueOuterVal_scale1D (a : ℝ) (ha : a ≠ 0) (E : Set (Fin 1 → ℝ)) :
    TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 1 → ℝ => (fun _ : Fin 1 => a * x 0)) '' E) =
      ofReal |a| * TINT_DEF_00022_lebesgueOuterVal E := by
  have hle : ∀ (c : ℝ) (hc : c ≠ 0) (A : Set (Fin 1 → ℝ)),
      TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 1 → ℝ => (fun _ : Fin 1 => c * x 0)) '' A) ≤
        ofReal |c| * TINT_DEF_00022_lebesgueOuterVal A := by
    intro c hc A
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hmul_sum : ∀ (N : ℕ) (s : ℕ → TINT_DEF_00015_NNExtReal),
        ofReal |c| * (∑ n ∈ Finset.range (N + 1), s n) =
          ∑ n ∈ Finset.range (N + 1), ofReal |c| * s n := by
      intro N s
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), mul_add, ih]
    have hser_mul : ∀ s : ℕ → TINT_DEF_00015_NNExtReal,
        TINT_DEF_00016_extSeries (fun k => ofReal |c| * s k) =
          ofReal |c| * TINT_DEF_00016_extSeries s := by
      intro s
      unfold TINT_DEF_00016_extSeries
      rw [← nnSup_mul_pos hc_pos]
      congr 1; ext v; simp only [Set.mem_range]
      constructor
      · rintro ⟨N, rfl⟩; exact ⟨TINT_DEF_00016_partialSum s N, ⟨N, rfl⟩, (hmul_sum N s).symm⟩
      · rintro ⟨_, ⟨N, rfl⟩, rfl⟩; exact ⟨N, (hmul_sum N s).symm⟩
    have hstep : ofReal |c|⁻¹ *
        TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 1 → ℝ => (fun _ : Fin 1 => c * x 0)) '' A) ≤
        TINT_DEF_00022_lebesgueOuterVal A := by
      refine le_nnInf ?_
      rintro _ ⟨U, hcov, rfl⟩
      let scaleOpt : Option (TINT_DEF_00008_Rect 1) → Option (TINT_DEF_00008_Rect 1)
        | none => none
        | some R =>
          if hcp : 0 < c then
            some { lower := fun _ => c * R.lower 0
                   upper := fun _ => c * R.upper 0
                   lt := fun _ => mul_lt_mul_of_pos_left (R.lt 0) hcp }
          else
            some { lower := fun _ => c * R.upper 0
                   upper := fun _ => c * R.lower 0
                   lt := fun _ => mul_lt_mul_of_neg_left (R.lt 0) (lt_of_le_of_ne (not_lt.mp hcp) hc) }
      have hvol : ∀ k, TINT_DEF_00022_boxVol (scaleOpt (U k)) =
          ofReal |c| * TINT_DEF_00022_boxVol (U k) := fun k => by
        cases hU : U k with
        | none => dsimp only [scaleOpt, TINT_DEF_00022_boxVol]; rw [mul_zero]
        | some R =>
          dsimp only [scaleOpt]
          split_ifs with hcp
          · dsimp only [TINT_DEF_00022_boxVol, TINT_DEF_00008_Rect.vol]
            rw [ofReal_of_nonneg (abs_nonneg c), finite_mul_finite]
            refine ext_finite ?_; rw [abs_of_pos hcp]; simp; ring
          · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
            dsimp only [TINT_DEF_00022_boxVol, TINT_DEF_00008_Rect.vol]
            rw [ofReal_of_nonneg (abs_nonneg c), finite_mul_finite]
            refine ext_finite ?_; rw [abs_of_neg hcn]; simp; ring
      have hcov' : (fun x : Fin 1 → ℝ => (fun _ : Fin 1 => c * x 0)) '' A ⊆
          ⋃ k, TINT_DEF_00022_boxSet (scaleOpt (U k)) := by
        rintro _ ⟨x, hxA, rfl⟩
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxA)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        cases hU : U k with
        | none => rw [hU] at hxk; exact False.elim hxk
        | some R =>
          rw [hU] at hxk
          have hi := hxk 0
          dsimp only [scaleOpt]
          split_ifs with hcp
          · intro i; exact ⟨mul_lt_mul_of_pos_left hi.1 hcp, mul_lt_mul_of_pos_left hi.2 hcp⟩
          · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc
            intro i; exact ⟨mul_lt_mul_of_neg_left hi.2 hcn, mul_lt_mul_of_neg_left hi.1 hcn⟩
      have hmem := nnInf_le (A := { s | ∃ W : ℕ → Option (TINT_DEF_00008_Rect 1),
        (fun x : Fin 1 → ℝ => (fun _ : Fin 1 => c * x 0)) '' A ⊆ ⋃ k, TINT_DEF_00022_boxSet (W k) ∧
        s = TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (W k)) })
        ⟨fun k => scaleOpt (U k), hcov', rfl⟩
      simp_rw [hvol] at hmem
      rw [hser_mul] at hmem
      have hm := mul_le_mul' (le_refl (ofReal |c|⁻¹)) hmem
      have hinv_mul : ofReal |c|⁻¹ * ofReal |c| = 1 := by
        rw [ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg c)), ofReal_of_nonneg (abs_nonneg c),
          finite_mul_finite]
        exact ext_finite (inv_mul_cancel₀ (ne_of_gt hc_pos))
      rwa [← mul_assoc, hinv_mul, one_mul] at hm
    have hm := mul_le_mul' (le_refl (ofReal |c|)) hstep
    have hmul_inv : ofReal |c| * ofReal |c|⁻¹ = 1 := by
      rw [ofReal_of_nonneg (abs_nonneg c), ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg c)),
        finite_mul_finite]
      exact ext_finite (mul_inv_cancel₀ (ne_of_gt hc_pos))
    rwa [← mul_assoc, hmul_inv, one_mul] at hm
  refine le_antisymm (hle a ha E) ?_
  have hback : (fun x : Fin 1 → ℝ => (fun _ : Fin 1 => a⁻¹ * x 0)) ''
      ((fun x : Fin 1 → ℝ => (fun _ : Fin 1 => a * x 0)) '' E) = E := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hEq : (fun _ : Fin 1 => a⁻¹ * (a * y 0)) = y := by
        ext i; rw [Fin.eq_zero i, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      dsimp only; rwa [hEq]
    · intro hx
      refine ⟨fun _ : Fin 1 => a * x 0, ⟨x, hx, rfl⟩, ?_⟩
      ext i; dsimp only; rw [Fin.eq_zero i, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have h2 := hle a⁻¹ (inv_ne_zero ha) ((fun x : Fin 1 → ℝ => (fun _ : Fin 1 => a * x 0)) '' E)
  rw [hback, abs_inv] at h2
  have hm := mul_le_mul' (le_refl (ofReal |a|)) h2
  have hmul_inv : ofReal |a| * ofReal |a|⁻¹ = 1 := by
    rw [ofReal_of_nonneg (abs_nonneg a), ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg a)),
      finite_mul_finite]
    exact ext_finite (mul_inv_cancel₀ (abs_ne_zero.mpr ha))
  rwa [← mul_assoc, hmul_inv, one_mul] at hm

/-- Auxiliar: escalamiento diagonal 2D `(x, y) ↦ (s₁ x, s₂ y)` (`s₁, s₂ > 0`) de `λ₂*`. -/
lemma lebesgueOuterVal_scale2D (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (E : Set (Fin 2 → ℝ)) :
    TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 2 → ℝ => ![s₁ * x 0, s₂ * x 1]) '' E) =
      ofReal (s₁ * s₂) * TINT_DEF_00022_lebesgueOuterVal E := by
  have hle : ∀ (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (A : Set (Fin 2 → ℝ)),
      TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 2 → ℝ => ![t₁ * x 0, t₂ * x 1]) '' A) ≤
        ofReal (t₁ * t₂) * TINT_DEF_00022_lebesgueOuterVal A := by
    intro t₁ t₂ ht₁ ht₂ A
    have ht : 0 < t₁ * t₂ := mul_pos ht₁ ht₂
    have hmul_sum : ∀ (N : ℕ) (s : ℕ → TINT_DEF_00015_NNExtReal),
        ofReal (t₁ * t₂) * (∑ n ∈ Finset.range (N + 1), s n) =
          ∑ n ∈ Finset.range (N + 1), ofReal (t₁ * t₂) * s n := by
      intro N s
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), mul_add, ih]
    have hser_mul : ∀ s : ℕ → TINT_DEF_00015_NNExtReal,
        TINT_DEF_00016_extSeries (fun k => ofReal (t₁ * t₂) * s k) =
          ofReal (t₁ * t₂) * TINT_DEF_00016_extSeries s := by
      intro s
      unfold TINT_DEF_00016_extSeries
      rw [← nnSup_mul_pos ht]
      congr 1; ext v; simp only [Set.mem_range]
      constructor
      · rintro ⟨N, rfl⟩; exact ⟨TINT_DEF_00016_partialSum s N, ⟨N, rfl⟩, (hmul_sum N s).symm⟩
      · rintro ⟨_, ⟨N, rfl⟩, rfl⟩; exact ⟨N, (hmul_sum N s).symm⟩
    have hstep : ofReal (t₁ * t₂)⁻¹ *
        TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 2 → ℝ => ![t₁ * x 0, t₂ * x 1]) '' A) ≤
        TINT_DEF_00022_lebesgueOuterVal A := by
      refine le_nnInf ?_
      rintro _ ⟨U, hcov, rfl⟩
      let scaleOpt : Option (TINT_DEF_00008_Rect 2) → Option (TINT_DEF_00008_Rect 2)
        | none => none
        | some R => some {
            lower := ![t₁ * R.lower 0, t₂ * R.lower 1]
            upper := ![t₁ * R.upper 0, t₂ * R.upper 1]
            lt := fun i => by
              fin_cases i
              · exact mul_lt_mul_of_pos_left (R.lt 0) ht₁
              · exact mul_lt_mul_of_pos_left (R.lt 1) ht₂
          }
      have hvol : ∀ k, TINT_DEF_00022_boxVol (scaleOpt (U k)) =
          ofReal (t₁ * t₂) * TINT_DEF_00022_boxVol (U k) := fun k => by
        cases hU : U k with
        | none => dsimp only [scaleOpt, TINT_DEF_00022_boxVol]; rw [mul_zero]
        | some R =>
          dsimp only [scaleOpt, TINT_DEF_00022_boxVol, TINT_DEF_00008_Rect.vol]
          rw [ofReal_of_nonneg (le_of_lt ht), finite_mul_finite]
          refine ext_finite ?_; simp [Fin.prod_univ_two]; ring
      have hcov' : (fun x : Fin 2 → ℝ => ![t₁ * x 0, t₂ * x 1]) '' A ⊆
          ⋃ k, TINT_DEF_00022_boxSet (scaleOpt (U k)) := by
        rintro _ ⟨x, hxA, rfl⟩
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxA)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        cases hU : U k with
        | none => rw [hU] at hxk; exact False.elim hxk
        | some R =>
          rw [hU] at hxk
          intro i; fin_cases i
          · exact ⟨mul_lt_mul_of_pos_left (hxk 0).1 ht₁, mul_lt_mul_of_pos_left (hxk 0).2 ht₁⟩
          · exact ⟨mul_lt_mul_of_pos_left (hxk 1).1 ht₂, mul_lt_mul_of_pos_left (hxk 1).2 ht₂⟩
      have hmem := nnInf_le (A := { s | ∃ W : ℕ → Option (TINT_DEF_00008_Rect 2),
        (fun x : Fin 2 → ℝ => ![t₁ * x 0, t₂ * x 1]) '' A ⊆ ⋃ k, TINT_DEF_00022_boxSet (W k) ∧
        s = TINT_DEF_00016_extSeries (fun k => TINT_DEF_00022_boxVol (W k)) })
        ⟨fun k => scaleOpt (U k), hcov', rfl⟩
      simp_rw [hvol] at hmem
      rw [hser_mul] at hmem
      have hm := mul_le_mul' (le_refl (ofReal (t₁ * t₂)⁻¹)) hmem
      have hinv_mul : ofReal (t₁ * t₂)⁻¹ * ofReal (t₁ * t₂) = 1 := by
        rw [ofReal_of_nonneg (le_of_lt (inv_pos.mpr ht)), ofReal_of_nonneg (le_of_lt ht),
          finite_mul_finite]
        exact ext_finite (inv_mul_cancel₀ (ne_of_gt ht))
      rwa [← mul_assoc, hinv_mul, one_mul] at hm
    have hm := mul_le_mul' (le_refl (ofReal (t₁ * t₂))) hstep
    have hmul_inv : ofReal (t₁ * t₂) * ofReal (t₁ * t₂)⁻¹ = 1 := by
      rw [ofReal_of_nonneg (le_of_lt ht), ofReal_of_nonneg (le_of_lt (inv_pos.mpr ht)),
        finite_mul_finite]
      exact ext_finite (mul_inv_cancel₀ (ne_of_gt ht))
    rwa [← mul_assoc, hmul_inv, one_mul] at hm
  refine le_antisymm (hle s₁ s₂ hs₁ hs₂ E) ?_
  have hback : (fun x : Fin 2 → ℝ => ![s₁⁻¹ * x 0, s₂⁻¹ * x 1]) ''
      ((fun x : Fin 2 → ℝ => ![s₁ * x 0, s₂ * x 1]) '' E) = E := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hEq : (![s₁⁻¹ * (s₁ * y 0), s₂⁻¹ * (s₂ * y 1)] : Fin 2 → ℝ) = y := by
        ext i; fin_cases i
        · simp [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs₁)]
        · simp [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs₂)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rwa [hEq]
    · intro hx
      refine ⟨![s₁ * x 0, s₂ * x 1], ⟨x, hx, rfl⟩, ?_⟩
      ext i; fin_cases i
      · simp [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs₁)]
      · simp [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs₂)]
  have h2 := hle s₁⁻¹ s₂⁻¹ (inv_pos.mpr hs₁) (inv_pos.mpr hs₂)
    ((fun x : Fin 2 → ℝ => ![s₁ * x 0, s₂ * x 1]) '' E)
  rw [hback] at h2
  have hm := mul_le_mul' (le_refl (ofReal (s₁ * s₂))) h2
  have hmul_inv : ofReal (s₁ * s₂) * ofReal (s₁⁻¹ * s₂⁻¹) = 1 := by
    rw [ofReal_of_nonneg (le_of_lt (mul_pos hs₁ hs₂)),
      ofReal_of_nonneg (le_of_lt (mul_pos (inv_pos.mpr hs₁) (inv_pos.mpr hs₂))), finite_mul_finite]
    exact ext_finite (by field_simp [ne_of_gt hs₁, ne_of_gt hs₂])
  rwa [← mul_assoc, hmul_inv, one_mul] at hm

lemma nnIntegral_scale1D (a : ℝ) (ha : a ≠ 0) (g : (Fin 1 → ℝ) → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral (TINT_COR_00028_lebesgueBorelMeasure 1)
        (fun x => g (fun _ => a * x 0)) =
      ofReal |a|⁻¹ * TINT_DEF_00026_nnIntegral (TINT_COR_00028_lebesgueBorelMeasure 1) g := by
  let T1 := TINT_COR_00028_euclidTop 1
  let lam1 := TINT_COR_00028_lebesgueBorelMeasure 1
  have hcont : ∀ c : ℝ, c ≠ 0 →
      TINT_DEF_00063_IsContinuousMap T1 T1 (fun x : Fin 1 → ℝ => fun _ => c * x 0) := by
    intro c hc U hUo x hx
    obtain ⟨r, hr, hsub⟩ := hUo _ hx
    refine ⟨r / |c|, div_pos hr (abs_pos.mpr hc), fun y hy => ?_⟩
    apply hsub
    intro i; rw [Fin.eq_zero i]
    have hy0 := hy 0
    have hEq : c * y 0 - c * x 0 = c * (y 0 - x 0) := by ring
    rw [hEq, abs_mul]
    have hlt := mul_lt_mul_of_pos_left hy0 (abs_pos.mpr hc)
    rwa [mul_div_cancel₀ _ (abs_ne_zero.mpr hc)] at hlt
  have hlr : ∀ x : Fin 1 → ℝ, (fun _ => a⁻¹ * (fun _ : Fin 1 => a * x 0) 0) = x := fun x => by
    ext i; rw [Fin.eq_zero i, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hrl : ∀ y : Fin 1 → ℝ, (fun _ => a * (fun _ : Fin 1 => a⁻¹ * y 0) 0) = y := fun y => by
    ext i; rw [Fin.eq_zero i, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hpb := nnIntegral_homeoPullbackMeasure
    (fun x : Fin 1 → ℝ => fun _ => a⁻¹ * x 0) (fun x : Fin 1 → ℝ => fun _ => a * x 0)
    (hcont a⁻¹ (inv_ne_zero ha)) (hcont a ha) hlr hrl lam1 g
  have hEq_m : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T1).sets,
      (homeoPullbackMeasure (fun x : Fin 1 → ℝ => fun _ => a⁻¹ * x 0)
        (fun x : Fin 1 → ℝ => fun _ => a * x 0) (hcont a ha) hlr hrl lam1) E =
      (scaleMeasure |a|⁻¹ (inv_pos.mpr (abs_pos.mpr ha)) lam1) E := by
    intro E _
    change TINT_DEF_00022_lebesgueOuterVal ((fun x : Fin 1 → ℝ => fun _ => a⁻¹ * x 0) '' E) =
      ofReal |a|⁻¹ * TINT_DEF_00022_lebesgueOuterVal E
    rw [lebesgueOuterVal_scale1D a⁻¹ (inv_ne_zero ha) E, abs_inv]
  have hcongr : TINT_DEF_00026_nnIntegral
      (homeoPullbackMeasure (fun x : Fin 1 → ℝ => fun _ => a⁻¹ * x 0)
        (fun x : Fin 1 → ℝ => fun _ => a * x 0) (hcont a ha) hlr hrl lam1) g =
      TINT_DEF_00026_nnIntegral (scaleMeasure |a|⁻¹ (inv_pos.mpr (abs_pos.mpr ha)) lam1) g := by
    unfold TINT_DEF_00026_nnIntegral
    congr 1; ext t; constructor
    · rintro ⟨s, hle, rfl⟩
      exact ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
    · rintro ⟨s, hle, rfl⟩
      exact ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
  rw [← hpb, hcongr, nnIntegral_scaleMeasure]

lemma nnMeasurable_of_continuous_on_open {X : Type*} (T : TINT_DEF_00060_TopSpace X)
    {P : X → Prop} [DecidablePred P] {w : X → ℝ} (hwnn : ∀ x, P x → 0 ≤ w x)
    (hwcont : ∀ x, P x → ∀ ε > 0, ∃ V : Set X, T.IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, P y) ∧
      ∀ y ∈ V, |w y - w x| < ε) :
    TINT_DEF_00023_NNMeasurable (TINT_DEF_00061_borelSigmaTop T)
      (fun x => if P x then ofReal (w x) else 0) := by
  intro c
  by_cases hc : c < 0
  · have hEq : { x : X | (if P x then ofReal (w x) else 0).toExtReal >
        TINT_DEF_00015_ExtReal.finite c } = Set.univ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      split_ifs with hx
      · change c < max (w x) 0; linarith [hwnn x hx, le_max_right (w x) 0]
      · change c < 0; exact hc
    rw [hEq]; exact (TINT_DEF_00061_borelSigmaTop T).univ_mem
  · have hcn : 0 ≤ c := not_lt.mp hc
    have hEq : { x : X | (if P x then ofReal (w x) else 0).toExtReal >
        TINT_DEF_00015_ExtReal.finite c } = { x | P x ∧ c < w x } := by
      ext x; simp only [Set.mem_setOf_eq]
      by_cases hx : P x
      · rw [if_pos hx, ofReal_of_nonneg (hwnn x hx)]
        change c < w x ↔ P x ∧ c < w x; exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
      · rw [if_neg hx]
        change c < 0 ↔ P x ∧ c < w x
        exact ⟨fun h => False.elim (not_lt.mpr hcn h), fun h => False.elim (hx h.1)⟩
    rw [hEq]
    refine isOpen_mem_borelSigmaTop T (isOpen_of_forall_mem T fun x hx => ?_)
    obtain ⟨V, hVo, hxV, hVP, hosc⟩ := hwcont x hx.1 (w x - c) (sub_pos.mpr hx.2)
    refine ⟨V, hVo, hxV, fun y hyV => ⟨hVP y hyV, ?_⟩⟩
    have := (abs_lt.mp (hosc y hyV)).1; linarith

/-! ### `TINT-EXA-00009` (§17.6.3, `AC_omega`): Modelos canónicos unimodulares -/

/-- `TINT-EXA-00009`: Grupo multiplicativo positivo `((0, +∞), ·)`. -/
abbrev TINT_EXA_00009_PosReal := { x : Fin 1 → ℝ // 0 < x 0 }

noncomputable instance : CommGroup TINT_EXA_00009_PosReal where
  mul x y := ⟨fun _ => x.1 0 * y.1 0, mul_pos x.2 y.2⟩
  one := ⟨fun _ => 1, zero_lt_one⟩
  inv x := ⟨fun _ => (x.1 0)⁻¹, inv_pos.mpr x.2⟩
  mul_assoc x y z := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact mul_assoc _ _ _)
  one_mul x := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact one_mul _)
  mul_one x := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact mul_one _)
  inv_mul_cancel x := Subtype.ext (funext fun i => by
    rw [Fin.eq_zero i]; exact inv_mul_cancel₀ (ne_of_gt x.2))
  mul_comm x y := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact mul_comm _ _)

/-- `TINT-EXA-00009`: Grupo topológico LCH `((0, +∞), ·)`. -/
def TINT_EXA_00009_posRealTopGroup : TINT_DEF_00063_TopGroup TINT_EXA_00009_PosReal where
  top := openSubspaceTop (TINT_COR_00028_euclidTop 1) (fun x : Fin 1 → ℝ => 0 < x 0)
  mul_continuous := by
    rintro W ⟨O, hOo, rfl⟩ ⟨x, y⟩ hxy
    obtain ⟨r, hr, hsub⟩ := hOo _ hxy
    let δ : ℝ := min (min (x.1 0 / 2) (y.1 0 / 2)) (r / (2 * (x.1 0 + y.1 0 + 1)))
    have hδ : 0 < δ := by
      have hx := x.2; have hy := y.2
      dsimp only [δ]; exact lt_min (lt_min (half_pos hx) (half_pos hy)) (by positivity)
    refine ⟨Subtype.val ⁻¹' TINT_DEF_00008_ballInf x.1 δ,
      Subtype.val ⁻¹' TINT_DEF_00008_ballInf y.1 δ,
      ⟨_, isOpenN_ballInf _ _, rfl⟩, ⟨_, isOpenN_ballInf _ _, rfl⟩,
      fun i => by simpa using hδ, fun i => by simpa using hδ, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    apply hsub
    intro i; rw [Fin.eq_zero i]
    have hu0 : |u.1 0 - x.1 0| < δ := hu 0
    have hv0 : |v.1 0 - y.1 0| < δ := hv 0
    have hδ_x : δ ≤ x.1 0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_y : δ ≤ y.1 0 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_r : δ ≤ r / (2 * (x.1 0 + y.1 0 + 1)) := min_le_right _ _
    have hu_le : |u.1 0| ≤ 2 * x.1 0 := by
      rw [abs_of_pos u.2]; have := (abs_lt.mp hu0).2; linarith
    have hEq : u.1 0 * v.1 0 - x.1 0 * y.1 0 =
        u.1 0 * (v.1 0 - y.1 0) + y.1 0 * (u.1 0 - x.1 0) := by ring
    change |u.1 0 * v.1 0 - x.1 0 * y.1 0| < r
    rw [hEq]
    have htri := abs_add_le (u.1 0 * (v.1 0 - y.1 0)) (y.1 0 * (u.1 0 - x.1 0))
    rw [abs_mul, abs_mul, abs_of_pos y.2] at htri
    have h1 : |u.1 0| * |v.1 0 - y.1 0| ≤ (2 * x.1 0) * δ :=
      mul_le_mul hu_le (le_of_lt hv0) (abs_nonneg _) (by linarith [x.2])
    have h2 : y.1 0 * |u.1 0 - x.1 0| ≤ y.1 0 * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hu0) (le_of_lt y.2)
    have h3 : (2 * x.1 0 + y.1 0) * δ < r := by
      have hd : 0 < 2 * (x.1 0 + y.1 0 + 1) := by linarith [x.2, y.2]
      calc (2 * x.1 0 + y.1 0) * δ
          ≤ (2 * x.1 0 + y.1 0) * (r / (2 * (x.1 0 + y.1 0 + 1))) :=
            mul_le_mul_of_nonneg_left hδ_r (by linarith [x.2, y.2])
        _ < (2 * (x.1 0 + y.1 0 + 1)) * (r / (2 * (x.1 0 + y.1 0 + 1))) :=
            mul_lt_mul_of_pos_right (by linarith [x.2, y.2]) (div_pos hr hd)
        _ = r := mul_div_cancel₀ r (ne_of_gt hd)
    linarith
  inv_continuous := by
    rintro W ⟨O, hOo, rfl⟩
    refine ⟨(fun x : Fin 1 → ℝ => fun _ => (x 0)⁻¹) ⁻¹' O ∩ { x : Fin 1 → ℝ | 0 < x 0 }, ?_, ?_⟩
    · refine isOpen_of_forall_mem (TINT_COR_00028_euclidTop 1) fun x ⟨hxO, hxpos0⟩ => ?_
      have hxpos : 0 < x 0 := hxpos0
      obtain ⟨r, hr, hsub⟩ := hOo _ hxO
      let δ : ℝ := min (x 0 / 2) (r * (x 0) ^ 2 / 2)
      have hδ : 0 < δ := lt_min (half_pos hxpos) (by positivity)
      refine ⟨TINT_DEF_00008_ballInf x δ, isOpenN_ballInf x δ, fun i => by simpa using hδ,
        fun y hy => ?_⟩
      have hy0 : |y 0 - x 0| < δ := hy 0
      have hy_ge : x 0 / 2 < y 0 := by have := (abs_lt.mp hy0).1; have : δ ≤ x 0 / 2 := min_le_left _ _; linarith
      have hypos : 0 < y 0 := lt_trans (half_pos hxpos) hy_ge
      refine ⟨hsub ?_, hypos⟩
      intro i; rw [Fin.eq_zero i]
      show |(y 0)⁻¹ - (x 0)⁻¹| < r
      have hEq : (y 0)⁻¹ - (x 0)⁻¹ = (x 0 - y 0) / (y 0 * x 0) := by
        field_simp [ne_of_gt hypos, ne_of_gt hxpos]
      rw [hEq, abs_div, abs_of_pos (mul_pos hypos hxpos), abs_sub_comm,
        div_lt_iff₀ (mul_pos hypos hxpos)]
      have h1 : |y 0 - x 0| < r * (x 0) ^ 2 / 2 := lt_of_lt_of_le hy0 (min_le_right _ _)
      have h2 : (x 0) ^ 2 / 2 < y 0 * x 0 := by nlinarith
      have h3 : r * ((x 0) ^ 2 / 2) < r * (y 0 * x 0) := mul_lt_mul_of_pos_left h2 hr
      linarith
    · ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩

/-- `TINT-EXA-00009`: Medida de Haar `dx / x` sobre `((0, +∞), ·)`. -/
noncomputable def TINT_EXA_00009_posRealHaarMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_posRealTopGroup.top) where
  toFun E :=
    TINT_DEF_00026_nnIntegralOn (TINT_COR_00028_lebesgueBorelMeasure 1) (Subtype.val '' E)
      (fun x => by classical exact if 0 < x 0 then ofReal (x 0)⁻¹ else 0)
  empty := by
    rw [Set.image_empty]
    exact (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.2
      ∅ (TINT_DEF_00061_borelSigmaTop _).empty_mem (TINT_COR_00028_lebesgueBorelMeasure 1).empty
  iUnion_disjoint E hE hdisj := by
    classical
    have hPo : (TINT_COR_00028_euclidTop 1).IsOpen { x : Fin 1 → ℝ | 0 < x 0 } :=
      fun x hx => ⟨x 0, hx, fun y hy => by
        have hx0 : 0 < x 0 := hx
        show 0 < y 0; linarith [(abs_lt.mp (hy 0)).1]⟩
    have hw_meas : TINT_DEF_00023_NNMeasurable
        (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1))
        (fun x => if 0 < x 0 then ofReal (x 0)⁻¹ else 0) :=
      nnMeasurable_of_continuous_on_open (TINT_COR_00028_euclidTop 1)
        (P := fun x : Fin 1 → ℝ => 0 < x 0)
        (fun x hx => inv_nonneg.mpr (le_of_lt hx))
        (fun x hx ε hε => by
          let δ : ℝ := min (x 0 / 2) (ε * (x 0) ^ 2 / 2)
          have hδ : 0 < δ := lt_min (half_pos hx) (by positivity)
          refine ⟨TINT_DEF_00008_ballInf x δ, isOpenN_ballInf x δ, fun i => by simpa using hδ,
            fun y hy => by have := (abs_lt.mp (hy 0)).1; have : δ ≤ x 0 / 2 := min_le_left _ _; linarith,
            fun y hy => ?_⟩
          have hy0 : |y 0 - x 0| < δ := hy 0
          have hy_ge : x 0 / 2 < y 0 := by have := (abs_lt.mp hy0).1; have : δ ≤ x 0 / 2 := min_le_left _ _; linarith
          have hypos : 0 < y 0 := lt_trans (half_pos hx) hy_ge
          have hEq : (y 0)⁻¹ - (x 0)⁻¹ = (x 0 - y 0) / (y 0 * x 0) := by
            field_simp [ne_of_gt hypos, ne_of_gt hx]
          rw [hEq, abs_div, abs_of_pos (mul_pos hypos hx), abs_sub_comm,
            div_lt_iff₀ (mul_pos hypos hx)]
          have h1 : |y 0 - x 0| < ε * (x 0) ^ 2 / 2 := lt_of_lt_of_le hy0 (min_le_right _ _)
          have h2 : (x 0) ^ 2 / 2 < y 0 * x 0 := by nlinarith
          have h3 : ε * ((x 0) ^ 2 / 2) < ε * (y 0 * x 0) := mul_lt_mul_of_pos_left h2 hε
          linarith)
    let ν := TINT_COR_00007_inducedMeasure (TINT_COR_00028_lebesgueBorelMeasure 1) hw_meas
    rw [Set.image_iUnion]
    exact ν.iUnion_disjoint (fun k => Subtype.val '' E k)
      (fun k => openSubspaceTop_borel_image (TINT_COR_00028_euclidTop 1) hPo (hE k))
      (fun i j hij => Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij))

/-- `TINT-EXA-00009`: Grupo multiplicativo no nulo `(ℝ \ {0}, ·)`. -/
abbrev TINT_EXA_00009_NZReal := { x : Fin 1 → ℝ // x 0 ≠ 0 }

noncomputable instance : CommGroup TINT_EXA_00009_NZReal where
  mul x y := ⟨fun _ => x.1 0 * y.1 0, mul_ne_zero x.2 y.2⟩
  one := ⟨fun _ => 1, one_ne_zero⟩
  inv x := ⟨fun _ => (x.1 0)⁻¹, inv_ne_zero x.2⟩
  mul_assoc x y z := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact mul_assoc _ _ _)
  one_mul x := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact one_mul _)
  mul_one x := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact mul_one _)
  inv_mul_cancel x := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact inv_mul_cancel₀ x.2)
  mul_comm x y := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact mul_comm _ _)

/-- `TINT-EXA-00009`: Grupo topológico LCH `(ℝ \ {0}, ·)`. -/
def TINT_EXA_00009_nzRealTopGroup : TINT_DEF_00063_TopGroup TINT_EXA_00009_NZReal where
  top := openSubspaceTop (TINT_COR_00028_euclidTop 1) (fun x : Fin 1 → ℝ => x 0 ≠ 0)
  mul_continuous := by
    rintro W ⟨O, hOo, rfl⟩ ⟨x, y⟩ hxy
    obtain ⟨r, hr, hsub⟩ := hOo _ hxy
    let δ : ℝ := min 1 (r / (2 * (|x.1 0| + |y.1 0| + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨Subtype.val ⁻¹' TINT_DEF_00008_ballInf x.1 δ,
      Subtype.val ⁻¹' TINT_DEF_00008_ballInf y.1 δ,
      ⟨_, isOpenN_ballInf _ _, rfl⟩, ⟨_, isOpenN_ballInf _ _, rfl⟩,
      fun i => by simpa using hδ, fun i => by simpa using hδ, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    apply hsub
    intro i; rw [Fin.eq_zero i]
    have hu0 : |u.1 0 - x.1 0| < δ := hu 0
    have hv0 : |v.1 0 - y.1 0| < δ := hv 0
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδr : δ ≤ r / (2 * (|x.1 0| + |y.1 0| + 1)) := min_le_right _ _
    have hu_le : |u.1 0| ≤ |x.1 0| + 1 := by
      have : u.1 0 = x.1 0 + (u.1 0 - x.1 0) := by ring
      rw [this]; linarith [abs_add_le (x.1 0) (u.1 0 - x.1 0)]
    have hEq : u.1 0 * v.1 0 - x.1 0 * y.1 0 =
        u.1 0 * (v.1 0 - y.1 0) + y.1 0 * (u.1 0 - x.1 0) := by ring
    change |u.1 0 * v.1 0 - x.1 0 * y.1 0| < r
    rw [hEq]
    have htri := abs_add_le (u.1 0 * (v.1 0 - y.1 0)) (y.1 0 * (u.1 0 - x.1 0))
    rw [abs_mul, abs_mul] at htri
    have h1 : |u.1 0| * |v.1 0 - y.1 0| ≤ (|x.1 0| + 1) * δ :=
      mul_le_mul hu_le (le_of_lt hv0) (abs_nonneg _) (by positivity)
    have h2 : |y.1 0| * |u.1 0 - x.1 0| ≤ |y.1 0| * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hu0) (abs_nonneg _)
    have h3 : (|x.1 0| + |y.1 0| + 1) * δ < r := by
      have hd : 0 < 2 * (|x.1 0| + |y.1 0| + 1) := by positivity
      calc (|x.1 0| + |y.1 0| + 1) * δ
          ≤ (|x.1 0| + |y.1 0| + 1) * (r / (2 * (|x.1 0| + |y.1 0| + 1))) :=
            mul_le_mul_of_nonneg_left hδr (by positivity)
        _ < (2 * (|x.1 0| + |y.1 0| + 1)) * (r / (2 * (|x.1 0| + |y.1 0| + 1))) :=
            mul_lt_mul_of_pos_right (by linarith [abs_nonneg (x.1 0), abs_nonneg (y.1 0)]) (div_pos hr hd)
        _ = r := mul_div_cancel₀ r (ne_of_gt hd)
    linarith
  inv_continuous := by
    rintro W ⟨O, hOo, rfl⟩
    refine ⟨(fun x : Fin 1 → ℝ => fun _ => (x 0)⁻¹) ⁻¹' O ∩ { x : Fin 1 → ℝ | x 0 ≠ 0 }, ?_, ?_⟩
    · refine isOpen_of_forall_mem (TINT_COR_00028_euclidTop 1) fun x ⟨hxO, hxne0⟩ => ?_
      have hxne : x 0 ≠ 0 := hxne0
      obtain ⟨r, hr, hsub⟩ := hOo _ hxO
      have hxpos : 0 < |x 0| := abs_pos.mpr hxne
      let δ : ℝ := min (|x 0| / 2) (r * |x 0| ^ 2 / 2)
      have hδ : 0 < δ := lt_min (half_pos hxpos) (by positivity)
      refine ⟨TINT_DEF_00008_ballInf x δ, isOpenN_ballInf x δ, fun i => by simpa using hδ,
        fun y hy => ?_⟩
      have hy0 : |y 0 - x 0| < δ := hy 0
      have hy_ge : |x 0| / 2 < |y 0| := by
        have htri : |x 0| ≤ |y 0| + |y 0 - x 0| := by
          have hsub' : x 0 = y 0 - (y 0 - x 0) := by ring
          calc |x 0| = |y 0 - (y 0 - x 0)| := congrArg abs hsub'
            _ ≤ |y 0| + |y 0 - x 0| := abs_sub _ _
        have : δ ≤ |x 0| / 2 := min_le_left _ _
        linarith
      have hyne : y 0 ≠ 0 := abs_pos.mp (lt_trans (half_pos hxpos) hy_ge)
      refine ⟨hsub ?_, hyne⟩
      intro i; rw [Fin.eq_zero i]
      show |(y 0)⁻¹ - (x 0)⁻¹| < r
      have hEq : (y 0)⁻¹ - (x 0)⁻¹ = (x 0 - y 0) / (y 0 * x 0) := by field_simp [hyne, hxne]
      rw [hEq, abs_div, abs_mul, abs_sub_comm, div_lt_iff₀ (mul_pos (abs_pos.mpr hyne) hxpos)]
      have h1 : |y 0 - x 0| < r * |x 0| ^ 2 / 2 := lt_of_lt_of_le hy0 (min_le_right _ _)
      have h2 : |x 0| ^ 2 / 2 < |y 0| * |x 0| := by nlinarith
      have h3 : r * (|x 0| ^ 2 / 2) < r * (|y 0| * |x 0|) := mul_lt_mul_of_pos_left h2 hr
      linarith
    · ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩

/-- `TINT-EXA-00009`: Medida de Haar `dx / |x|` sobre `(ℝ \ {0}, ·)`. -/
noncomputable def TINT_EXA_00009_nzRealHaarMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_nzRealTopGroup.top) where
  toFun E :=
    TINT_DEF_00026_nnIntegralOn (TINT_COR_00028_lebesgueBorelMeasure 1) (Subtype.val '' E)
      (fun x => by classical exact if x 0 ≠ 0 then ofReal |x 0|⁻¹ else 0)
  empty := by
    rw [Set.image_empty]
    exact (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.2
      ∅ (TINT_DEF_00061_borelSigmaTop _).empty_mem (TINT_COR_00028_lebesgueBorelMeasure 1).empty
  iUnion_disjoint E hE hdisj := by
    classical
    have hPo : (TINT_COR_00028_euclidTop 1).IsOpen { x : Fin 1 → ℝ | x 0 ≠ 0 } :=
      fun x hx => ⟨|x 0|, abs_pos.mpr hx, fun y hy => by
        intro hy0; have := hy 0; rw [hy0, zero_sub, abs_neg] at this; exact lt_irrefl _ this⟩
    have hw_meas : TINT_DEF_00023_NNMeasurable
        (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1))
        (fun x => if x 0 ≠ 0 then ofReal |x 0|⁻¹ else 0) :=
      nnMeasurable_of_continuous_on_open (TINT_COR_00028_euclidTop 1)
        (P := fun x : Fin 1 → ℝ => x 0 ≠ 0)
        (fun x _ => inv_nonneg.mpr (abs_nonneg _))
        (fun x hx ε hε => by
          have hxpos : 0 < |x 0| := abs_pos.mpr hx
          let δ : ℝ := min (|x 0| / 2) (ε * |x 0| ^ 2 / 2)
          have hδ : 0 < δ := lt_min (half_pos hxpos) (by positivity)
          refine ⟨TINT_DEF_00008_ballInf x δ, isOpenN_ballInf x δ, fun i => by simpa using hδ,
            fun y hy => by
              have htri : |x 0| ≤ |y 0| + |y 0 - x 0| := by
                have hsub' : x 0 = y 0 - (y 0 - x 0) := by ring
                calc |x 0| = |y 0 - (y 0 - x 0)| := congrArg abs hsub'
                  _ ≤ |y 0| + |y 0 - x 0| := abs_sub _ _
              have : δ ≤ |x 0| / 2 := min_le_left _ _
              have : |x 0| / 2 < |y 0| := by linarith [hy 0]
              exact abs_pos.mp (lt_trans (half_pos hxpos) this),
            fun y hy => ?_⟩
          have hy0 : |y 0 - x 0| < δ := hy 0
          have hy_ge : |x 0| / 2 < |y 0| := by
            have htri : |x 0| ≤ |y 0| + |y 0 - x 0| := by
              have hsub' : x 0 = y 0 - (y 0 - x 0) := by ring
              calc |x 0| = |y 0 - (y 0 - x 0)| := congrArg abs hsub'
                _ ≤ |y 0| + |y 0 - x 0| := abs_sub _ _
            have : δ ≤ |x 0| / 2 := min_le_left _ _; linarith
          have hypos : 0 < |y 0| := lt_trans (half_pos hxpos) hy_ge
          have hEq : |y 0|⁻¹ - |x 0|⁻¹ = (|x 0| - |y 0|) / (|y 0| * |x 0|) := by
            field_simp [ne_of_gt hypos, ne_of_gt hxpos]
          rw [hEq, abs_div, abs_of_pos (mul_pos hypos hxpos), div_lt_iff₀ (mul_pos hypos hxpos)]
          have h1 : |(|x 0| - |y 0|)| ≤ |y 0 - x 0| := by
            rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub _ _
          have h2 : |y 0 - x 0| < ε * |x 0| ^ 2 / 2 := lt_of_lt_of_le hy0 (min_le_right _ _)
          have h3 : |x 0| ^ 2 / 2 < |y 0| * |x 0| := by nlinarith
          have h4 : ε * (|x 0| ^ 2 / 2) < ε * (|y 0| * |x 0|) := mul_lt_mul_of_pos_left h3 hε
          linarith)
    let ν := TINT_COR_00007_inducedMeasure (TINT_COR_00028_lebesgueBorelMeasure 1) hw_meas
    rw [Set.image_iUnion]
    exact ν.iUnion_disjoint (fun k => Subtype.val '' E k)
      (fun k => openSubspaceTop_borel_image (TINT_COR_00028_euclidTop 1) hPo (hE k))
      (fun i j hij => Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij))

/-- `TINT-EXA-00009`: Grupo círculo `(𝕋, ⊕)` modelado como `[0, 1)` con suma módulo `1`. -/
abbrev TINT_EXA_00009_Circle := { x : ℝ // 0 ≤ x ∧ x < 1 }

noncomputable def circleMul (x y : TINT_EXA_00009_Circle) : TINT_EXA_00009_Circle :=
  if h : x.1 + y.1 < 1 then ⟨x.1 + y.1, add_nonneg x.2.1 y.2.1, h⟩
  else ⟨x.1 + y.1 - 1, by linarith, by linarith [x.2.2, y.2.2]⟩

noncomputable def circleInv (x : TINT_EXA_00009_Circle) : TINT_EXA_00009_Circle :=
  if h : x.1 = 0 then ⟨0, le_rfl, zero_lt_one⟩
  else ⟨1 - x.1, by linarith [x.2.2], by
    have : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm h); linarith⟩

lemma circleMul_val (x y : TINT_EXA_00009_Circle) :
    (circleMul x y).1 = if x.1 + y.1 < 1 then x.1 + y.1 else x.1 + y.1 - 1 := by
  unfold circleMul; split_ifs <;> rfl

lemma circleInv_val (x : TINT_EXA_00009_Circle) :
    (circleInv x).1 = if x.1 = 0 then 0 else 1 - x.1 := by
  unfold circleInv; split_ifs <;> rfl

noncomputable instance : CommGroup TINT_EXA_00009_Circle where
  mul := circleMul
  one := ⟨0, le_rfl, zero_lt_one⟩
  inv := circleInv
  mul_assoc x y z := by
    apply Subtype.ext
    change (circleMul (circleMul x y) z).1 = (circleMul x (circleMul y z)).1
    simp only [circleMul_val]
    split_ifs <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2, z.2.1, z.2.2]
  one_mul x := by
    apply Subtype.ext
    change (circleMul ⟨0, le_rfl, zero_lt_one⟩ x).1 = x.1
    rw [circleMul_val, zero_add, if_pos x.2.2]
  mul_one x := by
    apply Subtype.ext
    change (circleMul x ⟨0, le_rfl, zero_lt_one⟩).1 = x.1
    rw [circleMul_val, add_zero, if_pos x.2.2]
  inv_mul_cancel x := by
    apply Subtype.ext
    change (circleMul (circleInv x) x).1 = 0
    simp only [circleMul_val, circleInv_val]
    split_ifs <;> linarith [x.2.1, x.2.2]
  mul_comm x y := by
    apply Subtype.ext
    change (circleMul x y).1 = (circleMul y x).1
    simp only [circleMul_val]
    split_ifs <;> linarith

/-- Métrica circular `d_𝕋(x, y) := min(|x - y|, 1 - |x - y|)` en `[0, 1)`. -/
def circleDist (x y : TINT_EXA_00009_Circle) : ℝ :=
  min |x.1 - y.1| (1 - |x.1 - y.1|)

lemma circleDist_nonneg (x y : TINT_EXA_00009_Circle) : 0 ≤ circleDist x y := by
  unfold circleDist
  have hlt : |x.1 - y.1| < 1 := abs_lt.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  exact le_min (abs_nonneg _) (by linarith)

lemma circleDist_self (x : TINT_EXA_00009_Circle) : circleDist x x = 0 := by
  simp [circleDist]

lemma circleDist_comm (x y : TINT_EXA_00009_Circle) : circleDist x y = circleDist y x := by
  simp [circleDist, abs_sub_comm]

lemma circleDist_eq_zero_iff (x y : TINT_EXA_00009_Circle) : circleDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hlt : |x.1 - y.1| < 1 := abs_lt.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
    unfold circleDist at h
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h1))
    · linarith
  · rintro rfl; exact circleDist_self x

lemma circleDist_triangle (x y z : TINT_EXA_00009_Circle) :
    circleDist x z ≤ circleDist x y + circleDist y z := by
  unfold circleDist
  have h1 : |x.1 - z.1| ≤ |x.1 - y.1| + |y.1 - z.1| := by
    have : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [this]; exact abs_add_le _ _
  have h2 : |x.1 - y.1| ≤ |x.1 - z.1| + |y.1 - z.1| := by
    have : x.1 - y.1 = (x.1 - z.1) - (y.1 - z.1) := by ring
    rw [this]; exact abs_sub _ _
  have h3 : |y.1 - z.1| ≤ |x.1 - z.1| + |x.1 - y.1| := by
    have : y.1 - z.1 = (x.1 - z.1) - (x.1 - y.1) := by ring
    rw [this]; exact abs_sub _ _
  rcases le_total |x.1 - y.1| (1 - |x.1 - y.1|) with hxy | hxy <;>
  rcases le_total |y.1 - z.1| (1 - |y.1 - z.1|) with hyz | hyz
  · rw [min_eq_left hxy, min_eq_left hyz]; exact le_trans (min_le_left _ _) h1
  · rw [min_eq_left hxy, min_eq_right hyz]; exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right hxy, min_eq_left hyz]; exact le_trans (min_le_right _ _) (by linarith)
  · rw [min_eq_right hxy, min_eq_right hyz]
    have hlt1 : |x.1 - y.1| < 1 := abs_lt.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
    have hlt2 : |y.1 - z.1| < 1 := abs_lt.mpr ⟨by linarith [y.2.1, z.2.2], by linarith [y.2.2, z.2.1]⟩
    have hcase : x.1 - y.1 + (y.1 - z.1) = x.1 - z.1 := by ring
    by_cases hsign : (0 ≤ x.1 - y.1 ∧ 0 ≤ y.1 - z.1) ∨ (x.1 - y.1 ≤ 0 ∧ y.1 - z.1 ≤ 0)
    · rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_nonneg ha, abs_of_nonneg hb] at *
        have : |x.1 - z.1| = x.1 - z.1 := abs_of_nonneg (by linarith)
        have : x.1 - z.1 < 1 := by linarith [x.2.2, z.2.1]
        linarith [min_le_left |x.1 - z.1| (1 - |x.1 - z.1|)]
      · rw [abs_of_nonpos ha, abs_of_nonpos hb] at *
        have : |x.1 - z.1| = -(x.1 - z.1) := abs_of_nonpos (by linarith)
        have : -(x.1 - z.1) < 1 := by linarith [x.2.1, z.2.2]
        linarith [min_le_left |x.1 - z.1| (1 - |x.1 - z.1|)]
    · push Not at hsign
      by_cases ha : 0 ≤ x.1 - y.1
      · have hb : y.1 - z.1 < 0 := by
          by_contra h; exact absurd (not_lt.mp h) (not_le.mpr (hsign.1 ha))
        rw [abs_of_nonneg ha, abs_of_neg hb] at *
        have habs : |x.1 - z.1| ≤ (1 - (x.1 - y.1)) + (1 + (y.1 - z.1)) := by
          rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2, z.2.1, z.2.2]
        linarith [min_le_left |x.1 - z.1| (1 - |x.1 - z.1|)]
      · have hb : 0 < y.1 - z.1 := hsign.2 (le_of_not_ge ha)
        rw [abs_of_neg (lt_of_not_ge ha), abs_of_pos hb] at *
        have habs : |x.1 - z.1| ≤ (1 + (x.1 - y.1)) + (1 - (y.1 - z.1)) := by
          rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2, z.2.1, z.2.2]
        linarith [min_le_left |x.1 - z.1| (1 - |x.1 - z.1|)]

lemma circleDist_mul_left (a x y : TINT_EXA_00009_Circle) :
    circleDist (a * x) (a * y) = circleDist x y := by
  unfold circleDist
  dsimp only [HMul.hMul, Mul.mul, circleMul]
  split_ifs with h1 h2 h2
  · have : a.1 + x.1 - (a.1 + y.1) = x.1 - y.1 := by ring
    rw [this]
  · have hlt : x.1 - y.1 < 0 := by linarith
    have hpos : 0 < (a.1 + x.1) - (a.1 + y.1 - 1) := by linarith [x.2.1, y.2.2]
    have hEq1 : |(a.1 + x.1) - (a.1 + y.1 - 1)| = 1 - |x.1 - y.1| := by
      rw [abs_of_pos hpos, abs_of_neg hlt]; ring
    rw [hEq1, sub_sub_cancel, min_comm]
  · have hpos : 0 < x.1 - y.1 := by linarith
    have hneg : (a.1 + x.1 - 1) - (a.1 + y.1) < 0 := by linarith [x.2.2, y.2.1]
    have hEq1 : |(a.1 + x.1 - 1) - (a.1 + y.1)| = 1 - |x.1 - y.1| := by
      rw [abs_of_neg hneg, abs_of_pos hpos]; ring
    rw [hEq1, sub_sub_cancel, min_comm]
  · have : (a.1 + x.1 - 1) - (a.1 + y.1 - 1) = x.1 - y.1 := by ring
    rw [this]

lemma circleDist_inv (x y : TINT_EXA_00009_Circle) :
    circleDist x⁻¹ y⁻¹ = circleDist x y := by
  have h := circleDist_mul_left (x⁻¹ * y⁻¹) x y
  have h1 : (x⁻¹ * y⁻¹) * x = y⁻¹ := by rw [mul_comm x⁻¹ y⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have h2 : (x⁻¹ * y⁻¹) * y = x⁻¹ := by rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [h1, h2, circleDist_comm] at h
  exact h

/-- `TINT-EXA-00009`: Grupo topológico compacto LCH `(𝕋, ⊕)`. -/
def TINT_EXA_00009_circleTopGroup : TINT_DEF_00063_TopGroup TINT_EXA_00009_Circle where
  top := {
    IsOpen U := ∀ x ∈ U, ∃ r > 0, ∀ y : TINT_EXA_00009_Circle, circleDist y x < r → y ∈ U
    isOpen_empty := fun _ hx => False.elim hx
    isOpen_univ := fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩
    isOpen_inter := fun hU hV x ⟨hxU, hxV⟩ => by
      obtain ⟨r₁, hr₁, h1⟩ := hU x hxU
      obtain ⟨r₂, hr₂, h2⟩ := hV x hxV
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy =>
        ⟨h1 y (lt_of_lt_of_le hy (min_le_left _ _)), h2 y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩
    isOpen_sUnion := fun {_} h𝒰 x ⟨U, hU, hxU⟩ => by
      obtain ⟨r, hr, hsub⟩ := h𝒰 U hU x hxU
      exact ⟨r, hr, fun y hy => ⟨U, hU, hsub y hy⟩⟩
  }
  mul_continuous := by
    intro W hW ⟨x, y⟩ hxy
    obtain ⟨r, hr, hsub⟩ := hW (x * y) hxy
    let U : Set TINT_EXA_00009_Circle := { u | circleDist u x < r / 2 }
    let V : Set TINT_EXA_00009_Circle := { v | circleDist v y < r / 2 }
    have hUo : ∀ u ∈ U, ∃ ρ > 0, ∀ z, circleDist z u < ρ → z ∈ U := fun u hu =>
      ⟨r / 2 - circleDist u x, sub_pos.mpr hu, fun z hz => by
        have := circleDist_triangle z u x; change circleDist z x < r / 2; linarith⟩
    have hVo : ∀ v ∈ V, ∃ ρ > 0, ∀ z, circleDist z v < ρ → z ∈ V := fun v hv =>
      ⟨r / 2 - circleDist v y, sub_pos.mpr hv, fun z hz => by
        have := circleDist_triangle z v y; change circleDist z y < r / 2; linarith⟩
    refine ⟨U, V, hUo, hVo, by change circleDist x x < r / 2; rw [circleDist_self]; exact half_pos hr,
      by change circleDist y y < r / 2; rw [circleDist_self]; exact half_pos hr, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    apply hsub
    have hu' : circleDist u x < r / 2 := hu
    have hv' : circleDist v y < r / 2 := hv
    have h1 : circleDist (u * v) (u * y) = circleDist v y := circleDist_mul_left u v y
    have h2 : circleDist (u * y) (x * y) = circleDist u x := by
      rw [mul_comm u y, mul_comm x y]; exact circleDist_mul_left y u x
    have htri := circleDist_triangle (u * v) (u * y) (x * y)
    change circleDist (u * v) (x * y) < r
    linarith
  inv_continuous := by
    intro W hW x hx
    obtain ⟨r, hr, hsub⟩ := hW x⁻¹ hx
    refine ⟨r, hr, fun y hy => hsub y⁻¹ ?_⟩
    rwa [circleDist_inv]

/-- `TINT-EXA-00009`: Medida de Haar normalizada `λ₁|_{[0, 1)}` sobre `(𝕋, ⊕)`. -/
noncomputable def TINT_EXA_00009_circleHaarMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_circleTopGroup.top) where
  toFun E := TINT_DEF_00022_lebesgueOuterVal ((fun x : TINT_EXA_00009_Circle => fun _ : Fin 1 => x.1) '' E)
  empty := by
    rw [Set.image_empty]; exact (TINT_PRO_00027_lebesgueOuter 1).empty
  iUnion_disjoint E hE hdisj := by
    let emb : TINT_EXA_00009_Circle → (Fin 1 → ℝ) := fun x _ => x.1
    have hemb_inj : Function.Injective emb := fun x y h => Subtype.ext (congrFun h 0)
    have hemb_borel : ∀ A ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_circleTopGroup.top).sets,
        emb '' A ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
      let M : TINT_DEF_00017_SigmaAlgebra TINT_EXA_00009_Circle := {
        sets := { A | emb '' A ∈ (TINT_DEF_00022_lebesgueSigma 1).sets }
        univ_mem := by
          have hEq : emb '' (Set.univ : Set TINT_EXA_00009_Circle) =
              TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1) \ {fun _ => 1} := by
            ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff,
              TINT_DEF_00018_closedBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨x, rfl⟩
              refine ⟨fun _ => ⟨x.2.1, le_of_lt x.2.2⟩, fun h => ?_⟩
              have := congrFun h 0; linarith [x.2.2]
            · rintro ⟨hv, hne⟩
              have hv0 := hv 0
              have hlt : v 0 < 1 := lt_of_le_of_ne hv0.2 fun h1 => hne (funext fun i => by rw [Fin.eq_zero i]; exact h1)
              exact ⟨⟨v 0, hv0.1, hlt⟩, funext fun i => by rw [Fin.eq_zero i]⟩
          show emb '' Set.univ ∈ (TINT_DEF_00022_lebesgueSigma 1).sets; rw [hEq]
          exact TINT_THM_00025_borel_subset_lebesgue 1
            ((TINT_DEF_00019_borelSigma 1).sdiff_mem
              (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
              (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox (fun _ => 1) (fun _ => 1) |> fun h => by
                have h1 : TINT_DEF_00018_closedBox (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = {fun _ => 1} := by
                  ext v; simp only [TINT_DEF_00018_closedBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
                  exact ⟨fun hv => funext fun i => le_antisymm (hv i).2 (hv i).1,
                    fun hv i => by rw [hv]; exact ⟨le_rfl, le_rfl⟩⟩
                rwa [h1] at h)))
        compl_mem := by
          intro A hA
          have hEq : emb '' Aᶜ = (emb '' Set.univ) \ (emb '' A) := by
            ext v; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, true_and]
            constructor
            · rintro ⟨x, hxA, rfl⟩; exact ⟨⟨x, rfl⟩, fun ⟨y, hyA, hyx⟩ => hxA (hemb_inj hyx ▸ hyA)⟩
            · rintro ⟨⟨x, rfl⟩, hxnot⟩; exact ⟨x, fun h => hxnot ⟨x, h, rfl⟩, rfl⟩
          show emb '' Aᶜ ∈ (TINT_DEF_00022_lebesgueSigma 1).sets; rw [hEq]
          have hU : emb '' (Set.univ : Set TINT_EXA_00009_Circle) ∈ (TINT_DEF_00022_lebesgueSigma 1).sets := by
            have hEq2 : emb '' (Set.univ : Set TINT_EXA_00009_Circle) =
                TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1) \ {fun _ => 1} := by
              ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff,
                TINT_DEF_00018_closedBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
              constructor
              · rintro ⟨x, rfl⟩
                refine ⟨fun _ => ⟨x.2.1, le_of_lt x.2.2⟩, fun h => ?_⟩
                have := congrFun h 0; linarith [x.2.2]
              · rintro ⟨hv, hne⟩
                have hv0 := hv 0
                have hlt : v 0 < 1 := lt_of_le_of_ne hv0.2 fun h1 => hne (funext fun i => by rw [Fin.eq_zero i]; exact h1)
                exact ⟨⟨v 0, hv0.1, hlt⟩, funext fun i => by rw [Fin.eq_zero i]⟩
            rw [hEq2]
            exact TINT_THM_00025_borel_subset_lebesgue 1
              ((TINT_DEF_00019_borelSigma 1).sdiff_mem
                (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
                (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox (fun _ => 1) (fun _ => 1) |> fun h => by
                  have h1 : TINT_DEF_00018_closedBox (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = {fun _ => 1} := by
                    ext v; simp only [TINT_DEF_00018_closedBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
                    exact ⟨fun hv => funext fun i => le_antisymm (hv i).2 (hv i).1,
                      fun hv i => by rw [hv]; exact ⟨le_rfl, le_rfl⟩⟩
                  rwa [h1] at h)))
          exact (TINT_DEF_00022_lebesgueSigma 1).sdiff_mem hU hA
        iUnion_mem := by
          intro A hA
          show emb '' (⋃ n, A n) ∈ (TINT_DEF_00022_lebesgueSigma 1).sets; rw [Set.image_iUnion]
          exact (TINT_DEF_00022_lebesgueSigma 1).iUnion_mem _ hA
      }
      intro A hA
      refine hA M fun U hUo => ?_
      -- `emb '' U` es `(emb '' (U \ {0})) ∪ (if 0 ∈ U then {0} else ∅)`, y `emb '' (U \ {0})` es abierto en `ℝ¹`
      have hopen_pos : TINT_DEF_00018_IsOpenN (emb '' { x ∈ U | 0 < x.1 }) := by
        rintro _ ⟨x, ⟨hxU, hxpos⟩, rfl⟩
        obtain ⟨r, hr, hsub⟩ := hUo x hxU
        let δ : ℝ := min r (min x.1 (1 - x.1))
        have hδ : 0 < δ := lt_min hr (lt_min hxpos (sub_pos.mpr x.2.2))
        refine ⟨δ, hδ, fun v hv => ?_⟩
        have hv0 := abs_lt.mp (hv 0)
        have hδ1 : δ ≤ x.1 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ2 : δ ≤ 1 - x.1 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hδr : δ ≤ r := min_le_left _ _
        have hvpos : 0 < v 0 := by linarith
        have hvlt1 : v 0 < 1 := by linarith
        let y : TINT_EXA_00009_Circle := ⟨v 0, le_of_lt hvpos, hvlt1⟩
        refine ⟨y, ⟨hsub y (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (hv 0) hδr)), hvpos⟩,
          funext fun i => by rw [Fin.eq_zero i]⟩
      have h0mem : ({fun _ : Fin 1 => (0 : ℝ)} : Set (Fin 1 → ℝ)) ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
        TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox (fun _ => 0) (fun _ => 0) |> fun h => by
          have h1 : TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) = {fun _ => 0} := by
            ext v; simp only [TINT_DEF_00018_closedBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
            exact ⟨fun hv => funext fun i => le_antisymm (hv i).2 (hv i).1,
              fun hv i => by rw [hv]; exact ⟨le_rfl, le_rfl⟩⟩
          rwa [h1] at h))
      by_cases h0U : (⟨0, le_rfl, zero_lt_one⟩ : TINT_EXA_00009_Circle) ∈ U
      · have hEq : emb '' U = (emb '' { x ∈ U | 0 < x.1 }) ∪ {fun _ => 0} := by
          ext v; simp only [Set.mem_image, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hxU, rfl⟩
            by_cases hx0 : x.1 = 0
            · exact Or.inr (funext fun i => by rw [Fin.eq_zero i]; exact hx0)
            · exact Or.inl ⟨x, ⟨hxU, lt_of_le_of_ne x.2.1 (Ne.symm hx0)⟩, rfl⟩
          · rintro (⟨x, ⟨hxU, _⟩, rfl⟩ | rfl)
            · exact ⟨x, hxU, rfl⟩
            · exact ⟨⟨0, le_rfl, zero_lt_one⟩, h0U, rfl⟩
        show emb '' U ∈ (TINT_DEF_00022_lebesgueSigma 1).sets; rw [hEq]
        exact (TINT_DEF_00022_lebesgueSigma 1).union_mem
          (TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_open_mem_borel hopen_pos)) h0mem
      · have hEq : emb '' U = emb '' { x ∈ U | 0 < x.1 } := by
          ext v; simp only [Set.mem_image, Set.mem_setOf_eq]
          constructor
          · rintro ⟨x, hxU, rfl⟩
            refine ⟨x, ⟨hxU, lt_of_le_of_ne x.2.1 fun h0 =>
              h0U ((Subtype.ext h0 : (⟨0, le_rfl, zero_lt_one⟩ : TINT_EXA_00009_Circle) = x) ▸ hxU)⟩, rfl⟩
          · rintro ⟨x, ⟨hxU, _⟩, rfl⟩; exact ⟨x, hxU, rfl⟩
        show emb '' U ∈ (TINT_DEF_00022_lebesgueSigma 1).sets; rw [hEq]
        exact TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_open_mem_borel hopen_pos)
    rw [Set.image_iUnion]
    exact (TINT_DEF_00022_lebesgueMeasure 1).iUnion_disjoint (fun k => emb '' E k)
      (fun k => hemb_borel (E k) (hE k))
      (fun i j hij => Set.disjoint_image_of_injective hemb_inj (hdisj hij))

/-- `TINT-EXA-00009` (`AC_omega`, §17.6.3): Certificación directa (en `ZF + AC_omega`, sin `DC`
ni `BPI`) de que `(ℝⁿ, +)`, `((0, +∞), ·)` con `dx / x`, `(ℝ \ {0}, ·)` con `dx / |x|` y el
círculo `(𝕋, ⊕)` con `λ₁|_{[0, 1)}` son grupos LCH unimodulares con sus medidas de Haar canónicas
bi-invariantes. -/
theorem TINT_EXA_00009_canonical_unimodular_haar :
    -- (1) `(ℝⁿ, +)` con `λ_n`
    (∀ n : ℕ,
      let T := TINT_COR_00028_euclidTop n
      let lamN := TINT_COR_00028_lebesgueBorelMeasure n
      TINT_DEF_00060_IsLCH T ∧
      TINT_DEF_00061_IsRadonMeasure T lamN ∧
      (∀ v : Fin n → ℝ, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T).sets,
        lamN ((fun x => x + v) '' E) = lamN E) ∧
      lamN (TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)) = 1) ∧
    -- (2) `((0, +∞), ·)` con `dx / x`
    (TINT_DEF_00063_LCHGroup TINT_EXA_00009_posRealTopGroup ∧
     TINT_DEF_00064_IsBiInvariantHaar TINT_EXA_00009_posRealTopGroup
       TINT_EXA_00009_posRealHaarMeasure) ∧
    -- (3) `(ℝ \ {0}, ·)` con `dx / |x|`
    (TINT_DEF_00063_LCHGroup TINT_EXA_00009_nzRealTopGroup ∧
     TINT_DEF_00064_IsBiInvariantHaar TINT_EXA_00009_nzRealTopGroup
       TINT_EXA_00009_nzRealHaarMeasure) ∧
    -- (4) `(𝕋, ⊕)` compacto con `λ₁|_{[0, 1)}` de masa total `1`
    (TINT_DEF_00063_LCHGroup TINT_EXA_00009_circleTopGroup ∧
     TINT_DEF_00060_IsCompact TINT_EXA_00009_circleTopGroup.top Set.univ ∧
     TINT_DEF_00064_IsBiInvariantHaar TINT_EXA_00009_circleTopGroup
       TINT_EXA_00009_circleHaarMeasure ∧
     TINT_EXA_00009_circleHaarMeasure Set.univ = 1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `(ℝⁿ, +)`
    intro n
    refine ⟨euclidTop_isLCH n, lebesgueBorelMeasure_isRadon n,
      fun v E _ => lebesgueOuterVal_translate v E, ?_⟩
    change (TINT_PRO_00027_lebesgueOuter n) (TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)) = 1
    rw [TINT_THM_00025_box_vol.1 (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)]
    simp; rfl
  · -- (2) `((0, +∞), ·)`
    have hPo : (TINT_COR_00028_euclidTop 1).IsOpen { x : Fin 1 → ℝ | 0 < x 0 } :=
      fun x hx => ⟨x 0, hx, fun y hy => by
        have hx0 : 0 < x 0 := hx
        show 0 < y 0; linarith [(abs_lt.mp (hy 0)).1]⟩
    have hLCH : TINT_DEF_00063_LCHGroup TINT_EXA_00009_posRealTopGroup :=
      openSubspaceTop_isLCH (TINT_COR_00028_euclidTop 1) (euclidTop_isLCH 1) hPo
    have h2nd : TINT_DEF_00060_IsSecondCountable TINT_EXA_00009_posRealTopGroup.top :=
      openSubspaceTop_isSecondCountable (TINT_COR_00028_euclidTop 1) (euclidTop_isSecondCountable 1) _
    let μ := TINT_EXA_00009_posRealHaarMeasure
    have hR1 : ∀ K : Set TINT_EXA_00009_PosReal,
        TINT_DEF_00060_IsCompact TINT_EXA_00009_posRealTopGroup.top K → μ K < posInf := by
      intro K hKc
      by_cases hKne : K.Nonempty
      · have hcont_coord : TINT_DEF_00060_IsContinuousReal TINT_EXA_00009_posRealTopGroup.top
            (fun x : TINT_EXA_00009_PosReal => x.1 0) := by
          rw [isContinuousReal_iff_nhds]
          intro x ε hε
          exact ⟨Subtype.val ⁻¹' TINT_DEF_00008_ballInf x.1 ε, ⟨_, isOpenN_ballInf _ _, rfl⟩,
            fun i => by simpa using hε, fun y hy => hy 0⟩
        obtain ⟨xmin, hxminK, hxmin_le⟩ :=
          ((TINT_PRO_00070_compact_closed_and_extrema TINT_EXA_00009_posRealTopGroup.top).2.2
            hKc hKne hcont_coord).1
        let m : ℝ := xmin.1 0
        have hmpos : 0 < m := xmin.2
        have hKc1 : TINT_DEF_00060_IsCompact (TINT_COR_00028_euclidTop 1) (Subtype.val '' K) :=
          isCompact_image_of_continuous (openSubspaceTop_val_cont _ _) hKc
        have hlam_fin : (TINT_COR_00028_lebesgueBorelMeasure 1) (Subtype.val '' K) < posInf :=
          (lebesgueBorelMeasure_isRadon 1).1 _ hKc1
        have hdom : ∀ x : Fin 1 → ℝ,
            (if 0 < x 0 then ofReal (x 0)⁻¹ else 0) * TINT_DEF_00024_nnIndicator (Subtype.val '' K) x ≤
            ofReal m⁻¹ * TINT_DEF_00024_nnIndicator (Subtype.val '' K) x := by
          intro x
          by_cases hxK : x ∈ Subtype.val '' K
          · obtain ⟨z, hzK, rfl⟩ := hxK
            have hz : z.1 ∈ Subtype.val '' K := ⟨z, hzK, rfl⟩
            rw [TINT_DEF_00024_nnIndicator, if_pos hz, if_pos z.2, mul_one, mul_one,
              ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt z.2)),
              ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hmpos))]
            exact inv_anti₀ hmpos (hxmin_le z hzK)
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hxK, mul_zero]; exact le_rfl
        have hle := (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ _).1 hdom
        have hKc1_mem := isCompact_mem_borelSigmaTop (TINT_COR_00028_euclidTop 1) (euclidTop_isLCH 1).1 hKc1
        have hind : TINT_DEF_00026_nnIntegral (TINT_COR_00028_lebesgueBorelMeasure 1)
            (fun x => ofReal m⁻¹ * TINT_DEF_00024_nnIndicator (Subtype.val '' K) x) =
            ofReal m⁻¹ * (TINT_COR_00028_lebesgueBorelMeasure 1) (Subtype.val '' K) := by
          rw [(TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.1
            m⁻¹ (inv_nonneg.mpr (le_of_lt hmpos))]
          congr 1
          let sK : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1)) := {
            toFun := TINT_DEF_00024_indicator (Subtype.val '' K)
            nonneg := indicator_nonneg _
            measurable := realMeasurable_indicator hKc1_mem
            finite_range := Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) (by
              rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp)
          }
          have hEqs : TINT_DEF_00024_nnIndicator (Subtype.val '' K) = sK.toNNFun := by
            funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sK,
              TINT_DEF_00024_indicator]; split_ifs <;> rfl
          rw [hEqs, TINT_PRO_00032_consistent_simple,
            TINT_PRO_00031_repr_independent _ sK ({0} : Finset ℕ) (fun _ => 1) (fun _ => Subtype.val '' K)
              (fun _ _ => zero_le_one) (fun _ _ => hKc1_mem) (fun x => by simp [sK]),
            Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
          change (1 : TINT_DEF_00015_NNExtReal) * _ = _; exact one_mul _
        rw [hind] at hle
        exact lt_of_le_of_lt hle (mul_lt_posInf (ofReal_lt_posInf _) hlam_fin)
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne, μ.empty, zero_def]
        exact finite_lt_posInf 0 le_rfl
    haveI : Nonempty TINT_EXA_00009_PosReal := ⟨1⟩
    have hRad : TINT_DEF_00061_IsRadonMeasure TINT_EXA_00009_posRealTopGroup.top μ :=
      (TINT_THM_00085_secondCountable_auto_radon TINT_EXA_00009_posRealTopGroup.top hLCH h2nd μ hR1).2.1
    have hne : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_posRealTopGroup.top).sets, μ E ≠ 0 := by
      let B : Set (Fin 1 → ℝ) := TINT_DEF_00018_closedBox (fun _ => 1) (fun _ => 2)
      let E : Set TINT_EXA_00009_PosReal := Subtype.val ⁻¹' B
      have hBmem : B ∈ (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1)).sets :=
        TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
      have hEmem : E ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_posRealTopGroup.top).sets :=
        openSubspaceTop_borel_preimage _ _ hBmem
      have himB : Subtype.val '' E = B := by
        ext x; simp only [E, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, by linarith [(hx 0).1]⟩, hx, rfl⟩⟩
      refine ⟨E, hEmem, ?_⟩
      intro h0
      have hlb : ∀ x : Fin 1 → ℝ,
          ofReal (1 / 2 : ℝ) * TINT_DEF_00024_nnIndicator B x ≤
          (if 0 < x 0 then ofReal (x 0)⁻¹ else 0) * TINT_DEF_00024_nnIndicator (Subtype.val '' E) x := by
        intro x; rw [himB]
        by_cases hxB : x ∈ B
        · have hx1 : 1 ≤ x 0 := (hxB 0).1
          have hx2 : x 0 ≤ 2 := (hxB 0).2
          have hxpos : 0 < x 0 := by linarith
          simp only [TINT_DEF_00024_nnIndicator, if_pos hxB, if_pos hxpos, mul_one]
          rw [ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hxpos))]
          show (1 / 2 : ℝ) ≤ (x 0)⁻¹
          have : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          rw [this]; exact inv_anti₀ hxpos hx2
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hxB, mul_zero]; exact le_rfl
      have hle := (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ _).1 hlb
      change _ ≤ μ E at hle; rw [h0] at hle
      have hBvol : (TINT_COR_00028_lebesgueBorelMeasure 1) B = 1 := by
        change (TINT_PRO_00027_lebesgueOuter 1) B = 1
        rw [TINT_THM_00025_box_vol.1 (fun _ => 1) (fun _ => 2) (fun _ => by norm_num)]
        simp; exact ext_finite (by norm_num)
      have hval : TINT_DEF_00026_nnIntegral (TINT_COR_00028_lebesgueBorelMeasure 1)
          (fun x => ofReal (1 / 2 : ℝ) * TINT_DEF_00024_nnIndicator B x) = ofReal (1 / 2 : ℝ) := by
        rw [(TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.1
          (1 / 2) (by norm_num)]
        let sB : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1)) := {
          toFun := TINT_DEF_00024_indicator B
          nonneg := indicator_nonneg _
          measurable := realMeasurable_indicator hBmem
          finite_range := Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) (by
            rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp)
        }
        have hEqs : TINT_DEF_00024_nnIndicator B = sB.toNNFun := by
          funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sB,
            TINT_DEF_00024_indicator]; split_ifs <;> rfl
        rw [hEqs, TINT_PRO_00032_consistent_simple,
          TINT_PRO_00031_repr_independent _ sB ({0} : Finset ℕ) (fun _ => 1) (fun _ => B)
            (fun _ _ => zero_le_one) (fun _ _ => hBmem) (fun x => by simp [sB]),
          Finset.sum_singleton, ofReal_of_nonneg zero_le_one, hBvol]
        change ofReal (1 / 2) * ((1 : TINT_DEF_00015_NNExtReal) * 1) = ofReal (1 / 2)
        rw [one_mul, mul_one]
      rw [hval, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), zero_def] at hle
      have : (1 / 2 : ℝ) ≤ 0 := hle; linarith
    have hinvL : ∀ a : TINT_EXA_00009_PosReal,
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_posRealTopGroup.top).sets,
        μ (TINT_DEF_00063_leftMulSet a E) = μ E := by
      intro a E _
      have him : Subtype.val '' TINT_DEF_00063_leftMulSet a E =
          (fun x : Fin 1 → ℝ => fun _ => a.1 0 * x 0) '' (Subtype.val '' E) := by
        ext v; simp only [Set.mem_image, TINT_DEF_00063_leftMulSet]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨a * y, ⟨y, hy, rfl⟩, rfl⟩
      let g : (Fin 1 → ℝ) → TINT_DEF_00015_NNExtReal := fun x =>
        (if 0 < x 0 then ofReal (x 0)⁻¹ else 0) *
          TINT_DEF_00024_nnIndicator (Subtype.val '' TINT_DEF_00063_leftMulSet a E) x
      have hsc := nnIntegral_scale1D (a.1 0) (ne_of_gt a.2) g
      have hg_shift : (fun x : Fin 1 → ℝ => g (fun _ => a.1 0 * x 0)) =
          fun x => ofReal (a.1 0)⁻¹ *
            ((if 0 < x 0 then ofReal (x 0)⁻¹ else 0) *
              TINT_DEF_00024_nnIndicator (Subtype.val '' E) x) := by
        funext x
        dsimp only [g]
        rw [him]
        have hmem_iff : (fun _ : Fin 1 => a.1 0 * x 0) ∈
            (fun y : Fin 1 → ℝ => fun _ => a.1 0 * y 0) '' (Subtype.val '' E) ↔
            x ∈ Subtype.val '' E := by
          constructor
          · rintro ⟨y, hy, hEq⟩
            have h0 : a.1 0 * y 0 = a.1 0 * x 0 := congrFun hEq 0
            have hyx : y = x := funext fun i => by
              rw [Fin.eq_zero i]; exact mul_left_cancel₀ (ne_of_gt a.2) h0
            rwa [← hyx]
          · intro hx; exact ⟨x, hx, rfl⟩
        have hpos_iff : 0 < a.1 0 * x 0 ↔ 0 < x 0 := mul_pos_iff_of_pos_left a.2
        by_cases hx : 0 < x 0
        · rw [if_pos (hpos_iff.mpr hx), if_pos hx]
          by_cases hxE : x ∈ Subtype.val '' E
          · simp only [TINT_DEF_00024_nnIndicator, if_pos (hmem_iff.mpr hxE), if_pos hxE, mul_one]
            rw [ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt (hpos_iff.mpr hx))),
              ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt a.2)),
              ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hx)), finite_mul_finite]
            exact ext_finite (mul_inv (a.1 0) (x 0))
          · simp only [TINT_DEF_00024_nnIndicator, if_neg (mt hmem_iff.mp hxE), if_neg hxE, mul_zero]
        · rw [if_neg (mt hpos_iff.mp hx), if_neg hx, zero_mul, zero_mul, mul_zero]
      rw [hg_shift, (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.1
        (a.1 0)⁻¹ (inv_nonneg.mpr (le_of_lt a.2)), abs_of_pos a.2] at hsc
      have hm := congrArg (ofReal (a.1 0) * ·) hsc
      have hmul_inv : ofReal (a.1 0) * ofReal (a.1 0)⁻¹ = 1 := by
        rw [ofReal_of_nonneg (le_of_lt a.2), ofReal_of_nonneg (le_of_lt (inv_pos.mpr a.2)),
          finite_mul_finite]
        exact ext_finite (mul_inv_cancel₀ (ne_of_gt a.2))
      rw [← mul_assoc, ← mul_assoc, hmul_inv, one_mul, one_mul] at hm
      exact hm.symm
    have hL : TINT_DEF_00064_IsLeftHaarMeasure TINT_EXA_00009_posRealTopGroup μ := ⟨hRad, hne, hinvL⟩
    have hR : TINT_DEF_00064_IsRightHaarMeasure TINT_EXA_00009_posRealTopGroup μ :=
      ⟨hRad, hne, fun a E hE => by
        have hEq : TINT_DEF_00063_rightMulSet E a = TINT_DEF_00063_leftMulSet a E := by
          ext z; simp [TINT_DEF_00063_rightMulSet, TINT_DEF_00063_leftMulSet, mul_comm]
        rw [hEq]; exact hinvL a E hE⟩
    exact ⟨hLCH, hL, hR⟩
  · -- (3) `(ℝ \ {0}, ·)`
    have hPo : (TINT_COR_00028_euclidTop 1).IsOpen { x : Fin 1 → ℝ | x 0 ≠ 0 } :=
      fun x hx => ⟨|x 0|, abs_pos.mpr hx, fun y hy => by
        intro hy0; have := hy 0; rw [hy0, zero_sub, abs_neg] at this; exact lt_irrefl _ this⟩
    have hLCH : TINT_DEF_00063_LCHGroup TINT_EXA_00009_nzRealTopGroup :=
      openSubspaceTop_isLCH (TINT_COR_00028_euclidTop 1) (euclidTop_isLCH 1) hPo
    have h2nd : TINT_DEF_00060_IsSecondCountable TINT_EXA_00009_nzRealTopGroup.top :=
      openSubspaceTop_isSecondCountable (TINT_COR_00028_euclidTop 1) (euclidTop_isSecondCountable 1) _
    let μ := TINT_EXA_00009_nzRealHaarMeasure
    have hR1 : ∀ K : Set TINT_EXA_00009_NZReal,
        TINT_DEF_00060_IsCompact TINT_EXA_00009_nzRealTopGroup.top K → μ K < posInf := by
      intro K hKc
      by_cases hKne : K.Nonempty
      · have hcont_abs : TINT_DEF_00060_IsContinuousReal TINT_EXA_00009_nzRealTopGroup.top
            (fun x : TINT_EXA_00009_NZReal => |x.1 0|) := by
          rw [isContinuousReal_iff_nhds]
          intro x ε hε
          refine ⟨Subtype.val ⁻¹' TINT_DEF_00008_ballInf x.1 ε, ⟨_, isOpenN_ballInf _ _, rfl⟩,
            fun i => by simpa using hε, fun y hy =>
              lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) (hy 0)⟩
        obtain ⟨xmin, hxminK, hxmin_le⟩ :=
          ((TINT_PRO_00070_compact_closed_and_extrema TINT_EXA_00009_nzRealTopGroup.top).2.2
            hKc hKne hcont_abs).1
        let m : ℝ := |xmin.1 0|
        have hmpos : 0 < m := abs_pos.mpr xmin.2
        have hKc1 : TINT_DEF_00060_IsCompact (TINT_COR_00028_euclidTop 1) (Subtype.val '' K) :=
          isCompact_image_of_continuous (openSubspaceTop_val_cont _ _) hKc
        have hlam_fin : (TINT_COR_00028_lebesgueBorelMeasure 1) (Subtype.val '' K) < posInf :=
          (lebesgueBorelMeasure_isRadon 1).1 _ hKc1
        have hdom : ∀ x : Fin 1 → ℝ,
            (if x 0 ≠ 0 then ofReal |x 0|⁻¹ else 0) * TINT_DEF_00024_nnIndicator (Subtype.val '' K) x ≤
            ofReal m⁻¹ * TINT_DEF_00024_nnIndicator (Subtype.val '' K) x := by
          intro x
          by_cases hxK : x ∈ Subtype.val '' K
          · obtain ⟨z, hzK, rfl⟩ := hxK
            have hz : z.1 ∈ Subtype.val '' K := ⟨z, hzK, rfl⟩
            rw [TINT_DEF_00024_nnIndicator, if_pos hz, if_pos z.2, mul_one, mul_one,
              ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
              ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hmpos))]
            exact inv_anti₀ hmpos (hxmin_le z hzK)
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hxK, mul_zero]; exact le_rfl
        have hle := (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ _).1 hdom
        have hKc1_mem := isCompact_mem_borelSigmaTop (TINT_COR_00028_euclidTop 1) (euclidTop_isLCH 1).1 hKc1
        have hind : TINT_DEF_00026_nnIntegral (TINT_COR_00028_lebesgueBorelMeasure 1)
            (fun x => ofReal m⁻¹ * TINT_DEF_00024_nnIndicator (Subtype.val '' K) x) =
            ofReal m⁻¹ * (TINT_COR_00028_lebesgueBorelMeasure 1) (Subtype.val '' K) := by
          rw [(TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.1
            m⁻¹ (inv_nonneg.mpr (le_of_lt hmpos))]
          congr 1
          let sK : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1)) := {
            toFun := TINT_DEF_00024_indicator (Subtype.val '' K)
            nonneg := indicator_nonneg _
            measurable := realMeasurable_indicator hKc1_mem
            finite_range := Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) (by
              rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp)
          }
          have hEqs : TINT_DEF_00024_nnIndicator (Subtype.val '' K) = sK.toNNFun := by
            funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sK,
              TINT_DEF_00024_indicator]; split_ifs <;> rfl
          rw [hEqs, TINT_PRO_00032_consistent_simple,
            TINT_PRO_00031_repr_independent _ sK ({0} : Finset ℕ) (fun _ => 1) (fun _ => Subtype.val '' K)
              (fun _ _ => zero_le_one) (fun _ _ => hKc1_mem) (fun x => by simp [sK]),
            Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
          change (1 : TINT_DEF_00015_NNExtReal) * _ = _; exact one_mul _
        rw [hind] at hle
        exact lt_of_le_of_lt hle (mul_lt_posInf (ofReal_lt_posInf _) hlam_fin)
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne, μ.empty, zero_def]
        exact finite_lt_posInf 0 le_rfl
    haveI : Nonempty TINT_EXA_00009_NZReal := ⟨1⟩
    have hRad : TINT_DEF_00061_IsRadonMeasure TINT_EXA_00009_nzRealTopGroup.top μ :=
      (TINT_THM_00085_secondCountable_auto_radon TINT_EXA_00009_nzRealTopGroup.top hLCH h2nd μ hR1).2.1
    have hne : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_nzRealTopGroup.top).sets, μ E ≠ 0 := by
      let B : Set (Fin 1 → ℝ) := TINT_DEF_00018_closedBox (fun _ => 1) (fun _ => 2)
      let E : Set TINT_EXA_00009_NZReal := Subtype.val ⁻¹' B
      have hBmem : B ∈ (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1)).sets :=
        TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
      have hEmem : E ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_nzRealTopGroup.top).sets :=
        openSubspaceTop_borel_preimage _ _ hBmem
      have himB : Subtype.val '' E = B := by
        ext x; simp only [E, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, by linarith [(hx 0).1]⟩, hx, rfl⟩⟩
      refine ⟨E, hEmem, ?_⟩
      intro h0
      have hlb : ∀ x : Fin 1 → ℝ,
          ofReal (1 / 2 : ℝ) * TINT_DEF_00024_nnIndicator B x ≤
          (if x 0 ≠ 0 then ofReal |x 0|⁻¹ else 0) * TINT_DEF_00024_nnIndicator (Subtype.val '' E) x := by
        intro x; rw [himB]
        by_cases hxB : x ∈ B
        · have hx1 : 1 ≤ x 0 := (hxB 0).1
          have hx2 : x 0 ≤ 2 := (hxB 0).2
          have hxpos : 0 < x 0 := by linarith
          simp only [TINT_DEF_00024_nnIndicator, if_pos hxB, if_pos (ne_of_gt hxpos), mul_one, abs_of_pos hxpos]
          rw [ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hxpos))]
          show (1 / 2 : ℝ) ≤ (x 0)⁻¹
          have : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
          rw [this]; exact inv_anti₀ hxpos hx2
        · simp only [TINT_DEF_00024_nnIndicator, if_neg hxB, mul_zero]; exact le_rfl
      have hle := (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ _).1 hlb
      change _ ≤ μ E at hle; rw [h0] at hle
      have hBvol : (TINT_COR_00028_lebesgueBorelMeasure 1) B = 1 := by
        change (TINT_PRO_00027_lebesgueOuter 1) B = 1
        rw [TINT_THM_00025_box_vol.1 (fun _ => 1) (fun _ => 2) (fun _ => by norm_num)]
        simp; exact ext_finite (by norm_num)
      have hval : TINT_DEF_00026_nnIntegral (TINT_COR_00028_lebesgueBorelMeasure 1)
          (fun x => ofReal (1 / 2 : ℝ) * TINT_DEF_00024_nnIndicator B x) = ofReal (1 / 2 : ℝ) := by
        rw [(TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.1
          (1 / 2) (by norm_num)]
        let sB : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 1)) := {
          toFun := TINT_DEF_00024_indicator B
          nonneg := indicator_nonneg _
          measurable := realMeasurable_indicator hBmem
          finite_range := Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) (by
            rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp)
        }
        have hEqs : TINT_DEF_00024_nnIndicator B = sB.toNNFun := by
          funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sB,
            TINT_DEF_00024_indicator]; split_ifs <;> rfl
        rw [hEqs, TINT_PRO_00032_consistent_simple,
          TINT_PRO_00031_repr_independent _ sB ({0} : Finset ℕ) (fun _ => 1) (fun _ => B)
            (fun _ _ => zero_le_one) (fun _ _ => hBmem) (fun x => by simp [sB]),
          Finset.sum_singleton, ofReal_of_nonneg zero_le_one, hBvol]
        change ofReal (1 / 2) * ((1 : TINT_DEF_00015_NNExtReal) * 1) = ofReal (1 / 2)
        rw [one_mul, mul_one]
      rw [hval, ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), zero_def] at hle
      have : (1 / 2 : ℝ) ≤ 0 := hle; linarith
    have hinvL : ∀ a : TINT_EXA_00009_NZReal,
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TINT_EXA_00009_nzRealTopGroup.top).sets,
        μ (TINT_DEF_00063_leftMulSet a E) = μ E := by
      intro a E _
      have him : Subtype.val '' TINT_DEF_00063_leftMulSet a E =
          (fun x : Fin 1 → ℝ => fun _ => a.1 0 * x 0) '' (Subtype.val '' E) := by
        ext v; simp only [Set.mem_image, TINT_DEF_00063_leftMulSet]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨a * y, ⟨y, hy, rfl⟩, rfl⟩
      let g : (Fin 1 → ℝ) → TINT_DEF_00015_NNExtReal := fun x =>
        (if x 0 ≠ 0 then ofReal |x 0|⁻¹ else 0) *
          TINT_DEF_00024_nnIndicator (Subtype.val '' TINT_DEF_00063_leftMulSet a E) x
      have hsc := nnIntegral_scale1D (a.1 0) a.2 g
      have hg_shift : (fun x : Fin 1 → ℝ => g (fun _ => a.1 0 * x 0)) =
          fun x => ofReal |a.1 0|⁻¹ *
            ((if x 0 ≠ 0 then ofReal |x 0|⁻¹ else 0) *
              TINT_DEF_00024_nnIndicator (Subtype.val '' E) x) := by
        funext x
        dsimp only [g]; rw [him]
        have hmem_iff : (fun _ : Fin 1 => a.1 0 * x 0) ∈
            (fun y : Fin 1 → ℝ => fun _ => a.1 0 * y 0) '' (Subtype.val '' E) ↔
            x ∈ Subtype.val '' E := by
          constructor
          · rintro ⟨y, hy, hEq⟩
            have h0 : a.1 0 * y 0 = a.1 0 * x 0 := congrFun hEq 0
            have hyx : y = x := funext fun i => by rw [Fin.eq_zero i]; exact mul_left_cancel₀ a.2 h0
            rwa [← hyx]
          · intro hx; exact ⟨x, hx, rfl⟩
        by_cases hx : x 0 ≠ 0
        · rw [if_pos (mul_ne_zero a.2 hx), if_pos hx]
          by_cases hxE : x ∈ Subtype.val '' E
          · simp only [TINT_DEF_00024_nnIndicator, if_pos (hmem_iff.mpr hxE), if_pos hxE, mul_one]
            rw [ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
              ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
              ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg _)), finite_mul_finite]
            exact ext_finite (by rw [abs_mul, mul_inv])
          · simp only [TINT_DEF_00024_nnIndicator, if_neg (mt hmem_iff.mp hxE), if_neg hxE, mul_zero]
        · push Not at hx
          rw [if_neg (by simp [hx]), if_neg (by simp [hx]), zero_mul, zero_mul, mul_zero]
      rw [hg_shift, (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 1) _ (fun _ => 0)).2.2.1
        |a.1 0|⁻¹ (inv_nonneg.mpr (abs_nonneg _))] at hsc
      have hm := congrArg (ofReal |a.1 0| * ·) hsc
      have hmul_inv : ofReal |a.1 0| * ofReal |a.1 0|⁻¹ = 1 := by
        rw [ofReal_of_nonneg (abs_nonneg _), ofReal_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
          finite_mul_finite]
        exact ext_finite (mul_inv_cancel₀ (abs_ne_zero.mpr a.2))
      rw [← mul_assoc, ← mul_assoc, hmul_inv, one_mul, one_mul] at hm
      exact hm.symm
    have hL : TINT_DEF_00064_IsLeftHaarMeasure TINT_EXA_00009_nzRealTopGroup μ := ⟨hRad, hne, hinvL⟩
    have hR : TINT_DEF_00064_IsRightHaarMeasure TINT_EXA_00009_nzRealTopGroup μ :=
      ⟨hRad, hne, fun a E hE => by
        have hEq : TINT_DEF_00063_rightMulSet E a = TINT_DEF_00063_leftMulSet a E := by
          ext z; simp [TINT_DEF_00063_rightMulSet, TINT_DEF_00063_leftMulSet, mul_comm]
        rw [hEq]; exact hinvL a E hE⟩
    exact ⟨hLCH, hL, hR⟩
  · -- (4) `(𝕋, ⊕)` compacto con `λ₁|_{[0, 1)}`
    let TG := TINT_EXA_00009_circleTopGroup
    let μ := TINT_EXA_00009_circleHaarMeasure
    -- Compacidad de `𝕋`: imagen continua de `[0, 1]` compacto en `ℝ¹`
    let proj : (Fin 1 → ℝ) → TINT_EXA_00009_Circle := fun v =>
      if h : 0 ≤ v 0 ∧ v 0 < 1 then ⟨v 0, h.1, h.2⟩ else ⟨0, le_rfl, zero_lt_one⟩
    have hcomp_univ : TINT_DEF_00060_IsCompact TG.top Set.univ := by
      let I01 : Set (Fin 1 → ℝ) := TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)
      have hI01c : TINT_DEF_00060_IsCompact (TINT_COR_00028_euclidTop 1) I01 :=
        (TINT_THM_00023_heine_borel I01).mpr ⟨isClosedN_closedBox _ _, ⟨2, by norm_num, fun x hx i => by
          rw [abs_le]; constructor <;> linarith [(hx i).1, (hx i).2]⟩⟩
      intro 𝒰 h𝒰 hcov
      let 𝒱 : Set (Set (Fin 1 → ℝ)) :=
        { V | (TINT_COR_00028_euclidTop 1).IsOpen V ∧ ∃ U ∈ 𝒰, ∀ x ∈ V ∩ I01, proj x ∈ U }
      have hI01cov : I01 ⊆ ⋃₀ 𝒱 := by
        intro x hxI
        obtain ⟨U, hU, hxU⟩ := hcov (Set.mem_univ (proj x))
        obtain ⟨r, hr, hsub⟩ := h𝒰 U hU (proj x) hxU
        refine ⟨TINT_DEF_00008_ballInf x r, ⟨isOpenN_ballInf x r, U, hU, fun y ⟨hyB, hyI⟩ => ?_⟩,
          fun i => by simpa using hr⟩
        apply hsub
        have hy0 : |y 0 - x 0| < r := hyB 0
        have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hxI 0
        have hyI0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hyI 0
        by_cases hx1 : x 0 < 1 <;> by_cases hy1 : y 0 < 1
        · have hpx : proj x = ⟨x 0, hx0.1, hx1⟩ := by dsimp only [proj]; rw [dif_pos ⟨hx0.1, hx1⟩]
          have hpy : proj y = ⟨y 0, hyI0.1, hy1⟩ := by dsimp only [proj]; rw [dif_pos ⟨hyI0.1, hy1⟩]
          rw [hpx, hpy]
          exact lt_of_le_of_lt (min_le_left _ _) hy0
        · have hy_eq : y 0 = 1 := le_antisymm hyI0.2 (not_lt.mp hy1)
          have hpx : proj x = ⟨x 0, hx0.1, hx1⟩ := by dsimp only [proj]; rw [dif_pos ⟨hx0.1, hx1⟩]
          have hpy : proj y = ⟨0, le_rfl, zero_lt_one⟩ := by dsimp only [proj]; rw [dif_neg (fun h => hy1 h.2)]
          rw [hpx, hpy]; unfold circleDist
          have h1 : 1 - |(0 : ℝ) - x 0| = 1 - x 0 := by rw [zero_sub, abs_neg, abs_of_nonneg hx0.1]
          have h2 : |y 0 - x 0| = 1 - x 0 := by rw [hy_eq, abs_of_nonneg (by linarith)]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · have hx_eq : x 0 = 1 := le_antisymm hx0.2 (not_lt.mp hx1)
          have hpx : proj x = ⟨0, le_rfl, zero_lt_one⟩ := by dsimp only [proj]; rw [dif_neg (fun h => hx1 h.2)]
          have hpy : proj y = ⟨y 0, hyI0.1, hy1⟩ := by dsimp only [proj]; rw [dif_pos ⟨hyI0.1, hy1⟩]
          rw [hpx, hpy]; unfold circleDist
          have h1 : 1 - |y 0 - 0| = 1 - y 0 := by rw [sub_zero, abs_of_nonneg hyI0.1]
          have h2 : |y 0 - x 0| = 1 - y 0 := by rw [hx_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · have hpx : proj x = ⟨0, le_rfl, zero_lt_one⟩ := by dsimp only [proj]; rw [dif_neg (fun h => hx1 h.2)]
          have hpy : proj y = ⟨0, le_rfl, zero_lt_one⟩ := by dsimp only [proj]; rw [dif_neg (fun h => hy1 h.2)]
          rw [hpx, hpy, circleDist_self]; exact hr
      obtain ⟨ℱ, hℱsub, hI01fin⟩ := hI01c 𝒱 (fun _ h => h.1) hI01cov
      let pick : Set (Fin 1 → ℝ) → Set TINT_EXA_00009_Circle := fun V =>
        if h : ∃ U ∈ 𝒰, ∀ x ∈ V ∩ I01, proj x ∈ U then h.choose else ∅
      refine ⟨ℱ.image pick, ?_, ?_⟩
      · intro U hU
        obtain ⟨V, hVℱ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
        have h := (hℱsub V hVℱ).2
        dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec.1
      · intro z _
        let vz : Fin 1 → ℝ := fun _ => z.1
        have hvzI : vz ∈ I01 := fun _ => ⟨z.2.1, le_of_lt z.2.2⟩
        obtain ⟨V, hVℱ, hvzV⟩ := Set.mem_iUnion₂.mp (hI01fin hvzI)
        have h := (hℱsub V hVℱ).2
        refine Set.mem_iUnion₂.mpr ⟨pick V, Finset.mem_image_of_mem pick hVℱ, ?_⟩
        dsimp only [pick]; rw [dif_pos h]
        have hproj_eq : proj vz = z := Subtype.ext (by dsimp only [proj, vz]; rw [dif_pos z.2])
        rw [← hproj_eq]; exact h.choose_spec.2 vz ⟨hvzV, hvzI⟩
    have hLCH : TINT_DEF_00063_LCHGroup TG := by
      refine ⟨?_, fun x => ⟨Set.univ, trivial, TG.top.isOpen_univ, ?_⟩⟩
      · intro x y hxy
        have hd : 0 < circleDist x y :=
          lt_of_le_of_ne (circleDist_nonneg x y) (fun h => hxy ((circleDist_eq_zero_iff x y).mp h.symm))
        let U : Set TINT_EXA_00009_Circle := { z | circleDist z x < circleDist x y / 2 }
        let V : Set TINT_EXA_00009_Circle := { z | circleDist z y < circleDist x y / 2 }
        refine ⟨U, V,
          fun u hu => ⟨circleDist x y / 2 - circleDist u x, sub_pos.mpr hu, fun z hz => by
            have := circleDist_triangle z u x; change circleDist z x < _; linarith⟩,
          fun v hv => ⟨circleDist x y / 2 - circleDist v y, sub_pos.mpr hv, fun z hz => by
            have := circleDist_triangle z v y; change circleDist z y < _; linarith⟩,
          by change circleDist x x < _; rw [circleDist_self]; exact half_pos hd,
          by change circleDist y y < _; rw [circleDist_self]; exact half_pos hd, ?_⟩
        rw [Set.disjoint_left]; intro z hzx hzy
        have hzx' : circleDist z x < circleDist x y / 2 := hzx
        have hzy' : circleDist z y < circleDist x y / 2 := hzy
        have htri := circleDist_triangle x z y
        rw [circleDist_comm x z] at htri; linarith
      · have hcl : TINT_DEF_00060_closure TG.top Set.univ = Set.univ :=
          closure_eq_of_isClosed TG.top (isClosed_univ TG.top)
        rw [hcl]; exact hcomp_univ
    have h2nd : TINT_DEF_00060_IsSecondCountable TG.top := by
      haveI : Nonempty (ℚ × ℕ) := ⟨(0, 0)⟩
      obtain ⟨f, hsurj⟩ := exists_surjective_nat (ℚ × ℕ)
      let B : ℕ → Set TINT_EXA_00009_Circle := fun k =>
        if h : 0 ≤ ((f k).1 : ℝ) ∧ ((f k).1 : ℝ) < 1 then
          { y : TINT_EXA_00009_Circle | circleDist y ⟨((f k).1 : ℝ), h.1, h.2⟩ < 1 / ((f k).2 + 1 : ℝ) }
        else ∅
      refine ⟨B, fun k => ?_, ?_⟩
      · dsimp only [B]; split_ifs with h
        · intro u hu
          refine ⟨1 / ((f k).2 + 1 : ℝ) - circleDist u ⟨_, h.1, h.2⟩, sub_pos.mpr hu, fun z hz => ?_⟩
          have := circleDist_triangle z u ⟨_, h.1, h.2⟩; change circleDist z _ < _; linarith
        · exact TG.top.isOpen_empty
      · intro U hUo x hxU
        obtain ⟨r, hr, hsub⟩ := hUo x hxU
        obtain ⟨m, hm⟩ := exists_nat_gt (2 / r)
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hrad : 1 / ((m : ℝ) + 1) < r / 2 := by
          rw [div_lt_div_iff₀ hm1 zero_lt_two, one_mul]
          have h2 : 2 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm; linarith
        let d : ℝ := min (1 / ((m : ℝ) + 1)) (1 - x.1)
        have hd : 0 < d := lt_min (by positivity) (sub_pos.mpr x.2.2)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x.1 < x.1 + d by linarith)
        have hq01 : 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 := ⟨by linarith [x.2.1], by
          have : d ≤ 1 - x.1 := min_le_right _ _; linarith⟩
        obtain ⟨k, hk⟩ := hsurj (q, m)
        refine ⟨k, ?_, ?_⟩
        · dsimp only [B]; rw [hk, dif_pos hq01]
          have hdx : circleDist x ⟨(q : ℝ), hq01.1, hq01.2⟩ < 1 / ((m : ℝ) + 1) := by
            have h1 : |x.1 - (q : ℝ)| < d := abs_lt.mpr ⟨by linarith, by linarith⟩
            have h2 : d ≤ 1 / ((m : ℝ) + 1) := min_le_left _ _
            exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le h1 h2)
          exact hdx
        · intro y hy
          dsimp only [B] at hy; rw [hk, dif_pos hq01] at hy
          have hy' : circleDist y ⟨(q : ℝ), hq01.1, hq01.2⟩ < 1 / ((m : ℝ) + 1) := hy
          apply hsub
          have h1 : circleDist x ⟨(q : ℝ), hq01.1, hq01.2⟩ < 1 / ((m : ℝ) + 1) := by
            have h1' : |x.1 - (q : ℝ)| < d := abs_lt.mpr ⟨by linarith, by linarith⟩
            exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le h1' (min_le_left _ _))
          have htri := circleDist_triangle y ⟨(q : ℝ), hq01.1, hq01.2⟩ x
          rw [circleDist_comm ⟨(q : ℝ), hq01.1, hq01.2⟩ x] at htri
          linarith
    have hμ_univ : μ Set.univ = 1 := by
      let emb : TINT_EXA_00009_Circle → (Fin 1 → ℝ) := fun x _ => x.1
      have hEq : emb '' (Set.univ : Set TINT_EXA_00009_Circle) =
          TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1) \ {fun _ => 1} := by
        ext v; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff,
          TINT_DEF_00018_closedBox, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨fun _ => ⟨x.2.1, le_of_lt x.2.2⟩, fun h => ?_⟩
          have := congrFun h 0; linarith [x.2.2]
        · rintro ⟨hv, hne⟩
          have hlt : v 0 < 1 := lt_of_le_of_ne (hv 0).2 fun h1 => hne (funext fun i => by rw [Fin.eq_zero i]; exact h1)
          exact ⟨⟨v 0, (hv 0).1, hlt⟩, funext fun i => by rw [Fin.eq_zero i]⟩
      have h10 : (TINT_PRO_00027_lebesgueOuter 1) ({fun _ => (1 : ℝ)} : Set (Fin 1 → ℝ)) = 0 := by
        have hbox : ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) =
            TINT_DEF_00018_closedBox (fun _ => 1) (fun _ => 1) := by
          ext v; simp only [Set.mem_singleton_iff, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
          exact ⟨fun hv i => by rw [hv]; exact ⟨le_rfl, le_rfl⟩,
            fun hv => funext fun i => le_antisymm (hv i).2 (hv i).1⟩
        rw [hbox, TINT_THM_00025_box_vol.1 (fun _ => 1) (fun _ => 1) (fun _ => le_rfl)]
        simp; rfl
      have hI01 : (TINT_PRO_00027_lebesgueOuter 1) (TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)) = 1 := by
        rw [TINT_THM_00025_box_vol.1 (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)]; simp; rfl
      have hpt_sub : ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) ⊆
          TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1) :=
        fun _ h i => by rw [Set.mem_singleton_iff.mp h]; exact ⟨zero_le_one, le_rfl⟩
      have hpt_mem : ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) ∈ (TINT_DEF_00022_lebesgueSigma 1).sets :=
        TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_closed_mem_borel (by
          have hbox : ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) =
              TINT_DEF_00018_closedBox (fun _ => 1) (fun _ => 1) := by
            ext v; simp only [Set.mem_singleton_iff, TINT_DEF_00018_closedBox, Set.mem_setOf_eq]
            exact ⟨fun hv i => by rw [hv]; exact ⟨le_rfl, le_rfl⟩,
              fun hv => funext fun i => le_antisymm (hv i).2 (hv i).1⟩
          rw [hbox]; exact isClosedN_closedBox _ _))
      have hI01_mem : TINT_DEF_00018_closedBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) ∈
          (TINT_DEF_00022_lebesgueSigma 1).sets :=
        TINT_THM_00025_borel_subset_lebesgue 1 (TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _))
      have hsplit := (TINT_PRO_00026_mono_and_sdiff (TINT_DEF_00022_lebesgueMeasure 1)
        hpt_mem hI01_mem hpt_sub).1
      change (TINT_PRO_00027_lebesgueOuter 1) _ =
        (TINT_PRO_00027_lebesgueOuter 1) _ + (TINT_PRO_00027_lebesgueOuter 1) _ at hsplit
      rw [hI01, h10, zero_add] at hsplit
      change (TINT_PRO_00027_lebesgueOuter 1) (emb '' Set.univ) = 1
      rw [hEq]; exact hsplit.symm
    haveI : Nonempty TINT_EXA_00009_Circle := ⟨1⟩
    have hRad : TINT_DEF_00061_IsRadonMeasure TG.top μ := by
      refine (TINT_THM_00085_secondCountable_auto_radon TG.top hLCH h2nd μ fun K _ => ?_).2.1
      have hle : μ K ≤ μ Set.univ :=
        (TINT_PRO_00027_lebesgueOuter 1).mono (Set.image_mono (Set.subset_univ K))
      rw [hμ_univ] at hle
      exact lt_of_le_of_lt hle (finite_lt_posInf 1 zero_le_one)
    have hne : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ E ≠ 0 := by
      refine ⟨Set.univ, (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem, ?_⟩
      rw [hμ_univ]; intro h0; have := finite.inj h0; norm_num at this
    have hinvL : ∀ a : TINT_EXA_00009_Circle,
        ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
        μ (TINT_DEF_00063_leftMulSet a E) = μ E := by
      intro a E hE
      let E₁ : Set TINT_EXA_00009_Circle := E ∩ { x | a.1 + x.1 < 1 }
      let E₂ : Set TINT_EXA_00009_Circle := E ∩ { x | 1 ≤ a.1 + x.1 }
      have hcut_mem : { x : TINT_EXA_00009_Circle | a.1 + x.1 < 1 } ∈
          (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
        -- `{ x | x.1 < 1 - a.1 } = { x | 0 < x.1 ∧ x.1 < 1 - a.1 } ∪ (if 0 < 1 - a.1 then {0} else ∅)`
        have hopen : TG.top.IsOpen { x : TINT_EXA_00009_Circle | 0 < x.1 ∧ a.1 + x.1 < 1 } := by
          intro x ⟨hx0, hxa⟩
          let r : ℝ := min x.1 (1 - a.1 - x.1)
          have hr : 0 < r := lt_min hx0 (by linarith)
          refine ⟨r, hr, fun y hy => ?_⟩
          have h1 : |y.1 - x.1| < r ∨ 1 - |y.1 - x.1| < r := min_lt_iff.mp hy
          rcases h1 with hlt | hlt
          · have habs := abs_lt.mp hlt
            have hr1 : r ≤ x.1 := min_le_left _ _
            have hr2 : r ≤ 1 - a.1 - x.1 := min_le_right _ _
            exact ⟨by linarith, by linarith⟩
          · have hr1 : r ≤ x.1 := min_le_left _ _
            have hr2 : r ≤ 1 - a.1 - x.1 := min_le_right _ _
            have : |y.1 - x.1| ≤ max x.1 (1 - x.1) := by
              rw [abs_le]; constructor <;>
                linarith [le_max_left x.1 (1 - x.1), le_max_right x.1 (1 - x.1), y.2.1, y.2.2]
            rcases le_total x.1 (1 - x.1) with hle | hle
            · rw [max_eq_right hle] at this; linarith
            · rw [max_eq_left hle] at this; linarith [a.2.1]
        have h0mem : ({(⟨0, le_rfl, zero_lt_one⟩ : TINT_EXA_00009_Circle)} : Set _) ∈
            (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
          isCompact_mem_borelSigmaTop TG.top hLCH.1 (isCompact_singleton TG.top _)
        have hEq : { x : TINT_EXA_00009_Circle | a.1 + x.1 < 1 } =
            { x : TINT_EXA_00009_Circle | 0 < x.1 ∧ a.1 + x.1 < 1 } ∪
              {(⟨0, le_rfl, zero_lt_one⟩ : TINT_EXA_00009_Circle)} := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · intro hxa
            by_cases hx0 : x.1 = 0
            · exact Or.inr (Subtype.ext hx0)
            · exact Or.inl ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0), hxa⟩
          · rintro (⟨_, hxa⟩ | rfl)
            · exact hxa
            · simp [a.2.2]
        rw [hEq]
        exact (TINT_DEF_00061_borelSigmaTop TG.top).union_mem
          (isOpen_mem_borelSigmaTop TG.top hopen) h0mem
      have hE₁m : E₁ ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
        (TINT_DEF_00061_borelSigmaTop TG.top).inter_mem hE hcut_mem
      have hE₂m : E₂ ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := by
        have hEq : E₂ = E \ { x | a.1 + x.1 < 1 } := by ext x; simp [E₂, not_lt]
        rw [hEq]; exact (TINT_DEF_00061_borelSigmaTop TG.top).sdiff_mem hE hcut_mem
      have hE_un : E = E₁ ∪ E₂ := by
        ext x; simp only [E₁, E₂, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
        exact ⟨fun hx => (lt_or_ge (a.1 + x.1) 1).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩),
          fun h => h.elim And.left And.left⟩
      have hE_disj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x h1 h2 => by
        have h1' : a.1 + x.1 < 1 := h1.2
        have h2' : 1 ≤ a.1 + x.1 := h2.2
        exact not_lt.mpr h2' h1'
      have haE_un : TINT_DEF_00063_leftMulSet a E =
          TINT_DEF_00063_leftMulSet a E₁ ∪ TINT_DEF_00063_leftMulSet a E₂ := by
        rw [hE_un]; exact Set.image_union _ _ _
      have haE_disj : Disjoint (TINT_DEF_00063_leftMulSet a E₁) (TINT_DEF_00063_leftMulSet a E₂) :=
        Set.disjoint_image_of_injective (fun _ _ h => mul_left_cancel h) hE_disj
      have haE₁m : TINT_DEF_00063_leftMulSet a E₁ ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
        image_mem_borelSigmaTop_homeo _ _
          ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).1
          (fun x => by group) (fun x => by group) hE₁m
      have haE₂m : TINT_DEF_00063_leftMulSet a E₂ ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
        image_mem_borelSigmaTop_homeo _ _
          ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 a⁻¹).1
          (fun x => by group) (fun x => by group) hE₂m
      have hμ_E₁ : μ (TINT_DEF_00063_leftMulSet a E₁) = μ E₁ := by
        let emb : TINT_EXA_00009_Circle → (Fin 1 → ℝ) := fun x _ => x.1
        have him : emb '' TINT_DEF_00063_leftMulSet a E₁ =
            (fun v : Fin 1 → ℝ => v + (fun _ => a.1)) '' (emb '' E₁) := by
          ext v; simp only [Set.mem_image, TINT_DEF_00063_leftMulSet]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨emb x, ⟨x, hx, rfl⟩, funext fun i => ?_⟩
            rw [Fin.eq_zero i]
            dsimp only [emb, Pi.add_apply]
            change x.1 + a.1 = (circleMul a x).1
            have hlt : a.1 + x.1 < 1 := hx.2
            rw [circleMul_val, if_pos hlt, add_comm]
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨a * x, ⟨x, hx, rfl⟩, funext fun i => ?_⟩
            rw [Fin.eq_zero i]
            dsimp only [emb, Pi.add_apply]
            change (circleMul a x).1 = x.1 + a.1
            have hlt : a.1 + x.1 < 1 := hx.2
            rw [circleMul_val, if_pos hlt, add_comm]
        change TINT_DEF_00022_lebesgueOuterVal (emb '' TINT_DEF_00063_leftMulSet a E₁) =
          TINT_DEF_00022_lebesgueOuterVal (emb '' E₁)
        rw [him, lebesgueOuterVal_translate]
      have hμ_E₂ : μ (TINT_DEF_00063_leftMulSet a E₂) = μ E₂ := by
        let emb : TINT_EXA_00009_Circle → (Fin 1 → ℝ) := fun x _ => x.1
        have him : emb '' TINT_DEF_00063_leftMulSet a E₂ =
            (fun v : Fin 1 → ℝ => v + (fun _ => a.1 - 1)) '' (emb '' E₂) := by
          ext v; simp only [Set.mem_image, TINT_DEF_00063_leftMulSet]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨emb x, ⟨x, hx, rfl⟩, funext fun i => ?_⟩
            rw [Fin.eq_zero i]
            dsimp only [emb, Pi.add_apply]
            change x.1 + (a.1 - 1) = (circleMul a x).1
            rw [circleMul_val, if_neg (not_lt.mpr hx.2)]; ring
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨a * x, ⟨x, hx, rfl⟩, funext fun i => ?_⟩
            rw [Fin.eq_zero i]
            dsimp only [emb, Pi.add_apply]
            change (circleMul a x).1 = x.1 + (a.1 - 1)
            rw [circleMul_val, if_neg (not_lt.mpr hx.2)]; ring
        change TINT_DEF_00022_lebesgueOuterVal (emb '' TINT_DEF_00063_leftMulSet a E₂) =
          TINT_DEF_00022_lebesgueOuterVal (emb '' E₂)
        rw [him, lebesgueOuterVal_translate]
      have hadd_bin : ∀ A B : Set TINT_EXA_00009_Circle,
          A ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
          B ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
          Disjoint A B → μ (A ∪ B) = μ A + μ B := by
        intro A B hAm hBm hdisj
        let seq : ℕ → Set TINT_EXA_00009_Circle := fun k => if k = 0 then A else if k = 1 then B else ∅
        have hseq_m : ∀ k, seq k ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets := fun k => by
          rcases k with _ | _ | k
          · exact hAm
          · exact hBm
          · exact (TINT_DEF_00061_borelSigmaTop TG.top).empty_mem
        have hseq_d : Pairwise fun i j => Disjoint (seq i) (seq j) := by
          intro i j hij
          rcases i with _ | _ | i <;> rcases j with _ | _ | j
          · exact False.elim (hij rfl)
          · exact hdisj
          · simp [seq]
          · exact hdisj.symm
          · exact False.elim (hij rfl)
          · simp [seq]
          · simp [seq]
          · simp [seq]
          · simp [seq]
        have hu : (⋃ k, seq k) = A ∪ B := by
          ext x; simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨k, hk⟩
            rcases k with _ | _ | k
            · exact Or.inl hk
            · exact Or.inr hk
            · exact False.elim hk
          · rintro (hA | hB)
            · exact ⟨0, hA⟩
            · exact ⟨1, hB⟩
        rw [← hu, μ.iUnion_disjoint seq hseq_m hseq_d,
          extSeries_eq_finset_sum_of_vanish (m := 2) (fun k hk => by
            dsimp only [seq]; rw [if_neg (by omega), if_neg (by omega)]; exact μ.empty)]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        rfl
      rw [haE_un, hadd_bin _ _ haE₁m haE₂m haE_disj, hμ_E₁, hμ_E₂,
        ← hadd_bin _ _ hE₁m hE₂m hE_disj, ← hE_un]
    have hL : TINT_DEF_00064_IsLeftHaarMeasure TG μ := ⟨hRad, hne, hinvL⟩
    have hR : TINT_DEF_00064_IsRightHaarMeasure TG μ :=
      ⟨hRad, hne, fun a E hE => by
        have hEq : TINT_DEF_00063_rightMulSet E a = TINT_DEF_00063_leftMulSet a E := by
          ext z; simp [TINT_DEF_00063_rightMulSet, TINT_DEF_00063_leftMulSet, mul_comm]
        rw [hEq]; exact hinvL a E hE⟩
    exact ⟨hLCH, hcomp_univ, ⟨hL, hR⟩, hμ_univ⟩

/-! ### `TINT-CEX-00040` (§17.6.4, `DC`): El grupo afín `Aff⁺(ℝ)` (no unimodular) -/

/-- `TINT-CEX-00040`: El grupo afín de la recta `Aff⁺(ℝ) = { (a, b) ∈ ℝ² : a > 0 }` con ley
`(a₁, b₁) · (a₂, b₂) = (a₁ a₂, a₁ b₂ + b₁)`. -/
abbrev TINT_CEX_00040_AffPos := { p : Fin 2 → ℝ // 0 < p 0 }

def affMul (p q : TINT_CEX_00040_AffPos) : TINT_CEX_00040_AffPos :=
  ⟨![p.1 0 * q.1 0, p.1 0 * q.1 1 + p.1 1], mul_pos p.2 q.2⟩

noncomputable def affInv (p : TINT_CEX_00040_AffPos) : TINT_CEX_00040_AffPos :=
  ⟨![(p.1 0)⁻¹, -(p.1 0)⁻¹ * p.1 1], inv_pos.mpr p.2⟩

noncomputable instance : Group TINT_CEX_00040_AffPos where
  mul := affMul
  one := ⟨![1, 0], zero_lt_one⟩
  inv := affInv
  mul_assoc p q r := Subtype.ext (funext fun i => by
    change (affMul (affMul p q) r).1 i = (affMul p (affMul q r)).1 i
    fin_cases i
    · simp [affMul]; ring
    · simp [affMul]; ring)
  one_mul p := Subtype.ext (funext fun i => by
    change (affMul ⟨![1, 0], zero_lt_one⟩ p).1 i = p.1 i
    fin_cases i <;> simp [affMul])
  mul_one p := Subtype.ext (funext fun i => by
    change (affMul p ⟨![1, 0], zero_lt_one⟩).1 i = p.1 i
    fin_cases i <;> simp [affMul])
  inv_mul_cancel p := Subtype.ext (funext fun i => by
    change (affMul (affInv p) p).1 i = (![1, 0] : Fin 2 → ℝ) i
    fin_cases i
    · simp [affMul, affInv, inv_mul_cancel₀ (ne_of_gt p.2)]
    · simp [affMul, affInv])

/-- `TINT-CEX-00040`: Grupo topológico LCH `Aff⁺(ℝ)`. -/
def TINT_CEX_00040_affPosTopGroup : TINT_DEF_00063_TopGroup TINT_CEX_00040_AffPos where
  top := openSubspaceTop (TINT_COR_00028_euclidTop 2) (fun p : Fin 2 → ℝ => 0 < p 0)
  mul_continuous := by
    rintro W ⟨O, hOo, rfl⟩ ⟨p, q⟩ hpq
    obtain ⟨r, hr, hsub⟩ := hOo _ hpq
    let M : ℝ := |p.1 0| + |q.1 0| + |q.1 1| + 2
    let δ : ℝ := min 1 (r / (2 * M))
    have hδ : 0 < δ := lt_min zero_lt_one (by dsimp only [M]; positivity)
    refine ⟨Subtype.val ⁻¹' TINT_DEF_00008_ballInf p.1 δ,
      Subtype.val ⁻¹' TINT_DEF_00008_ballInf q.1 δ,
      ⟨_, isOpenN_ballInf _ _, rfl⟩, ⟨_, isOpenN_ballInf _ _, rfl⟩,
      fun i => by simpa using hδ, fun i => by simpa using hδ, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    apply hsub
    have hu0 : |u.1 0 - p.1 0| < δ := hu 0
    have hu1 : |u.1 1 - p.1 1| < δ := hu 1
    have hv0 : |v.1 0 - q.1 0| < δ := hv 0
    have hv1 : |v.1 1 - q.1 1| < δ := hv 1
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδr : δ ≤ r / (2 * M) := min_le_right _ _
    have hu_le : |u.1 0| ≤ |p.1 0| + 1 := by
      have : u.1 0 = p.1 0 + (u.1 0 - p.1 0) := by ring
      rw [this]; linarith [abs_add_le (p.1 0) (u.1 0 - p.1 0)]
    have hMδ : M * δ < r := by
      have hMp : 0 < M := by dsimp only [M]; positivity
      calc M * δ ≤ M * (r / (2 * M)) := mul_le_mul_of_nonneg_left hδr (le_of_lt hMp)
        _ = r / 2 := by field_simp [ne_of_gt hMp]
        _ < r := half_lt_self hr
    intro i; fin_cases i
    · change |u.1 0 * v.1 0 - p.1 0 * q.1 0| < r
      have hEq : u.1 0 * v.1 0 - p.1 0 * q.1 0 =
          u.1 0 * (v.1 0 - q.1 0) + q.1 0 * (u.1 0 - p.1 0) := by ring
      rw [hEq]
      have htri := abs_add_le (u.1 0 * (v.1 0 - q.1 0)) (q.1 0 * (u.1 0 - p.1 0))
      rw [abs_mul, abs_mul] at htri
      have h1 : |u.1 0| * |v.1 0 - q.1 0| ≤ (|p.1 0| + 1) * δ :=
        mul_le_mul hu_le (le_of_lt hv0) (abs_nonneg _) (by positivity)
      have h2 : |q.1 0| * |u.1 0 - p.1 0| ≤ |q.1 0| * δ :=
        mul_le_mul_of_nonneg_left (le_of_lt hu0) (abs_nonneg _)
      have hle : (|p.1 0| + 1 + |q.1 0|) * δ ≤ M * δ :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [abs_nonneg (q.1 1)]) (le_of_lt hδ)
      linarith
    · change |(u.1 0 * v.1 1 + u.1 1) - (p.1 0 * q.1 1 + p.1 1)| < r
      have hEq : (u.1 0 * v.1 1 + u.1 1) - (p.1 0 * q.1 1 + p.1 1) =
          (u.1 0 * (v.1 1 - q.1 1) + q.1 1 * (u.1 0 - p.1 0)) + (u.1 1 - p.1 1) := by ring
      rw [hEq]
      have htri1 := abs_add_le (u.1 0 * (v.1 1 - q.1 1) + q.1 1 * (u.1 0 - p.1 0)) (u.1 1 - p.1 1)
      have htri2 := abs_add_le (u.1 0 * (v.1 1 - q.1 1)) (q.1 1 * (u.1 0 - p.1 0))
      rw [abs_mul, abs_mul] at htri2
      have h1 : |u.1 0| * |v.1 1 - q.1 1| ≤ (|p.1 0| + 1) * δ :=
        mul_le_mul hu_le (le_of_lt hv1) (abs_nonneg _) (by positivity)
      have h2 : |q.1 1| * |u.1 0 - p.1 0| ≤ |q.1 1| * δ :=
        mul_le_mul_of_nonneg_left (le_of_lt hu0) (abs_nonneg _)
      have hle : (|p.1 0| + 1 + |q.1 1| + 1) * δ ≤ M * δ :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [abs_nonneg (q.1 0)]) (le_of_lt hδ)
      linarith
  inv_continuous := by
    rintro W ⟨O, hOo, rfl⟩
    refine ⟨(fun p : Fin 2 → ℝ => ![(p 0)⁻¹, -(p 0)⁻¹ * p 1]) ⁻¹' O ∩ { p : Fin 2 → ℝ | 0 < p 0 }, ?_, ?_⟩
    · refine isOpen_of_forall_mem (TINT_COR_00028_euclidTop 2) fun p ⟨hpO, hppos0⟩ => ?_
      have hppos : 0 < p 0 := hppos0
      obtain ⟨r, hr, hsub⟩ := hOo _ hpO
      let a := p 0; let b := p 1
      let K : ℝ := 2 / (a ^ 2) + 2 * |b| / (a ^ 2) + 2 / a + 1
      let δ : ℝ := min (a / 2) (r / (2 * K))
      have hδ : 0 < δ := lt_min (half_pos hppos) (by dsimp only [K]; positivity)
      refine ⟨TINT_DEF_00008_ballInf p δ, isOpenN_ballInf p δ, fun i => by simpa using hδ,
        fun q hq => ?_⟩
      have hq0 : |q 0 - a| < δ := hq 0
      have hq1 : |q 1 - b| < δ := hq 1
      have hq_ge : a / 2 < q 0 := by have := (abs_lt.mp hq0).1; have : δ ≤ a / 2 := min_le_left _ _; linarith
      have hqpos : 0 < q 0 := lt_trans (half_pos hppos) hq_ge
      have hδr : δ ≤ r / (2 * K) := min_le_right _ _
      have hKδ : K * δ < r := by
        have hKp : 0 < K := by dsimp only [K]; positivity
        calc K * δ ≤ K * (r / (2 * K)) := mul_le_mul_of_nonneg_left hδr (le_of_lt hKp)
          _ = r / 2 := by field_simp [ne_of_gt hKp]
          _ < r := half_lt_self hr
      have hinv_diff : |(q 0)⁻¹ - a⁻¹| ≤ (2 / a ^ 2) * |q 0 - a| := by
        have hapos : 0 < a := hppos
        have hEq : (q 0)⁻¹ - a⁻¹ = (a - q 0) / (q 0 * a) := by
          field_simp [ne_of_gt hqpos, ne_of_gt hapos]
        rw [hEq, abs_div, abs_of_pos (mul_pos hqpos hapos), abs_sub_comm]
        rw [div_le_iff₀ (mul_pos hqpos hapos)]
        have hqa : a ^ 2 / 2 ≤ q 0 * a := by nlinarith
        have : (2 / a ^ 2) * |q 0 - a| * (q 0 * a) = |q 0 - a| * ((2 / a ^ 2) * (q 0 * a)) := by ring
        rw [this]
        have hge1 : 1 ≤ (2 / a ^ 2) * (q 0 * a) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hapos)]; linarith
        nlinarith [abs_nonneg (q 0 - a)]
      refine ⟨hsub ?_, hqpos⟩
      intro i; fin_cases i
      · change |(q 0)⁻¹ - a⁻¹| < r
        have h1 : (2 / a ^ 2) * |q 0 - a| ≤ (2 / a ^ 2) * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hq0) (by positivity)
        have h2 : (2 / a ^ 2) * δ ≤ K * δ :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [K]
            have hnn1 : 0 ≤ 2 * |b| / a ^ 2 := by positivity
            have hnn2 : 0 ≤ 2 / a := by positivity
            linarith) (le_of_lt hδ)
        linarith
      · change |(-(q 0)⁻¹ * q 1) - (-a⁻¹ * b)| < r
        have hEq : (-(q 0)⁻¹ * q 1) - (-a⁻¹ * b) =
            -(q 0)⁻¹ * (q 1 - b) - b * ((q 0)⁻¹ - a⁻¹) := by ring
        rw [hEq]
        have htri := abs_sub (-(q 0)⁻¹ * (q 1 - b)) (b * ((q 0)⁻¹ - a⁻¹))
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hqpos), abs_mul] at htri
        have hqinv_le : (q 0)⁻¹ ≤ 2 / a := by
          rw [inv_le_iff_one_le_mul₀ hqpos]
          rw [div_mul_eq_mul_div, le_div_iff₀ hppos]; linarith
        have h1 : (q 0)⁻¹ * |q 1 - b| ≤ (2 / a) * δ :=
          mul_le_mul hqinv_le (le_of_lt hq1) (abs_nonneg _) (by positivity)
        have h2 : |b| * |(q 0)⁻¹ - a⁻¹| ≤ (2 * |b| / a ^ 2) * δ := by
          have := mul_le_mul_of_nonneg_left (le_trans hinv_diff (mul_le_mul_of_nonneg_left (le_of_lt hq0) (by positivity))) (abs_nonneg b)
          linarith [show |b| * (2 / a ^ 2 * δ) = 2 * |b| / a ^ 2 * δ by ring]
        have h3 : (2 / a + 2 * |b| / a ^ 2) * δ ≤ K * δ :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [K]
            have hnn1 : 0 ≤ 2 / a ^ 2 := by positivity
            linarith) (le_of_lt hδ)
        linarith
    · ext p; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun hp => ⟨hp, p.2⟩, fun hp => hp.1⟩

/-- `TINT-CEX-00040`: Medida de Haar izquierda `μ_L = a⁻² dλ₂` sobre `Aff⁺(ℝ)`. -/
noncomputable def TINT_CEX_00040_affLeftMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TINT_CEX_00040_affPosTopGroup.top) where
  toFun E :=
    TINT_DEF_00026_nnIntegralOn (TINT_COR_00028_lebesgueBorelMeasure 2) (Subtype.val '' E)
      (fun p => by classical exact if 0 < p 0 then ofReal ((p 0) ^ 2)⁻¹ else 0)
  empty := by
    rw [Set.image_empty]
    exact (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 2) _ (fun _ => 0)).2.2.2
      ∅ (TINT_DEF_00061_borelSigmaTop _).empty_mem (TINT_COR_00028_lebesgueBorelMeasure 2).empty
  iUnion_disjoint E hE hdisj := by
    classical
    have hPo : (TINT_COR_00028_euclidTop 2).IsOpen { p : Fin 2 → ℝ | 0 < p 0 } :=
      fun p hp => ⟨p 0, hp, fun q hq => by
        have hp0 : 0 < p 0 := hp
        show 0 < q 0; linarith [(abs_lt.mp (hq 0)).1]⟩
    have hw_meas : TINT_DEF_00023_NNMeasurable
        (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 2))
        (fun p => if 0 < p 0 then ofReal ((p 0) ^ 2)⁻¹ else 0) :=
      nnMeasurable_of_continuous_on_open (TINT_COR_00028_euclidTop 2)
        (P := fun p : Fin 2 → ℝ => 0 < p 0)
        (fun p _ => inv_nonneg.mpr (sq_nonneg _))
        (fun p hp ε hε => by
          let a := p 0
          have hapos : 0 < a := hp
          let δ : ℝ := min (a / 2) (ε * a ^ 4 / (16 * (a + 1)))
          have hδ : 0 < δ := lt_min (half_pos hapos) (by positivity)
          refine ⟨TINT_DEF_00008_ballInf p δ, isOpenN_ballInf p δ, fun i => by simpa using hδ,
            fun q hq => by have := (abs_lt.mp (hq 0)).1; have : δ ≤ a / 2 := min_le_left _ _; linarith,
            fun q hq => ?_⟩
          have hq0 : |q 0 - a| < δ := hq 0
          have hq_ge : a / 2 < q 0 := by have := (abs_lt.mp hq0).1; have : δ ≤ a / 2 := min_le_left _ _; linarith
          have hq_le : q 0 < 2 * a := by have := (abs_lt.mp hq0).2; have : δ ≤ a / 2 := min_le_left _ _; linarith
          have hqpos : 0 < q 0 := lt_trans (half_pos hapos) hq_ge
          have hEq : ((q 0) ^ 2)⁻¹ - (a ^ 2)⁻¹ = (a - q 0) * (a + q 0) / ((q 0) ^ 2 * a ^ 2) := by
            field_simp [ne_of_gt hqpos, ne_of_gt hapos]; ring
          rw [hEq, abs_div, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hqpos) (sq_pos_of_pos hapos)),
            abs_sub_comm, abs_of_pos (add_pos hapos hqpos),
            div_lt_iff₀ (mul_pos (sq_pos_of_pos hqpos) (sq_pos_of_pos hapos))]
          have h1 : |q 0 - a| < ε * a ^ 4 / (16 * (a + 1)) := lt_of_lt_of_le hq0 (min_le_right _ _)
          have h2 : a + q 0 < 3 * a := by linarith
          have hq2 : a ^ 2 / 4 < (q 0) ^ 2 := by nlinarith
          have h3 : a ^ 4 / 4 < (q 0) ^ 2 * a ^ 2 := by
            have := mul_lt_mul_of_pos_right hq2 (sq_pos_of_pos hapos)
            linarith [show a ^ 2 / 4 * a ^ 2 = a ^ 4 / 4 by ring]
          have h4 : |q 0 - a| * (a + q 0) < (ε * a ^ 4 / (16 * (a + 1))) * (3 * a) :=
            mul_lt_mul'' h1 h2 (abs_nonneg _) (by positivity)
          have h5 : (ε * a ^ 4 / (16 * (a + 1))) * (3 * a) ≤ ε * (a ^ 4 / 4) := by
            have hd : 0 < 16 * (a + 1) := by positivity
            rw [div_mul_eq_mul_div, div_le_iff₀ hd]
            have : 0 ≤ ε * a ^ 4 := by positivity
            nlinarith
          have h6 : ε * (a ^ 4 / 4) < ε * ((q 0) ^ 2 * a ^ 2) := mul_lt_mul_of_pos_left h3 hε
          linarith)
    let ν := TINT_COR_00007_inducedMeasure (TINT_COR_00028_lebesgueBorelMeasure 2) hw_meas
    rw [Set.image_iUnion]
    exact ν.iUnion_disjoint (fun k => Subtype.val '' E k)
      (fun k => openSubspaceTop_borel_image (TINT_COR_00028_euclidTop 2) hPo (hE k))
      (fun i j hij => Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij))

/-- `TINT-CEX-00040`: Medida de Haar derecha `μ_R = a⁻¹ dλ₂` sobre `Aff⁺(ℝ)`. -/
noncomputable def TINT_CEX_00040_affRightMeasure :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TINT_CEX_00040_affPosTopGroup.top) where
  toFun E :=
    TINT_DEF_00026_nnIntegralOn (TINT_COR_00028_lebesgueBorelMeasure 2) (Subtype.val '' E)
      (fun p => by classical exact if 0 < p 0 then ofReal (p 0)⁻¹ else 0)
  empty := by
    rw [Set.image_empty]
    exact (TINT_PRO_00032_mono_homog_null (TINT_COR_00028_lebesgueBorelMeasure 2) _ (fun _ => 0)).2.2.2
      ∅ (TINT_DEF_00061_borelSigmaTop _).empty_mem (TINT_COR_00028_lebesgueBorelMeasure 2).empty
  iUnion_disjoint E hE hdisj := by
    classical
    have hPo : (TINT_COR_00028_euclidTop 2).IsOpen { p : Fin 2 → ℝ | 0 < p 0 } :=
      fun p hp => ⟨p 0, hp, fun q hq => by
        have hp0 : 0 < p 0 := hp
        show 0 < q 0; linarith [(abs_lt.mp (hq 0)).1]⟩
    have hw_meas : TINT_DEF_00023_NNMeasurable
        (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 2))
        (fun p => if 0 < p 0 then ofReal (p 0)⁻¹ else 0) :=
      nnMeasurable_of_continuous_on_open (TINT_COR_00028_euclidTop 2)
        (P := fun p : Fin 2 → ℝ => 0 < p 0)
        (fun p hp => inv_nonneg.mpr (le_of_lt hp))
        (fun p hp ε hε => by
          let δ : ℝ := min (p 0 / 2) (ε * (p 0) ^ 2 / 2)
          have hδ : 0 < δ := lt_min (half_pos hp) (by positivity)
          refine ⟨TINT_DEF_00008_ballInf p δ, isOpenN_ballInf p δ, fun i => by simpa using hδ,
            fun q hq => by have := (abs_lt.mp (hq 0)).1; have : δ ≤ p 0 / 2 := min_le_left _ _; linarith,
            fun q hq => ?_⟩
          have hq0 : |q 0 - p 0| < δ := hq 0
          have hq_ge : p 0 / 2 < q 0 := by have := (abs_lt.mp hq0).1; have : δ ≤ p 0 / 2 := min_le_left _ _; linarith
          have hqpos : 0 < q 0 := lt_trans (half_pos hp) hq_ge
          have hEq : (q 0)⁻¹ - (p 0)⁻¹ = (p 0 - q 0) / (q 0 * p 0) := by
            field_simp [ne_of_gt hqpos, ne_of_gt hp]
          rw [hEq, abs_div, abs_of_pos (mul_pos hqpos hp), abs_sub_comm,
            div_lt_iff₀ (mul_pos hqpos hp)]
          have h1 : |q 0 - p 0| < ε * (p 0) ^ 2 / 2 := lt_of_lt_of_le hq0 (min_le_right _ _)
          have h2 : (p 0) ^ 2 / 2 < q 0 * p 0 := by nlinarith
          have h3 : ε * ((p 0) ^ 2 / 2) < ε * (q 0 * p 0) := mul_lt_mul_of_pos_left h2 hε
          linarith)
    let ν := TINT_COR_00007_inducedMeasure (TINT_COR_00028_lebesgueBorelMeasure 2) hw_meas
    rw [Set.image_iUnion]
    exact ν.iUnion_disjoint (fun k => Subtype.val '' E k)
      (fun k => openSubspaceTop_borel_image (TINT_COR_00028_euclidTop 2) hPo (hE k))
      (fun i j hij => Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij))

/-- Auxiliar: toda cizalla plana `S_k(x, y) = (x, k x + y)` preserva `λ₂` sobre `ℬ(ℝ²)`
(demostrado mediante `TINT_COR_00028_lebesgue_haar_char`, sin módulos con elección plena). -/
private lemma lebesgue2_shear_invariant (k : ℝ) :
    ∀ E ∈ (TINT_DEF_00061_borelSigmaTop (TINT_COR_00028_euclidTop 2)).sets,
      (TINT_COR_00028_lebesgueBorelMeasure 2)
        ((fun p : Fin 2 → ℝ => ![p 0, k * p 0 + p 1]) '' E) =
      (TINT_COR_00028_lebesgueBorelMeasure 2) E := by
  let T2 := TINT_COR_00028_euclidTop 2
  let lam2 := TINT_COR_00028_lebesgueBorelMeasure 2
  let shear : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun c p => ![p 0, c * p 0 + p 1]
  have hshear_cont : ∀ c : ℝ, TINT_DEF_00063_IsContinuousMap T2 T2 (shear c) := by
    intro c U hUo p hp
    obtain ⟨r, hr, hsub⟩ := hUo _ hp
    let δ : ℝ := r / (|c| + 2)
    have hδ : 0 < δ := div_pos hr (by positivity)
    refine ⟨δ, hδ, fun q hq => hsub fun i => ?_⟩
    have hq0 : |q 0 - p 0| < δ := hq 0
    have hq1 : |q 1 - p 1| < δ := hq 1
    fin_cases i
    · change |q 0 - p 0| < r
      have h1 : δ < r := by
        dsimp only [δ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < |c| + 2)]
        nlinarith [abs_nonneg c]
      exact lt_trans hq0 h1
    · change |(c * q 0 + q 1) - (c * p 0 + p 1)| < r
      have hEq : (c * q 0 + q 1) - (c * p 0 + p 1) = c * (q 0 - p 0) + (q 1 - p 1) := by ring
      rw [hEq]
      have htri := abs_add_le (c * (q 0 - p 0)) (q 1 - p 1)
      rw [abs_mul] at htri
      have h1 : |c| * |q 0 - p 0| + |q 1 - p 1| < (|c| + 1) * δ := by nlinarith [abs_nonneg c]
      have h2 : (|c| + 1) * δ < r := by
        dsimp only [δ]
        have hd : 0 < |c| + 2 := by positivity
        calc (|c| + 1) * (r / (|c| + 2))
            < (|c| + 2) * (r / (|c| + 2)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hr hd)
          _ = r := mul_div_cancel₀ r (ne_of_gt hd)
      linarith
  have hshear_inv : ∀ c p, shear (-c) (shear c p) = p := fun c p => by
    ext i; fin_cases i <;> simp [shear]
  have hshear_inv2 : ∀ c p, shear c (shear (-c) p) = p := fun c p => by
    ext i; fin_cases i <;> simp [shear]
  have hshear_const : ∀ c : ℝ, ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T2).sets, lam2 (shear c '' E) = ofReal α * lam2 E := by
    intro c
    let ν := homeoPullbackMeasure (shear c) (shear (-c)) (hshear_cont (-c))
      (hshear_inv2 c) (hshear_inv c) lam2
    have hνR : TINT_DEF_00061_IsRadonMeasure T2 ν :=
      homeoPullbackMeasure_isRadon _ _ (hshear_cont c) (hshear_cont (-c))
        (hshear_inv2 c) (hshear_inv c) lam2 (lebesgueBorelMeasure_isRadon 2)
    let I01 : Set (Fin 2 → ℝ) := TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)
    have hI01_mem : I01 ∈ (TINT_DEF_00061_borelSigmaTop T2).sets :=
      TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
    have hνne : ∃ E ∈ (TINT_DEF_00061_borelSigmaTop T2).sets, ν E ≠ 0 := by
      refine ⟨shear (-c) '' I01,
        image_mem_borelSigmaTop_homeo _ _ (hshear_cont c) (hshear_inv c) (hshear_inv2 c) hI01_mem, ?_⟩
      change lam2 (shear c '' (shear (-c) '' I01)) ≠ 0
      have him : shear c '' (shear (-c) '' I01) = I01 := by
        ext p; constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa [hshear_inv2 c q] using hq
        · intro hp; exact ⟨shear (-c) p, ⟨p, hp, rfl⟩, hshear_inv2 c p⟩
      rw [him, (TINT_COR_00028_lebesgue_haar_char 2).2.2.1]
      intro h0; have := finite.inj h0; norm_num at this
    have hνinv : ∀ v : Fin 2 → ℝ, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T2).sets,
        ν ((fun x => x + v) '' E) = ν E := by
      intro v E _
      change lam2 (shear c '' ((fun x => x + v) '' E)) = lam2 (shear c '' E)
      have hEq : shear c '' ((fun x => x + v) '' E) =
          (fun y => y + shear c v) '' (shear c '' E) := by
        ext y; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨shear c x, ⟨x, hx, rfl⟩, funext fun i => ?_⟩
          fin_cases i
          · simp [shear]
          · simp [shear]; ring
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x + v, ⟨x, hx, rfl⟩, funext fun i => ?_⟩
          fin_cases i
          · simp [shear]
          · simp [shear]; ring
      rw [hEq]; exact lebesgueOuterVal_translate (shear c v) _
    obtain ⟨α, ⟨hαpos, hαEq, hαI⟩, _⟩ := (TINT_COR_00028_lebesgue_haar_char 2).2.2.2 ν hνR hνne hνinv
    -- Cota superior `α ≤ 1` cubriendo `shear c '' [0, 1]²` con `N` bandas verticales
    have hαle1 : α ≤ 1 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ((|c| + 1) / ε)
      have hNpos : 0 < (N : ℝ) := by
        have : 0 < (|c| + 1) / ε := by positivity
        linarith
      let boxJ : Fin N → Set (Fin 2 → ℝ) := fun j =>
        TINT_DEF_00018_closedBox
          ![((j.1 : ℝ) / N), min (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N))]
          ![(((j.1 : ℝ) + 1) / N), 1 + max (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N))]
      have hcov : shear c '' I01 ⊆ ⋃ j : Fin N, boxJ j := by
        rintro _ ⟨p, hp, rfl⟩
        have hp0 := hp 0; have hp1 := hp 1
        let j0 : ℕ := min (N - 1) (Nat.floor (p 0 * N))
        have hN1 : 1 ≤ N := by
          by_contra h0; push Not at h0
          have : N = 0 := by omega
          rw [this] at hNpos; simp at hNpos
        have hj0lt : j0 < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN1 zero_lt_one)
        refine Set.mem_iUnion.mpr ⟨⟨j0, hj0lt⟩, ?_⟩
        have hj0_le : (j0 : ℝ) / N ≤ p 0 := by
          have h1 : (j0 : ℝ) ≤ (Nat.floor (p 0 * N) : ℝ) := by exact_mod_cast min_le_right _ _
          have h2 : (Nat.floor (p 0 * N) : ℝ) ≤ p 0 * N := Nat.floor_le (mul_nonneg hp0.1 (le_of_lt hNpos))
          exact (div_le_iff₀ hNpos).mpr (h1.trans h2)
        have hp0_le : p 0 ≤ ((j0 : ℝ) + 1) / N := by
          rw [le_div_iff₀ hNpos]
          by_cases hfl : Nat.floor (p 0 * N) ≤ N - 1
          · have hj_eq : j0 = Nat.floor (p 0 * N) := min_eq_right hfl
            rw [hj_eq]; exact le_of_lt (Nat.lt_floor_add_one (p 0 * N))
          · have hj_eq : j0 = N - 1 := min_eq_left (le_of_lt (lt_of_not_ge hfl))
            have hcast : ((j0 : ℝ) + 1) = (N : ℝ) := by
              rw [hj_eq, Nat.cast_sub hN1, Nat.cast_one]; ring
            rw [hcast]; nlinarith [hp0.2]
        have hcx_min : min (c * ((j0 : ℝ) / N)) (c * (((j0 : ℝ) + 1) / N)) ≤ c * p 0 := by
          rcases le_total 0 c with hc | hc
          · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hj0_le hc)
          · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hp0_le hc)
        have hcx_max : c * p 0 ≤ max (c * ((j0 : ℝ) / N)) (c * (((j0 : ℝ) + 1) / N)) := by
          rcases le_total 0 c with hc | hc
          · exact le_trans (mul_le_mul_of_nonneg_left hp0_le hc) (le_max_right _ _)
          · exact le_trans (mul_le_mul_of_nonpos_left hj0_le hc) (le_max_left _ _)
        intro i; fin_cases i
        · exact ⟨hj0_le, hp0_le⟩
        · show min (c * ((j0 : ℝ) / N)) (c * (((j0 : ℝ) + 1) / N)) ≤ c * p 0 + p 1 ∧
            c * p 0 + p 1 ≤ 1 + max (c * ((j0 : ℝ) / N)) (c * (((j0 : ℝ) + 1) / N))
          exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      have hbox_vol : ∀ j : Fin N, lam2 (boxJ j) = ofReal ((1 / (N : ℝ)) * (1 + |c| / (N : ℝ))) := by
        intro j
        change (TINT_PRO_00027_lebesgueOuter 2) (boxJ j) = _
        have hle_c : ∀ i : Fin 2,
            (![((j.1 : ℝ) / N), min (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N))] : Fin 2 → ℝ) i ≤
            (![(((j.1 : ℝ) + 1) / N), 1 + max (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N))] : Fin 2 → ℝ) i := by
          intro i; fin_cases i
          · dsimp; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
          · dsimp; linarith [min_le_max (a := c * ((j.1 : ℝ) / N)) (b := c * (((j.1 : ℝ) + 1) / N))]
        rw [TINT_THM_00025_box_vol.1 _ _ hle_c]
        congr 1
        rw [Fin.prod_univ_two]
        dsimp
        have h1 : ((j.1 : ℝ) + 1) / N - (j.1 : ℝ) / N = 1 / N := by field_simp [ne_of_gt hNpos]; ring
        have h2 : max (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N)) -
            min (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N)) = |c| / N := by
          rcases le_total 0 c with hc | hc
          · have hle' : c * ((j.1 : ℝ) / N) ≤ c * (((j.1 : ℝ) + 1) / N) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)) hc
            rw [max_eq_right hle', min_eq_left hle', abs_of_nonneg hc]
            field_simp [ne_of_gt hNpos]; ring
          · have hle' : c * (((j.1 : ℝ) + 1) / N) ≤ c * ((j.1 : ℝ) / N) :=
              mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)) hc
            rw [max_eq_left hle', min_eq_right hle', abs_of_nonpos hc]
            field_simp [ne_of_gt hNpos]; ring
        have h3 : 1 + max (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N)) -
            min (c * ((j.1 : ℝ) / N)) (c * (((j.1 : ℝ) + 1) / N)) = 1 + |c| / N := by linarith
        rw [h1, h3]
      have hsub_le : lam2 (shear c '' I01) ≤ ∑ j : Fin N, lam2 (boxJ j) := by
        have hsub1 : lam2 (shear c '' I01) ≤ lam2 (⋃ j : Fin N, boxJ j) :=
          (TINT_PRO_00027_lebesgueOuter 2).mono hcov
        have hsub2 : lam2 (⋃ j : Fin N, boxJ j) ≤ ∑ j : Fin N, lam2 (boxJ j) := by
          let seq : ℕ → Set (Fin 2 → ℝ) := fun m => if hm : m < N then boxJ ⟨m, hm⟩ else ∅
          have hu : (⋃ j : Fin N, boxJ j) = ⋃ m, seq m := by
            ext p; simp only [Set.mem_iUnion, seq]
            constructor
            · rintro ⟨j, hj⟩; exact ⟨j.1, by rw [dif_pos j.2]; exact hj⟩
            · rintro ⟨m, hm⟩
              by_cases hlt : m < N
              · rw [dif_pos hlt] at hm; exact ⟨⟨m, hlt⟩, hm⟩
              · rw [dif_neg hlt] at hm; exact False.elim hm
          rw [hu]
          have hle_ser := (TINT_PRO_00027_lebesgueOuter 2).iUnion_le seq
          have hser_eq : TINT_DEF_00016_extSeries (fun m => (TINT_PRO_00027_lebesgueOuter 2) (seq m)) =
              ∑ j : Fin N, lam2 (boxJ j) := by
            rw [extSeries_eq_finset_sum_of_vanish (m := N) (fun m hm => by
              dsimp only [seq]; rw [dif_neg (not_lt.mpr hm)]; exact (TINT_PRO_00027_lebesgueOuter 2).empty)]
            rw [← Fin.sum_univ_eq_sum_range (fun m => (TINT_PRO_00027_lebesgueOuter 2) (seq m)) N]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [seq]; rw [dif_pos j.2]; rfl
          exact hle_ser.trans (le_of_eq hser_eq)
        exact hsub1.trans hsub2
      have hsum_const : (∑ _j : Fin N, ofReal ((1 / (N : ℝ)) * (1 + |c| / (N : ℝ)))) =
          ofReal (1 + |c| / (N : ℝ)) := by
        have hstep : ∀ k : ℕ, (∑ _j ∈ Finset.range k,
            ofReal ((1 / (N : ℝ)) * (1 + |c| / (N : ℝ)))) =
            ofReal ((k : ℝ) * ((1 / (N : ℝ)) * (1 + |c| / (N : ℝ)))) := by
          intro k; induction k with
          | zero => simp; rfl
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have ha : 0 ≤ (m : ℝ) * ((1 / (N : ℝ)) * (1 + |c| / (N : ℝ))) := by positivity
            have hb : 0 ≤ (1 / (N : ℝ)) * (1 + |c| / (N : ℝ)) := by positivity
            rw [ofReal_of_nonneg ha, ofReal_of_nonneg hb, ofReal_of_nonneg (by positivity), finite_add_finite]
            refine ext_finite ?_; push_cast; ring
        rw [Fin.sum_univ_eq_sum_range (fun _ => ofReal ((1 / (N : ℝ)) * (1 + |c| / (N : ℝ)))) N, hstep N]
        congr 1; field_simp [ne_of_gt hNpos]
      simp_rw [hbox_vol] at hsub_le
      rw [hsum_const] at hsub_le
      have hα_val : lam2 (shear c '' I01) = ofReal α := by
        have h1 := hαEq I01 hI01_mem
        rw [(TINT_COR_00028_lebesgue_haar_char 2).2.2.1, mul_one] at h1
        exact h1
      rw [hα_val, ofReal_of_nonneg (le_of_lt hαpos), ofReal_of_nonneg (by positivity)] at hsub_le
      have hreal : α ≤ 1 + |c| / (N : ℝ) := hsub_le
      have hlt_eps : |c| / (N : ℝ) < ε := by
        rw [div_lt_iff₀ hNpos]
        have h1 : |c| + 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        linarith
      linarith
    exact ⟨α, hαpos, hαle1, hαEq⟩
  obtain ⟨α, hαpos, hαle1, hαEq⟩ := hshear_const k
  obtain ⟨β, hβpos, hβle1, hβEq⟩ := hshear_const (-k)
  let I01 : Set (Fin 2 → ℝ) := TINT_DEF_00018_closedBox (fun _ => 0) (fun _ => 1)
  have hI01_mem : I01 ∈ (TINT_DEF_00061_borelSigmaTop T2).sets :=
    TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
  have hSI_mem : shear k '' I01 ∈ (TINT_DEF_00061_borelSigmaTop T2).sets :=
    image_mem_borelSigmaTop_homeo _ _ (hshear_cont (-k)) (hshear_inv2 k) (hshear_inv k) hI01_mem
  have hprod : lam2 (shear (-k) '' (shear k '' I01)) = ofReal β * (ofReal α * lam2 I01) := by
    rw [hβEq _ hSI_mem, hαEq I01 hI01_mem]
  have him : shear (-k) '' (shear k '' I01) = I01 := by
    ext p; constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa [hshear_inv k q] using hq
    · intro hp; exact ⟨shear k p, ⟨p, hp, rfl⟩, hshear_inv k p⟩
  rw [him, (TINT_COR_00028_lebesgue_haar_char 2).2.2.1, mul_one,
    ofReal_of_nonneg (le_of_lt hβpos), ofReal_of_nonneg (le_of_lt hαpos), finite_mul_finite] at hprod
  have hβα : β * α = 1 := (finite.inj hprod).symm
  have hα1 : α = 1 := le_antisymm hαle1 (by nlinarith)
  intro E hE
  rw [hαEq E hE, hα1, ofReal_of_nonneg zero_le_one]
  change (1 : TINT_DEF_00015_NNExtReal) * lam2 E = lam2 E
  exact one_mul _

/-- `TINT-CEX-00040` (`DC`, §17.6.4): El grupo afín `Aff⁺(ℝ)` es LCH segundo-numerable,
`μ_L = a⁻² dλ₂` es medida de Haar izquierda, `μ_R = a⁻¹ dλ₂` es medida de Haar derecha,
`Δ_G(a, b) = a⁻¹`, `Aff⁺(ℝ)` no es unimodular y `μ_R` no es múltiplo constante de `μ_L`. -/
theorem TINT_CEX_00040_affPos_non_unimodular :
    let TG := TINT_CEX_00040_affPosTopGroup
    let μL := TINT_CEX_00040_affLeftMeasure
    let μR := TINT_CEX_00040_affRightMeasure
    ∃ hLCH : TINT_DEF_00063_LCHGroup TG,
      TINT_DEF_00060_IsSecondCountable TG.top ∧
      ∃ hL : TINT_DEF_00064_IsLeftHaarMeasure TG μL,
        TINT_DEF_00064_IsRightHaarMeasure TG μR ∧
        (∀ p : TINT_CEX_00040_AffPos, TINT_THM_00093_modularFunc TG hLCH μL hL p = (p.1 0)⁻¹) ∧
        ¬ TINT_PRO_00078_IsUnimodular TG hLCH μL hL ∧
        ¬ (∃ c : ℝ, 0 < c ∧
          ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μR E = ofReal c * μL E) := by
  classical
  intro TG μL μR
  have hPo : (TINT_COR_00028_euclidTop 2).IsOpen { p : Fin 2 → ℝ | 0 < p 0 } :=
    fun p hp => ⟨p 0, hp, fun q hq => by
      have hp0 : 0 < p 0 := hp
      show 0 < q 0; linarith [(abs_lt.mp (hq 0)).1]⟩
  have hLCH : TINT_DEF_00063_LCHGroup TG :=
    openSubspaceTop_isLCH (TINT_COR_00028_euclidTop 2) (euclidTop_isLCH 2) hPo
  have h2nd : TINT_DEF_00060_IsSecondCountable TG.top :=
    openSubspaceTop_isSecondCountable (TINT_COR_00028_euclidTop 2) (euclidTop_isSecondCountable 2) _
  let T2 := TINT_COR_00028_euclidTop 2
  let lam2 := TINT_COR_00028_lebesgueBorelMeasure 2
  -- Finitud en compactos y automaticidad de Radon para `μL` y `μR`
  have hrad_aux : ∀ (pexp : ℕ) (ν : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)),
      (∀ E, ν E = TINT_DEF_00026_nnIntegralOn lam2 (Subtype.val '' E)
        (fun p => if 0 < p 0 then ofReal ((p 0) ^ pexp)⁻¹ else 0)) →
      TINT_DEF_00061_IsRadonMeasure TG.top ν ∧
      (∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, ν E ≠ 0) := by
    intro pexp ν hνdef
    haveI : Nonempty TINT_CEX_00040_AffPos := ⟨1⟩
    have hR1 : ∀ K : Set TINT_CEX_00040_AffPos, TINT_DEF_00060_IsCompact TG.top K → ν K < posInf := by
      intro K hKc
      by_cases hKne : K.Nonempty
      · have hcont_a : TINT_DEF_00060_IsContinuousReal TG.top (fun p : TINT_CEX_00040_AffPos => p.1 0) := by
          rw [isContinuousReal_iff_nhds]; intro p ε hε
          exact ⟨Subtype.val ⁻¹' TINT_DEF_00008_ballInf p.1 ε, ⟨_, isOpenN_ballInf _ _, rfl⟩,
            fun i => by simpa using hε, fun q hq => hq 0⟩
        obtain ⟨pmin, hpminK, hpmin_le⟩ :=
          ((TINT_PRO_00070_compact_closed_and_extrema TG.top).2.2 hKc hKne hcont_a).1
        let m : ℝ := pmin.1 0
        have hmpos : 0 < m := pmin.2
        have hKc2 : TINT_DEF_00060_IsCompact T2 (Subtype.val '' K) :=
          isCompact_image_of_continuous (openSubspaceTop_val_cont _ _) hKc
        have hlam_fin : lam2 (Subtype.val '' K) < posInf := (lebesgueBorelMeasure_isRadon 2).1 _ hKc2
        have hdom : ∀ p : Fin 2 → ℝ,
            (if 0 < p 0 then ofReal ((p 0) ^ pexp)⁻¹ else 0) * TINT_DEF_00024_nnIndicator (Subtype.val '' K) p ≤
            ofReal (m ^ pexp)⁻¹ * TINT_DEF_00024_nnIndicator (Subtype.val '' K) p := by
          intro p
          by_cases hpK : p ∈ Subtype.val '' K
          · obtain ⟨z, hzK, rfl⟩ := hpK
            have hz : z.1 ∈ Subtype.val '' K := ⟨z, hzK, rfl⟩
            rw [TINT_DEF_00024_nnIndicator, if_pos hz, if_pos z.2, mul_one, mul_one,
              ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt z.2) _)),
              ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hmpos) _))]
            exact inv_anti₀ (pow_pos hmpos pexp) (pow_le_pow_left₀ (le_of_lt hmpos) (hpmin_le z hzK) pexp)
          · simp only [TINT_DEF_00024_nnIndicator, if_neg hpK, mul_zero]; exact le_rfl
        have hle := (TINT_PRO_00032_mono_homog_null lam2 _ _).1 hdom
        have hKc2_mem := isCompact_mem_borelSigmaTop T2 (euclidTop_isLCH 2).1 hKc2
        have hind : TINT_DEF_00026_nnIntegral lam2
            (fun p => ofReal (m ^ pexp)⁻¹ * TINT_DEF_00024_nnIndicator (Subtype.val '' K) p) =
            ofReal (m ^ pexp)⁻¹ * lam2 (Subtype.val '' K) := by
          rw [(TINT_PRO_00032_mono_homog_null lam2 _ (fun _ => 0)).2.2.1 _ (inv_nonneg.mpr (pow_nonneg (le_of_lt hmpos) _))]
          congr 1
          let sK : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop T2) := {
            toFun := TINT_DEF_00024_indicator (Subtype.val '' K)
            nonneg := indicator_nonneg _
            measurable := realMeasurable_indicator hKc2_mem
            finite_range := Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) (by
              rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp)
          }
          have hEqs : TINT_DEF_00024_nnIndicator (Subtype.val '' K) = sK.toNNFun := by
            funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sK,
              TINT_DEF_00024_indicator]; split_ifs <;> rfl
          rw [hEqs, TINT_PRO_00032_consistent_simple,
            TINT_PRO_00031_repr_independent _ sK ({0} : Finset ℕ) (fun _ => 1) (fun _ => Subtype.val '' K)
              (fun _ _ => zero_le_one) (fun _ _ => hKc2_mem) (fun x => by simp [sK]),
            Finset.sum_singleton, ofReal_of_nonneg zero_le_one]
          change (1 : TINT_DEF_00015_NNExtReal) * _ = _; exact one_mul _
        rw [hνdef K]; unfold TINT_DEF_00026_nnIntegralOn
        rw [hind] at hle
        exact lt_of_le_of_lt hle (mul_lt_posInf (ofReal_lt_posInf _) hlam_fin)
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne, ν.empty, zero_def]; exact finite_lt_posInf 0 le_rfl
    refine ⟨(TINT_THM_00085_secondCountable_auto_radon TG.top hLCH h2nd ν hR1).2.1, ?_⟩
    let B : Set (Fin 2 → ℝ) := TINT_DEF_00018_closedBox ![1, 0] ![2, 1]
    let E : Set TINT_CEX_00040_AffPos := Subtype.val ⁻¹' B
    have hBmem : B ∈ (TINT_DEF_00061_borelSigmaTop T2).sets :=
      TINT_DEF_00019_closed_mem_borel (isClosedN_closedBox _ _)
    have hEmem : E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
      openSubspaceTop_borel_preimage _ _ hBmem
    have himB : Subtype.val '' E = B := by
      ext p; simp only [E, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyp⟩ => hyp ▸ hy, fun hp => ⟨⟨p, by
        have hp1 : 1 ≤ p 0 := by simpa using (hp 0).1
        linarith⟩, hp, rfl⟩⟩
    refine ⟨E, hEmem, ?_⟩
    intro h0
    have hlb : ∀ p : Fin 2 → ℝ,
        ofReal ((2 : ℝ) ^ pexp)⁻¹ * TINT_DEF_00024_nnIndicator B p ≤
        (if 0 < p 0 then ofReal ((p 0) ^ pexp)⁻¹ else 0) * TINT_DEF_00024_nnIndicator (Subtype.val '' E) p := by
      intro p; rw [himB]
      by_cases hpB : p ∈ B
      · have hp1 : 1 ≤ p 0 := (hpB 0).1
        have hp2 : p 0 ≤ 2 := (hpB 0).2
        have hppos : 0 < p 0 := by linarith
        simp only [TINT_DEF_00024_nnIndicator, if_pos hpB, if_pos hppos, mul_one]
        rw [ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two _)),
          ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hppos) _))]
        exact inv_anti₀ (pow_pos hppos _) (pow_le_pow_left₀ (le_of_lt hppos) hp2 _)
      · simp only [TINT_DEF_00024_nnIndicator, if_neg hpB, mul_zero]; exact le_rfl
    have hle := (TINT_PRO_00032_mono_homog_null lam2 _ _).1 hlb
    have hEq_nu : TINT_DEF_00026_nnIntegral lam2
        (fun p => (if 0 < p 0 then ofReal ((p 0) ^ pexp)⁻¹ else 0) *
          TINT_DEF_00024_nnIndicator (Subtype.val '' E) p) = ν E := (hνdef E).symm
    rw [hEq_nu, h0] at hle
    have hBvol : lam2 B = 1 := by
      change (TINT_PRO_00027_lebesgueOuter 2) B = 1
      rw [TINT_THM_00025_box_vol.1 ![1, 0] ![2, 1] (fun i => by fin_cases i <;> norm_num)]
      simp [Fin.prod_univ_two]; exact ext_finite (by norm_num)
    have hval : TINT_DEF_00026_nnIntegral lam2
        (fun p => ofReal ((2 : ℝ) ^ pexp)⁻¹ * TINT_DEF_00024_nnIndicator B p) =
        ofReal ((2 : ℝ) ^ pexp)⁻¹ := by
      rw [(TINT_PRO_00032_mono_homog_null lam2 _ (fun _ => 0)).2.2.1 _ (inv_nonneg.mpr (pow_nonneg zero_le_two _))]
      let sB : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop T2) := {
        toFun := TINT_DEF_00024_indicator B
        nonneg := indicator_nonneg _
        measurable := realMeasurable_indicator hBmem
        finite_range := Set.Finite.subset (Set.toFinite ({0, 1} : Set ℝ)) (by
          rintro _ ⟨x, rfl⟩; dsimp only [TINT_DEF_00024_indicator]; split_ifs <;> simp)
      }
      have hEqs : TINT_DEF_00024_nnIndicator B = sB.toNNFun := by
        funext x; dsimp only [TINT_DEF_00024_nnIndicator, TINT_DEF_00024_SimpleNNFun.toNNFun, sB,
          TINT_DEF_00024_indicator]; split_ifs <;> rfl
      rw [hEqs, TINT_PRO_00032_consistent_simple,
        TINT_PRO_00031_repr_independent _ sB ({0} : Finset ℕ) (fun _ => 1) (fun _ => B)
          (fun _ _ => zero_le_one) (fun _ _ => hBmem) (fun x => by simp [sB]),
        Finset.sum_singleton, ofReal_of_nonneg zero_le_one, hBvol]
      change ofReal ((2 : ℝ) ^ pexp)⁻¹ * ((1 : TINT_DEF_00015_NNExtReal) * 1) = _
      rw [one_mul, mul_one]
    rw [hval, ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two _)), zero_def] at hle
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ pexp)⁻¹ := inv_pos.mpr (pow_pos zero_lt_two _)
    have hle0 : ((2 : ℝ) ^ pexp)⁻¹ ≤ 0 := hle
    linarith
  have ⟨hμLR, hμLne⟩ := hrad_aux 2 μL (fun _ => rfl)
  have ⟨hμRR, hμRne⟩ := hrad_aux 1 μR (fun E => by
    change TINT_DEF_00026_nnIntegralOn lam2 (Subtype.val '' E) _ = _
    congr 1; funext p; simp [pow_one])
  -- Cambio de variables en `nnIntegral lam2` bajo `T_L(p) = (a₀ p₀, a₀ p₁ + b₀)` (Jacobiano `a₀²`)
  have hnn_TL : ∀ (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (g : (Fin 2 → ℝ) → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00026_nnIntegral lam2 (fun p => g ![a₀ * p 0, a₀ * p 1 + b₀]) =
        ofReal (a₀ ^ 2)⁻¹ * TINT_DEF_00026_nnIntegral lam2 g := by
    intro a₀ b₀ ha₀ g
    let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![a₀⁻¹ * p 0, a₀⁻¹ * (p 1 - b₀)]
    let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![a₀ * p 0, a₀ * p 1 + b₀]
    have hφψ : ∀ p, φ (ψ p) = p := fun p => by
      ext i; fin_cases i
      · simp [φ, ψ, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha₀)]
      · simp [φ, ψ, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha₀)]
    have hψφ : ∀ q, ψ (φ q) = q := fun q => by
      ext i; fin_cases i
      · simp [φ, ψ, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha₀)]
      · simp [φ, ψ, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha₀)]
    have hψc : TINT_DEF_00063_IsContinuousMap T2 T2 ψ := by
      intro U hUo p hp
      obtain ⟨r, hr, hsub⟩ := hUo _ hp
      refine ⟨r / a₀, div_pos hr ha₀, fun q hq => hsub fun i => ?_⟩
      fin_cases i
      · change |a₀ * q 0 - a₀ * p 0| < r
        have : a₀ * q 0 - a₀ * p 0 = a₀ * (q 0 - p 0) := by ring
        rw [this, abs_mul, abs_of_pos ha₀]
        have := mul_lt_mul_of_pos_left (hq 0) ha₀; rwa [mul_div_cancel₀ r (ne_of_gt ha₀)] at this
      · change |(a₀ * q 1 + b₀) - (a₀ * p 1 + b₀)| < r
        have : (a₀ * q 1 + b₀) - (a₀ * p 1 + b₀) = a₀ * (q 1 - p 1) := by ring
        rw [this, abs_mul, abs_of_pos ha₀]
        have := mul_lt_mul_of_pos_left (hq 1) ha₀; rwa [mul_div_cancel₀ r (ne_of_gt ha₀)] at this
    have hφc : TINT_DEF_00063_IsContinuousMap T2 T2 φ := by
      intro U hUo p hp
      obtain ⟨r, hr, hsub⟩ := hUo _ hp
      refine ⟨r * a₀, mul_pos hr ha₀, fun q hq => hsub fun i => ?_⟩
      fin_cases i
      · change |a₀⁻¹ * q 0 - a₀⁻¹ * p 0| < r
        have : a₀⁻¹ * q 0 - a₀⁻¹ * p 0 = a₀⁻¹ * (q 0 - p 0) := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr ha₀)]
        have := mul_lt_mul_of_pos_left (hq 0) (inv_pos.mpr ha₀)
        rwa [← mul_assoc, mul_comm a₀⁻¹ r, mul_assoc, inv_mul_cancel₀ (ne_of_gt ha₀), mul_one] at this
      · change |a₀⁻¹ * (q 1 - b₀) - a₀⁻¹ * (p 1 - b₀)| < r
        have : a₀⁻¹ * (q 1 - b₀) - a₀⁻¹ * (p 1 - b₀) = a₀⁻¹ * (q 1 - p 1) := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr ha₀)]
        have := mul_lt_mul_of_pos_left (hq 1) (inv_pos.mpr ha₀)
        rwa [← mul_assoc, mul_comm a₀⁻¹ r, mul_assoc, inv_mul_cancel₀ (ne_of_gt ha₀), mul_one] at this
    have hpb := nnIntegral_homeoPullbackMeasure φ ψ hφc hψc hφψ hψφ lam2 g
    have hEq_m : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T2).sets,
        (homeoPullbackMeasure φ ψ hψc hφψ hψφ lam2) E =
        (scaleMeasure (a₀ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos ha₀)) lam2) E := by
      intro E _
      change TINT_DEF_00022_lebesgueOuterVal (φ '' E) = ofReal (a₀ ^ 2)⁻¹ * TINT_DEF_00022_lebesgueOuterVal E
      have hfac : φ '' E = (fun p : Fin 2 → ℝ => ![a₀⁻¹ * p 0, a₀⁻¹ * p 1]) ''
          ((fun p : Fin 2 → ℝ => p + ![0, -b₀]) '' E) := by
        ext q; simp only [Set.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p + ![0, -b₀], ⟨p, hp, rfl⟩, funext fun i => ?_⟩
          fin_cases i <;> simp [φ, sub_eq_add_neg]
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨p, hp, funext fun i => ?_⟩
          fin_cases i <;> simp [φ, sub_eq_add_neg]
      rw [hfac, lebesgueOuterVal_scale2D a₀⁻¹ a₀⁻¹ (inv_pos.mpr ha₀) (inv_pos.mpr ha₀),
        lebesgueOuterVal_translate]
      congr 2; rw [sq, mul_inv]
    have hcongr : TINT_DEF_00026_nnIntegral (homeoPullbackMeasure φ ψ hψc hφψ hψφ lam2) g =
        TINT_DEF_00026_nnIntegral (scaleMeasure (a₀ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos ha₀)) lam2) g := by
      unfold TINT_DEF_00026_nnIntegral; congr 1; ext t; constructor
      · rintro ⟨s, hle, rfl⟩; exact ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
      · rintro ⟨s, hle, rfl⟩; exact ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
    rw [← hpb, hcongr, nnIntegral_scaleMeasure]
  -- Cambio de variables en `nnIntegral lam2` bajo `T_R(p) = (a₀ p₀, b₀ p₀ + p₁)` (Jacobiano `a₀`)
  have hnn_TR : ∀ (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (g : (Fin 2 → ℝ) → TINT_DEF_00015_NNExtReal),
      TINT_DEF_00026_nnIntegral lam2 (fun p => g ![a₀ * p 0, b₀ * p 0 + p 1]) =
        ofReal a₀⁻¹ * TINT_DEF_00026_nnIntegral lam2 g := by
    intro a₀ b₀ ha₀ g
    let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![a₀⁻¹ * p 0, (-b₀ * a₀⁻¹) * p 0 + p 1]
    let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => ![a₀ * p 0, b₀ * p 0 + p 1]
    have hφψ : ∀ p, φ (ψ p) = p := fun p => by
      ext i; fin_cases i
      · simp [φ, ψ, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha₀)]
      · simp [φ, ψ]; field_simp [ne_of_gt ha₀]; ring
    have hψφ : ∀ q, ψ (φ q) = q := fun q => by
      ext i; fin_cases i
      · simp [φ, ψ, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha₀)]
      · simp [φ, ψ]; field_simp [ne_of_gt ha₀]; ring
    have hψc : TINT_DEF_00063_IsContinuousMap T2 T2 ψ := by
      intro U hUo p hp
      obtain ⟨r, hr, hsub⟩ := hUo _ hp
      let δ : ℝ := r / (a₀ + |b₀| + 2)
      have hδ : 0 < δ := div_pos hr (by positivity)
      refine ⟨δ, hδ, fun q hq => hsub fun i => ?_⟩
      fin_cases i
      · change |a₀ * q 0 - a₀ * p 0| < r
        have : a₀ * q 0 - a₀ * p 0 = a₀ * (q 0 - p 0) := by ring
        rw [this, abs_mul, abs_of_pos ha₀]
        have h1 : a₀ * |q 0 - p 0| < a₀ * δ := mul_lt_mul_of_pos_left (hq 0) ha₀
        have h2 : a₀ * δ < r := by
          dsimp only [δ]; have hd : 0 < a₀ + |b₀| + 2 := by positivity
          calc a₀ * (r / (a₀ + |b₀| + 2))
              < (a₀ + |b₀| + 2) * (r / (a₀ + |b₀| + 2)) :=
                mul_lt_mul_of_pos_right (by linarith [abs_nonneg b₀]) (div_pos hr hd)
            _ = r := mul_div_cancel₀ r (ne_of_gt hd)
        linarith
      · change |(b₀ * q 0 + q 1) - (b₀ * p 0 + p 1)| < r
        have : (b₀ * q 0 + q 1) - (b₀ * p 0 + p 1) = b₀ * (q 0 - p 0) + (q 1 - p 1) := by ring
        rw [this]
        have htri := abs_add_le (b₀ * (q 0 - p 0)) (q 1 - p 1)
        rw [abs_mul] at htri
        have h1 : |b₀| * |q 0 - p 0| + |q 1 - p 1| < (|b₀| + 1) * δ := by nlinarith [hq 0, hq 1, abs_nonneg b₀]
        have h2 : (|b₀| + 1) * δ < r := by
          dsimp only [δ]; have hd : 0 < a₀ + |b₀| + 2 := by positivity
          calc (|b₀| + 1) * (r / (a₀ + |b₀| + 2))
              < (a₀ + |b₀| + 2) * (r / (a₀ + |b₀| + 2)) :=
                mul_lt_mul_of_pos_right (by linarith) (div_pos hr hd)
            _ = r := mul_div_cancel₀ r (ne_of_gt hd)
        linarith
    have hφc : TINT_DEF_00063_IsContinuousMap T2 T2 φ := by
      intro U hUo p hp
      obtain ⟨r, hr, hsub⟩ := hUo _ hp
      let k := -b₀ * a₀⁻¹
      let δ : ℝ := r / (a₀⁻¹ + |k| + 2)
      have hδ : 0 < δ := div_pos hr (by positivity)
      refine ⟨δ, hδ, fun q hq => hsub fun i => ?_⟩
      fin_cases i
      · change |a₀⁻¹ * q 0 - a₀⁻¹ * p 0| < r
        have : a₀⁻¹ * q 0 - a₀⁻¹ * p 0 = a₀⁻¹ * (q 0 - p 0) := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr ha₀)]
        have h1 : a₀⁻¹ * |q 0 - p 0| < a₀⁻¹ * δ := mul_lt_mul_of_pos_left (hq 0) (inv_pos.mpr ha₀)
        have h2 : a₀⁻¹ * δ < r := by
          dsimp only [δ]; have hd : 0 < a₀⁻¹ + |k| + 2 := by positivity
          calc a₀⁻¹ * (r / (a₀⁻¹ + |k| + 2))
              < (a₀⁻¹ + |k| + 2) * (r / (a₀⁻¹ + |k| + 2)) :=
                mul_lt_mul_of_pos_right (by linarith [abs_nonneg k]) (div_pos hr hd)
            _ = r := mul_div_cancel₀ r (ne_of_gt hd)
        linarith
      · change |(k * q 0 + q 1) - (k * p 0 + p 1)| < r
        have : (k * q 0 + q 1) - (k * p 0 + p 1) = k * (q 0 - p 0) + (q 1 - p 1) := by ring
        rw [this]
        have htri := abs_add_le (k * (q 0 - p 0)) (q 1 - p 1)
        rw [abs_mul] at htri
        have h1 : |k| * |q 0 - p 0| + |q 1 - p 1| < (|k| + 1) * δ := by nlinarith [hq 0, hq 1, abs_nonneg k]
        have h2 : (|k| + 1) * δ < r := by
          dsimp only [δ]; have hd : 0 < a₀⁻¹ + |k| + 2 := by positivity
          calc (|k| + 1) * (r / (a₀⁻¹ + |k| + 2))
              < (a₀⁻¹ + |k| + 2) * (r / (a₀⁻¹ + |k| + 2)) :=
                mul_lt_mul_of_pos_right (by linarith [inv_pos.mpr ha₀]) (div_pos hr hd)
            _ = r := mul_div_cancel₀ r (ne_of_gt hd)
        linarith
    have hpb := nnIntegral_homeoPullbackMeasure φ ψ hφc hψc hφψ hψφ lam2 g
    have hEq_m : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop T2).sets,
        (homeoPullbackMeasure φ ψ hψc hφψ hψφ lam2) E =
        (scaleMeasure a₀⁻¹ (inv_pos.mpr ha₀) lam2) E := by
      intro E hE
      change lam2 (φ '' E) = ofReal a₀⁻¹ * lam2 E
      have hfac : φ '' E = (fun p : Fin 2 → ℝ => ![a₀⁻¹ * p 0, (1 : ℝ) * p 1]) ''
          ((fun p : Fin 2 → ℝ => ![p 0, (-b₀ * a₀⁻¹) * p 0 + p 1]) '' E) := by
        ext q; simp only [Set.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨![p 0, (-b₀ * a₀⁻¹) * p 0 + p 1], ⟨p, hp, rfl⟩, funext fun i => ?_⟩
          fin_cases i <;> simp [φ]
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨p, hp, funext fun i => ?_⟩
          fin_cases i <;> simp [φ]
      rw [hfac]
      change TINT_DEF_00022_lebesgueOuterVal _ = ofReal a₀⁻¹ * lam2 E
      rw [lebesgueOuterVal_scale2D a₀⁻¹ 1 (inv_pos.mpr ha₀) zero_lt_one, mul_one]
      exact congrArg (ofReal a₀⁻¹ * ·) (lebesgue2_shear_invariant (-b₀ * a₀⁻¹) E hE)
    have hcongr : TINT_DEF_00026_nnIntegral (homeoPullbackMeasure φ ψ hψc hφψ hψφ lam2) g =
        TINT_DEF_00026_nnIntegral (scaleMeasure a₀⁻¹ (inv_pos.mpr ha₀) lam2) g := by
      unfold TINT_DEF_00026_nnIntegral; congr 1; ext t; constructor
      · rintro ⟨s, hle, rfl⟩; exact ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
      · rintro ⟨s, hle, rfl⟩; exact ⟨s, hle, Finset.sum_congr rfl fun r _ => by rw [hEq_m _ (s.fiber_measurable r)]⟩
    rw [← hpb, hcongr, nnIntegral_scaleMeasure]
  -- `μL` es medida de Haar izquierda
  have hμL_inv : ∀ p : TINT_CEX_00040_AffPos, ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
      μL (TINT_DEF_00063_leftMulSet p E) = μL E := by
    intro p E _
    let a₀ := p.1 0; let b₀ := p.1 1
    have ha₀ : 0 < a₀ := p.2
    have him : Subtype.val '' TINT_DEF_00063_leftMulSet p E =
        (fun q : Fin 2 → ℝ => ![a₀ * q 0, a₀ * q 1 + b₀]) '' (Subtype.val '' E) := by
      ext q; simp only [Set.mem_image, TINT_DEF_00063_leftMulSet]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨p * y, ⟨y, hy, rfl⟩, rfl⟩
    let g : (Fin 2 → ℝ) → TINT_DEF_00015_NNExtReal := fun q =>
      (if 0 < q 0 then ofReal ((q 0) ^ 2)⁻¹ else 0) *
        TINT_DEF_00024_nnIndicator (Subtype.val '' TINT_DEF_00063_leftMulSet p E) q
    have hsc := hnn_TL a₀ b₀ ha₀ g
    have hg_shift : (fun q : Fin 2 → ℝ => g ![a₀ * q 0, a₀ * q 1 + b₀]) =
        fun q => ofReal (a₀ ^ 2)⁻¹ *
          ((if 0 < q 0 then ofReal ((q 0) ^ 2)⁻¹ else 0) *
            TINT_DEF_00024_nnIndicator (Subtype.val '' E) q) := by
      funext q; dsimp only [g]; rw [him]
      have hmem_iff : (![a₀ * q 0, a₀ * q 1 + b₀] : Fin 2 → ℝ) ∈
          (fun x : Fin 2 → ℝ => ![a₀ * x 0, a₀ * x 1 + b₀]) '' (Subtype.val '' E) ↔
          q ∈ Subtype.val '' E := by
        constructor
        · rintro ⟨x, hx, hEq⟩
          have h0 : a₀ * x 0 = a₀ * q 0 := congrFun hEq 0
          have h1 : a₀ * x 1 + b₀ = a₀ * q 1 + b₀ := congrFun hEq 1
          have hxq : x = q := funext fun i => by
            fin_cases i
            · exact mul_left_cancel₀ (ne_of_gt ha₀) h0
            · exact mul_left_cancel₀ (ne_of_gt ha₀) (add_right_cancel h1)
          rwa [← hxq]
        · intro hq; exact ⟨q, hq, rfl⟩
      have hpos_iff : 0 < a₀ * q 0 ↔ 0 < q 0 := mul_pos_iff_of_pos_left ha₀
      by_cases hq : 0 < q 0
      · simp only [Matrix.cons_val_zero]
        rw [if_pos (hpos_iff.mpr hq), if_pos hq]
        by_cases hqE : q ∈ Subtype.val '' E
        · simp only [TINT_DEF_00024_nnIndicator, if_pos (hmem_iff.mpr hqE), if_pos hqE, mul_one]
          rw [ofReal_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
            ofReal_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
            ofReal_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), finite_mul_finite]
          exact ext_finite (by rw [mul_pow, mul_inv, mul_comm])
        · simp only [TINT_DEF_00024_nnIndicator, if_neg (mt hmem_iff.mp hqE), if_neg hqE, mul_zero]
      · simp only [Matrix.cons_val_zero]
        rw [if_neg (mt hpos_iff.mp hq), if_neg hq, zero_mul, zero_mul, mul_zero]
    rw [hg_shift, (TINT_PRO_00032_mono_homog_null lam2 _ (fun _ => 0)).2.2.1 _ (inv_nonneg.mpr (sq_nonneg _))] at hsc
    have hm := congrArg (ofReal (a₀ ^ 2) * ·) hsc
    have hmul_inv : ofReal (a₀ ^ 2) * ofReal (a₀ ^ 2)⁻¹ = 1 := by
      rw [ofReal_of_nonneg (sq_nonneg _), ofReal_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), finite_mul_finite]
      exact ext_finite (mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos ha₀)))
    rw [← mul_assoc, ← mul_assoc, hmul_inv, one_mul, one_mul] at hm
    exact hm.symm
  -- Fórmula de traslación derecha para `μL` (`μL(E · p) = a₀⁻¹ μL(E)`) y `μR` (`μR(E · p) = μR(E)`)
  have hright_formula : ∀ (pexp : ℕ) (p : TINT_CEX_00040_AffPos) (E : Set TINT_CEX_00040_AffPos),
      TINT_DEF_00026_nnIntegralOn lam2 (Subtype.val '' TINT_DEF_00063_rightMulSet E p)
        (fun q => if 0 < q 0 then ofReal ((q 0) ^ pexp)⁻¹ else 0) =
      ofReal (p.1 0 * ((p.1 0) ^ pexp)⁻¹) *
        TINT_DEF_00026_nnIntegralOn lam2 (Subtype.val '' E)
          (fun q => if 0 < q 0 then ofReal ((q 0) ^ pexp)⁻¹ else 0) := by
    intro pexp p E
    let a₀ := p.1 0; let b₀ := p.1 1
    have ha₀ : 0 < a₀ := p.2
    have him : Subtype.val '' TINT_DEF_00063_rightMulSet E p =
        (fun q : Fin 2 → ℝ => ![a₀ * q 0, b₀ * q 0 + q 1]) '' (Subtype.val '' E) := by
      ext q; simp only [Set.mem_image, TINT_DEF_00063_rightMulSet]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y.1, ⟨y, hy, rfl⟩, funext fun i => ?_⟩
        change (![a₀ * y.1 0, b₀ * y.1 0 + y.1 1] : Fin 2 → ℝ) i = (affMul y p).1 i
        fin_cases i <;> simp [affMul, a₀, b₀] <;> ring
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y * p, ⟨y, hy, rfl⟩, funext fun i => ?_⟩
        change (affMul y p).1 i = (![a₀ * y.1 0, b₀ * y.1 0 + y.1 1] : Fin 2 → ℝ) i
        fin_cases i <;> simp [affMul, a₀, b₀] <;> ring
    let g : (Fin 2 → ℝ) → TINT_DEF_00015_NNExtReal := fun q =>
      (if 0 < q 0 then ofReal ((q 0) ^ pexp)⁻¹ else 0) *
        TINT_DEF_00024_nnIndicator (Subtype.val '' TINT_DEF_00063_rightMulSet E p) q
    have hsc := hnn_TR a₀ b₀ ha₀ g
    have hg_shift : (fun q : Fin 2 → ℝ => g ![a₀ * q 0, b₀ * q 0 + q 1]) =
        fun q => ofReal (a₀ ^ pexp)⁻¹ *
          ((if 0 < q 0 then ofReal ((q 0) ^ pexp)⁻¹ else 0) *
            TINT_DEF_00024_nnIndicator (Subtype.val '' E) q) := by
      funext q; dsimp only [g]; rw [him]
      have hmem_iff : (![a₀ * q 0, b₀ * q 0 + q 1] : Fin 2 → ℝ) ∈
          (fun x : Fin 2 → ℝ => ![a₀ * x 0, b₀ * x 0 + x 1]) '' (Subtype.val '' E) ↔
          q ∈ Subtype.val '' E := by
        constructor
        · rintro ⟨x, hx, hEq⟩
          have h0 : a₀ * x 0 = a₀ * q 0 := congrFun hEq 0
          have h1 : b₀ * x 0 + x 1 = b₀ * q 0 + q 1 := congrFun hEq 1
          have hx0 : x 0 = q 0 := mul_left_cancel₀ (ne_of_gt ha₀) h0
          have hx1 : x 1 = q 1 := by rw [hx0] at h1; exact add_left_cancel h1
          have hxq : x = q := funext fun i => by fin_cases i <;> assumption
          rwa [← hxq]
        · intro hq; exact ⟨q, hq, rfl⟩
      have hpos_iff : 0 < a₀ * q 0 ↔ 0 < q 0 := mul_pos_iff_of_pos_left ha₀
      by_cases hq : 0 < q 0
      · simp only [Matrix.cons_val_zero]
        rw [if_pos (hpos_iff.mpr hq), if_pos hq]
        by_cases hqE : q ∈ Subtype.val '' E
        · simp only [TINT_DEF_00024_nnIndicator, if_pos (hmem_iff.mpr hqE), if_pos hqE, mul_one]
          rw [ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt (hpos_iff.mpr hq)) _)),
            ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt ha₀) _)),
            ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hq) _)), finite_mul_finite]
          exact ext_finite (by rw [mul_pow, mul_inv, mul_comm])
        · simp only [TINT_DEF_00024_nnIndicator, if_neg (mt hmem_iff.mp hqE), if_neg hqE, mul_zero]
      · simp only [Matrix.cons_val_zero]
        rw [if_neg (mt hpos_iff.mp hq), if_neg hq, zero_mul, zero_mul, mul_zero]
    rw [hg_shift, (TINT_PRO_00032_mono_homog_null lam2 _ (fun _ => 0)).2.2.1 _ (inv_nonneg.mpr (pow_nonneg (le_of_lt ha₀) _))] at hsc
    have hm := congrArg (ofReal a₀ * ·) hsc
    have hmul_inv : ofReal a₀ * ofReal a₀⁻¹ = 1 := by
      rw [ofReal_of_nonneg (le_of_lt ha₀), ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt ha₀)), finite_mul_finite]
      exact ext_finite (mul_inv_cancel₀ (ne_of_gt ha₀))
    rw [← mul_assoc, ← mul_assoc, hmul_inv, one_mul] at hm
    have hmul_comb : ofReal a₀ * ofReal (a₀ ^ pexp)⁻¹ = ofReal (a₀ * (a₀ ^ pexp)⁻¹) := by
      rw [ofReal_of_nonneg (le_of_lt ha₀), ofReal_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt ha₀) _)),
        ofReal_of_nonneg (mul_nonneg (le_of_lt ha₀) (inv_nonneg.mpr (pow_nonneg (le_of_lt ha₀) _))),
        finite_mul_finite]
    rw [hmul_comb] at hm
    exact hm.symm
  have hL : TINT_DEF_00064_IsLeftHaarMeasure TG μL := ⟨hμLR, hμLne, hμL_inv⟩
  have hR : TINT_DEF_00064_IsRightHaarMeasure TG μR := by
    refine ⟨hμRR, hμRne, fun p E _ => ?_⟩
    have h := hright_formula 1 p E
    simp only [pow_one, mul_inv_cancel₀ (ne_of_gt p.2)] at h
    rw [ofReal_of_nonneg zero_le_one] at h
    change μR (TINT_DEF_00063_rightMulSet E p) = (1 : TINT_DEF_00015_NNExtReal) * μR E at h
    rwa [one_mul] at h
  have hΔ_eq : ∀ p : TINT_CEX_00040_AffPos,
      TINT_THM_00093_modularFunc TG hLCH μL hL p = (p.1 0)⁻¹ := by
    intro p
    have huniq := ((TINT_THM_00092_haar_uniqueness TG hLCH).1 μL (rightShiftMeasure TG p μL) hL
      (rightShiftMeasure_isLeftHaar TG μL hL p)).choose_spec.2
    symm
    refine huniq (p.1 0)⁻¹ ⟨inv_pos.mpr p.2, fun E _ => ?_⟩
    change μL (TINT_DEF_00063_rightMulSet E p) = ofReal (p.1 0)⁻¹ * μL E
    have h := hright_formula 2 p E
    have hsimp : p.1 0 * ((p.1 0) ^ 2)⁻¹ = (p.1 0)⁻¹ := by field_simp [ne_of_gt p.2]
    rwa [hsimp] at h
  have hnot_uni : ¬ TINT_PRO_00078_IsUnimodular TG hLCH μL hL := by
    intro huni
    let p2 : TINT_CEX_00040_AffPos := ⟨![2, 0], zero_lt_two⟩
    have h1 := huni p2
    rw [hΔ_eq p2] at h1
    change (2 : ℝ)⁻¹ = 1 at h1
    norm_num at h1
  have hnot_prop : ¬ (∃ c : ℝ, 0 < c ∧
      ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μR E = ofReal c * μL E) := by
    rintro ⟨c, hc, hEq⟩
    apply hnot_uni
    rw [(TINT_PRO_00078_unimodular_criteria.{0, 0, 0, 0}.1 TG hLCH μL hL).1]
    refine ⟨hL.1, hL.2.1, fun p E hE => ?_⟩
    have hEp : TINT_DEF_00063_rightMulSet E p ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
      image_mem_borelSigmaTop_homeo _ _
        ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 p⁻¹).2.1
        (fun x => by group) (fun x => by group) hE
    have h1 := hR.2.2 p E hE
    rw [hEq _ hEp, hEq E hE] at h1
    have h2 := congrArg (ofReal c⁻¹ * ·) h1
    have hinv_mul : ofReal c⁻¹ * ofReal c = 1 := by
      rw [ofReal_of_nonneg (inv_nonneg.mpr (le_of_lt hc)), ofReal_of_nonneg (le_of_lt hc), finite_mul_finite]
      exact ext_finite (inv_mul_cancel₀ (ne_of_gt hc))
    rwa [← mul_assoc, ← mul_assoc, hinv_mul, one_mul, one_mul] at h2
  exact ⟨hLCH, h2nd, hL, hR, hΔ_eq, hnot_uni, hnot_prop⟩

/-! ### `TINT-PRO-00079` (§17.7, `DC`): Convolución en `C_c(G)` -/

/-- `TINT-PRO-00079`: Convolución `(f * g)(x) := ∫_G f(y) g(y⁻¹ x) dμ(y)` respecto de una medida
de Haar izquierda `μ`. -/
noncomputable def TINT_PRO_00079_conv {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (f g : G → ℝ) : G → ℝ :=
  fun x => l1IntegralR μ (fun y => f y * g (y⁻¹ * x))

/-- Auxiliar: para `f, g ∈ C_c(G)`, la función `(x, y) ↦ f(y) g(y⁻¹ x)` pertenece a `C_c(G × G)`. -/
private lemma conv_kernel_isCc {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    {f g : G → ℝ} (hf : TINT_DEF_00060_IsCc TG.top f) (hg : TINT_DEF_00060_IsCc TG.top g) :
    TINT_DEF_00060_IsCc (TINT_DEF_00063_prodTop TG.top TG.top)
      (fun p : G × G => f p.2 * g (p.2⁻¹ * p.1)) := by
  let TP := TINT_DEF_00063_prodTop TG.top TG.top
  have hsnd : TINT_DEF_00063_IsContinuousMap TP TG.top Prod.snd := fun V hVo p hp =>
    ⟨Set.univ, V, TG.top.isOpen_univ, hVo, trivial, hp, fun q hq => hq.2⟩
  have hprod_yinvx : TINT_DEF_00063_IsContinuousMap TP TG.top (fun p : G × G => p.2⁻¹ * p.1) := by
    have hpair : TINT_DEF_00063_IsContinuousMap TP TP (fun p : G × G => (p.2⁻¹, p.1)) := by
      intro W hW p hp
      obtain ⟨U, V, hUo, hVo, hp2i, hp1, hsub⟩ := hW (p.2⁻¹, p.1) hp
      exact ⟨V, (fun x : G => x⁻¹) ⁻¹' U, hVo, TG.inv_continuous U hUo, hp1, hp2i,
        fun q hq => hsub ⟨hq.2, hq.1⟩⟩
    exact isContinuousMap_comp (ψ := fun p : G × G => p.1 * p.2) TG.mul_continuous hpair
  have hcont : TINT_DEF_00060_IsContinuousReal TP (fun p : G × G => f p.2 * g (p.2⁻¹ * p.1)) :=
    isContinuousReal_mul TP (isContinuousReal_comp_map hf.1 hsnd) (isContinuousReal_comp_map hg.1 hprod_yinvx)
  let Kf := TINT_DEF_00060_supp TG.top f
  let Kg := TINT_DEF_00060_supp TG.top g
  let Kmul := TINT_DEF_00063_setMul Kf Kg
  have hKmul_c : TINT_DEF_00060_IsCompact TG.top Kmul := by
    have hEq : (fun p : G × G => p.1 * p.2) '' (Kf ×ˢ Kg) = Kmul := by
      ext z; constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    rw [← hEq]; exact isCompact_image_of_continuous TG.mul_continuous (isCompact_prod hf.2 hg.2)
  have hTP_LCH : TINT_DEF_00060_IsLCH TP := isLCH_prod hLCH hLCH
  have hKprod_c : TINT_DEF_00060_IsCompact TP (Kmul ×ˢ Kf) := isCompact_prod hKmul_c hf.2
  have hsub : TINT_DEF_00060_supp TP (fun p : G × G => f p.2 * g (p.2⁻¹ * p.1)) ⊆ Kmul ×ˢ Kf := by
    refine closure_minimal TP (fun p hp => ?_)
      ((TINT_PRO_00070_compact_closed_and_extrema TP).1 hTP_LCH.1 hKprod_c)
    have hf2 : f p.2 ≠ 0 := fun h0 => hp (by simp [h0])
    have hg2 : g (p.2⁻¹ * p.1) ≠ 0 := fun h0 => hp (by simp [h0])
    refine ⟨⟨p.2, Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hf2,
      p.2⁻¹ * p.1, Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hg2, by group⟩,
      Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hf2⟩
  exact ⟨hcont, (TINT_PRO_00070_compact_closed_and_extrema TP).2.1 hKprod_c (isClosed_closure TP _) hsub⟩

/-- `TINT-PRO-00079` (`DC`, §17.7): Propiedades fundamentales de la convolución en `C_c(G)`:
(1) pertenencia a `C_c(G)`, soporte `supp(f * g) ⊆ supp(f) · supp(g)` y bilinealidad;
(2) desigualdad `L¹`: `∫ |f * g| dμ ≤ (∫ |f| dμ)(∫ |g| dμ)`;
(3) asociatividad `(f * g) * h = f * (g * h)`;
(4) conmutatividad `f * g = g * f` cuando `G` es abeliano. -/
theorem TINT_PRO_00079_convolution_props :
    -- (1)–(3) en todo grupo LCH con medida de Haar izquierda `μ`
    (∀ {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G),
      TINT_DEF_00063_LCHGroup TG →
      ∀ (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)),
        TINT_DEF_00064_IsLeftHaarMeasure TG μ →
      -- (1a) `f * g ∈ C_c(G)` y `supp(f * g) ⊆ supp(f) · supp(g)`
      (∀ f g : G → ℝ, TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g →
        TINT_DEF_00060_IsCc TG.top (TINT_PRO_00079_conv TG μ f g) ∧
        TINT_DEF_00060_supp TG.top (TINT_PRO_00079_conv TG μ f g) ⊆
          TINT_DEF_00063_setMul (TINT_DEF_00060_supp TG.top f) (TINT_DEF_00060_supp TG.top g)) ∧
      -- (1b) Bilinealidad
      (∀ f₁ f₂ g : G → ℝ, ∀ α β : ℝ,
        TINT_DEF_00060_IsCc TG.top f₁ → TINT_DEF_00060_IsCc TG.top f₂ → TINT_DEF_00060_IsCc TG.top g →
        TINT_PRO_00079_conv TG μ (fun x => α * f₁ x + β * f₂ x) g =
          fun x => α * TINT_PRO_00079_conv TG μ f₁ g x + β * TINT_PRO_00079_conv TG μ f₂ g x) ∧
      (∀ f g₁ g₂ : G → ℝ, ∀ α β : ℝ,
        TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g₁ → TINT_DEF_00060_IsCc TG.top g₂ →
        TINT_PRO_00079_conv TG μ f (fun x => α * g₁ x + β * g₂ x) =
          fun x => α * TINT_PRO_00079_conv TG μ f g₁ x + β * TINT_PRO_00079_conv TG μ f g₂ x) ∧
      -- (2) Desigualdad `L¹`
      (∀ f g : G → ℝ, TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g →
        l1IntegralR μ (fun x => |TINT_PRO_00079_conv TG μ f g x|) ≤
          l1IntegralR μ (fun x => |f x|) * l1IntegralR μ (fun x => |g x|)) ∧
      -- (3) Asociatividad
      (∀ f g h : G → ℝ,
        TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g → TINT_DEF_00060_IsCc TG.top h →
        TINT_PRO_00079_conv TG μ (TINT_PRO_00079_conv TG μ f g) h =
          TINT_PRO_00079_conv TG μ f (TINT_PRO_00079_conv TG μ g h))) ∧
    -- (4) Conmutatividad en grupos LCH abelianos
    (∀ {G : Type*} [CommGroup G] (TG : TINT_DEF_00063_TopGroup G),
      TINT_DEF_00063_LCHGroup TG →
      ∀ (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)),
        TINT_DEF_00064_IsLeftHaarMeasure TG μ →
      ∀ f g : G → ℝ, TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g →
        TINT_PRO_00079_conv TG μ f g = TINT_PRO_00079_conv TG μ g f) := by
  refine ⟨?_, ?_⟩
  · intro G _ TG hLCH μ hμ
    have hinvμ := (TINT_PRO_00077_haar_equiv_integral TG hLCH μ hμ.1).1.mp hμ.2.2
    have hcc_and_supp : ∀ f g : G → ℝ,
        TINT_DEF_00060_IsCc TG.top f → TINT_DEF_00060_IsCc TG.top g →
        TINT_DEF_00060_IsCc TG.top (TINT_PRO_00079_conv TG μ f g) ∧
        TINT_DEF_00060_supp TG.top (TINT_PRO_00079_conv TG μ f g) ⊆
          TINT_DEF_00063_setMul (TINT_DEF_00060_supp TG.top f) (TINT_DEF_00060_supp TG.top g) := by
      intro f g hf hg
      have hF := conv_kernel_isCc TG hLCH hf hg
      have hFub := TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1 hF
      refine ⟨hFub.1.2, ?_⟩
      let Kf := TINT_DEF_00060_supp TG.top f
      let Kg := TINT_DEF_00060_supp TG.top g
      let Kmul := TINT_DEF_00063_setMul Kf Kg
      have hKmul_c : TINT_DEF_00060_IsCompact TG.top Kmul := by
        have hEq : (fun p : G × G => p.1 * p.2) '' (Kf ×ˢ Kg) = Kmul := by
          ext z; constructor
          · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
          · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
        rw [← hEq]; exact isCompact_image_of_continuous TG.mul_continuous (isCompact_prod hf.2 hg.2)
      refine closure_minimal TG.top (fun x hx => ?_)
        ((TINT_PRO_00070_compact_closed_and_extrema TG.top).1 hLCH.1 hKmul_c)
      by_contra hxnot
      apply hx
      have h0 : (fun y => f y * g (y⁻¹ * x)) = fun _ => 0 := funext fun y => by
        by_contra hne
        have hfy : f y ≠ 0 := left_ne_zero_of_mul hne
        have hgy : g (y⁻¹ * x) ≠ 0 := right_ne_zero_of_mul hne
        exact hxnot ⟨y, Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hfy,
          y⁻¹ * x, Chapter16.LCHTopologyUrysohn.subset_closure TG.top _ hgy, by group⟩
      dsimp only [TINT_PRO_00079_conv]; rw [h0]
      have h := l1IntegralR_smul_cc TG.top hLCH μ hμ.1 (cc_zero_mod TG.top) 0; simpa using h
    refine ⟨hcc_and_supp, ?_, ?_, ?_, ?_⟩
    · -- Bilinealidad en el primer argumento
      intro f₁ f₂ g α β hf₁ hf₂ hg
      funext x
      have h1 := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
        (conv_kernel_isCc TG hLCH hf₁ hg)).1.1 x
      have h2 := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
        (conv_kernel_isCc TG hLCH hf₂ hg)).1.1 x
      have hEq : (fun y => (α * f₁ y + β * f₂ y) * g (y⁻¹ * x)) =
          fun y => α * (f₁ y * g (y⁻¹ * x)) + β * (f₂ y * g (y⁻¹ * x)) := funext fun y => by ring
      dsimp only [TINT_PRO_00079_conv]; rw [hEq]
      exact l1IntegralR_linear_cc TG.top hLCH μ hμ.1 h1 h2 α β
    · -- Bilinealidad en el segundo argumento
      intro f g₁ g₂ α β hf hg₁ hg₂
      funext x
      have h1 := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
        (conv_kernel_isCc TG hLCH hf hg₁)).1.1 x
      have h2 := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
        (conv_kernel_isCc TG hLCH hf hg₂)).1.1 x
      have hEq : (fun y => f y * (α * g₁ (y⁻¹ * x) + β * g₂ (y⁻¹ * x))) =
          fun y => α * (f y * g₁ (y⁻¹ * x)) + β * (f y * g₂ (y⁻¹ * x)) := funext fun y => by ring
      dsimp only [TINT_PRO_00079_conv]; rw [hEq]
      exact l1IntegralR_linear_cc TG.top hLCH μ hμ.1 h1 h2 α β
    · -- Desigualdad `L¹`
      intro f g hf hg
      have hf_abs := cc_abs_mod TG.top hf
      have hg_abs := cc_abs_mod TG.top hg
      have hFabs := conv_kernel_isCc TG hLCH hf_abs hg_abs
      have hFub := TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1 hFabs
      have hpt : ∀ x : G, |TINT_PRO_00079_conv TG μ f g x| ≤
          l1IntegralR μ (fun y => |f y| * |g (y⁻¹ * x)|) := by
        intro x
        have hsec := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
          (conv_kernel_isCc TG hLCH hf hg)).1.1 x
        have htri := l1IntegralR_abs_le_l1IntegralR_abs TG.top hLCH μ hμ.1 hsec
        have hEq : (fun y => |f y * g (y⁻¹ * x)|) = fun y => |f y| * |g (y⁻¹ * x)| :=
          funext fun y => abs_mul _ _
        rwa [hEq] at htri
      have hmono := l1IntegralR_mono_cc TG.top hLCH μ hμ.1
        (cc_abs_mod TG.top (hcc_and_supp f g hf hg).1) hFub.1.2 hpt
      have hiter : l1IntegralR μ (fun y => l1IntegralR μ (fun x => |f y| * |g (y⁻¹ * x)|)) =
          l1IntegralR μ (fun x => |f x|) * l1IntegralR μ (fun x => |g x|) := by
        have hinner : (fun y => l1IntegralR μ (fun x => |f y| * |g (y⁻¹ * x)|)) =
            fun y => l1IntegralR μ (fun x => |g x|) * |f y| := by
          funext y
          have hLy := ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 (fun x => |g x|) y hg_abs).1.1
          change l1IntegralR μ (fun x => |f y| * TINT_DEF_00063_leftTranslate y (fun z => |g z|) x) = _
          rw [l1IntegralR_smul_cc TG.top hLCH μ hμ.1 hLy |f y|, hinvμ y (fun x => |g x|) hg_abs, mul_comm]
        rw [hinner, l1IntegralR_smul_cc TG.top hLCH μ hμ.1 hf_abs, mul_comm]
      exact hmono.trans (le_of_eq (hFub.2.2.trans hiter))
    · -- Asociatividad `(f * g) * h = f * (g * h)`
      intro f g h hf hg hh
      funext x
      let TP := TINT_DEF_00063_prodTop TG.top TG.top
      have hfst : TINT_DEF_00063_IsContinuousMap TP TG.top Prod.fst := fun U hUo p hp =>
        ⟨U, Set.univ, hUo, TG.top.isOpen_univ, hp, trivial, fun q hq => hq.1⟩
      have hsnd : TINT_DEF_00063_IsContinuousMap TP TG.top Prod.snd := fun V hVo p hp =>
        ⟨Set.univ, V, TG.top.isOpen_univ, hVo, trivial, hp, fun q hq => hq.2⟩
      have hmap_yinvx : TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun y : G => y⁻¹ * x) :=
        isContinuousMap_comp ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 x).2.1 TG.inv_continuous
      let F : G × G → ℝ := fun p => (f p.2 * g (p.2⁻¹ * p.1)) * h (p.1⁻¹ * x)
      have hF_cc : TINT_DEF_00060_IsCc TP F :=
        cc_mul_cont_mod TP (conv_kernel_isCc TG hLCH hf hg)
          (isContinuousReal_comp_map (f := fun y => h (y⁻¹ * x))
            (isContinuousReal_comp_map hh.1 hmap_yinvx) hfst)
      have hFub := TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1 hF_cc
      -- Lado izquierdo: `((f * g) * h)(x) = ∫_y (∫_z f(z) g(z⁻¹ y) dμ(z)) h(y⁻¹ x) dμ(y)`
      have hlhs : TINT_PRO_00079_conv TG μ (TINT_PRO_00079_conv TG μ f g) h x =
          l1IntegralR μ (fun y => l1IntegralR μ (fun z => F (y, z))) := by
        dsimp only [TINT_PRO_00079_conv]
        congr 1; funext y
        have hsec := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
          (conv_kernel_isCc TG hLCH hf hg)).1.1 y
        have hEq : (fun z => F (y, z)) = fun z => h (y⁻¹ * x) * (f z * g (z⁻¹ * y)) :=
          funext fun z => by dsimp only [F]; ring
        rw [hEq, l1IntegralR_smul_cc TG.top hLCH μ hμ.1 hsec, mul_comm]
      -- Lado derecho: `(f * (g * h))(x) = ∫_z f(z) (∫_y g(z⁻¹ y) h(y⁻¹ x) dμ(y)) dμ(z)`
      have hrhs : l1IntegralR μ (fun z => l1IntegralR μ (fun y => F (y, z))) =
          TINT_PRO_00079_conv TG μ f (TINT_PRO_00079_conv TG μ g h) x := by
        dsimp only [TINT_PRO_00079_conv]
        congr 1; funext z
        have hsec_gh := (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
          (conv_kernel_isCc TG hLCH hg hh)).1.1 (z⁻¹ * x)
        have hshift := hinvμ z (fun w => g w * h (w⁻¹ * (z⁻¹ * x))) hsec_gh
        have hEqL : TINT_DEF_00063_leftTranslate z (fun w => g w * h (w⁻¹ * (z⁻¹ * x))) =
            fun y => g (z⁻¹ * y) * h (y⁻¹ * x) := by
          funext y; dsimp only [TINT_DEF_00063_leftTranslate]
          rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc z z⁻¹ x, mul_inv_cancel, one_mul]
        rw [hEqL] at hshift
        have hLy_cc : TINT_DEF_00060_IsCc TG.top (fun y => g (z⁻¹ * y) * h (y⁻¹ * x)) := by
          rw [← hEqL]
          exact ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 _ z hsec_gh).1.1
        have hEqF : (fun y => F (y, z)) = fun y => f z * (g (z⁻¹ * y) * h (y⁻¹ * x)) :=
          funext fun y => by dsimp only [F]; ring
        rw [hEqF, l1IntegralR_smul_cc TG.top hLCH μ hμ.1 hLy_cc, hshift]
      exact hlhs.trans (hFub.2.2.trans hrhs)
  · -- Parte (4): conmutatividad en grupos LCH abelianos
    intro G _ TG hLCH μ hμ f g hf hg
    have hinvμ := (TINT_PRO_00077_haar_equiv_integral TG hLCH μ hμ.1).1.mp hμ.2.2
    have huni := TINT_PRO_00078_unimodular_criteria.{0, _, 0, 0}.2.1 TG hLCH μ hμ
    have hmod := TINT_THM_00093_modular_props_and_inversion TG hLCH μ hμ
    funext x
    dsimp only [TINT_PRO_00079_conv]
    let ψ : G → ℝ := fun y => f y * g (y⁻¹ * x)
    have hψ_cc : TINT_DEF_00060_IsCc TG.top ψ :=
      (TINT_LEM_00027_continuous_fubini_radon TG.top TG.top hLCH hLCH μ μ hμ.1 hμ.1
        (conv_kernel_isCc TG hLCH hf hg)).1.1 x
    -- Traslación izquierda por `x⁻¹`: `L_{x⁻¹} ψ(y) = ψ(x y) = f(x y) g(y⁻¹)`
    have h1 := (hinvμ x⁻¹ ψ hψ_cc).symm
    have hLψ_cc : TINT_DEF_00060_IsCc TG.top (TINT_DEF_00063_leftTranslate x⁻¹ ψ) :=
      ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 ψ x⁻¹ hψ_cc).1.1
    -- Inversión `y ↦ y⁻¹` con `Δ ≡ 1`
    have h2 := hmod.2.2.2.2.2 (TINT_DEF_00063_leftTranslate x⁻¹ ψ) hLψ_cc
    have hΔ1 : (fun y => TINT_DEF_00063_leftTranslate x⁻¹ ψ y *
        TINT_THM_00093_modularFunc TG hLCH μ hμ y⁻¹) =
        TINT_DEF_00063_leftTranslate x⁻¹ ψ :=
      funext fun y => by rw [huni y⁻¹, mul_one]
    rw [hΔ1] at h2
    have hEq : TINT_DEF_00063_reflectFun (TINT_DEF_00063_leftTranslate x⁻¹ ψ) =
        fun y => g y * f (y⁻¹ * x) := by
      funext y
      dsimp only [TINT_DEF_00063_reflectFun, TINT_DEF_00063_leftTranslate, ψ]
      rw [inv_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, mul_comm (f _), mul_comm x y⁻¹]
    rw [hEq] at h2
    exact h1.trans h2.symm

end TratadoIntegracion.Chapter17.HaarExamplesConvolution
