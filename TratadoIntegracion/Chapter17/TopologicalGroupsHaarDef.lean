import TratadoIntegracion.Chapter5.ExtendedReals
import TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
import TratadoIntegracion.Chapter5.Caratheodory
import TratadoIntegracion.Chapter6.MeasurableFunctions
import TratadoIntegracion.Chapter6.LebesgueIntegralNN
import TratadoIntegracion.Chapter6.MonotoneFatou
import TratadoIntegracion.Chapter6.DominatedConvergence
import TratadoIntegracion.Chapter16.LCHTopologyUrysohn
import TratadoIntegracion.Chapter16.RadonMeasures
import TratadoIntegracion.Chapter16.RieszMarkovKakutani

/-!
# Capítulo 17, Secciones 17.2 y 17.3 — Grupos topológicos LCH, continuidad uniforme en `C_c(G)` y medidas invariantes

Certificación en nivel `lean-structural` sobre `ℝ` de los cuatro resultados de §§17.2–17.3 de
`TINT-C17 v1.0.0` (cero `AC` pleno; cero imports directos ni transitivos de módulos con elección
plena):

- `TINT-DEF-00063` (`none`, §17.2.1): Topología producto binaria `prodTop`, aplicaciones continuas
  entre espacios `TINT_DEF_00060_TopSpace`, grupos topológicos y grupos LCH, productos e inversos
  de conjuntos, entornos simétricos y operadores de traslación izquierda, derecha y reflexión.
- `TINT-PRO-00076` (`none`, §17.2.2): Homeomorfismos de grupo, caracterización de LCH en el neutro,
  estabilidad y soportes en `C_c(G)`, existencia de entornos simétricos `W^k ⊆ U`, compacidad de
  productos `K₁ × K₂` y `K₁ K₂`, y continuidad uniforme derecha e izquierda de toda `f ∈ C_c(G)`.
- `TINT-DEF-00064` (`none`, §17.3.1): Medidas invariantes izquierdas, derechas y bi-invariantes de
  Radon positivas no nulas sobre `(G, ℬ(G))`.
- `TINT-PRO-00077` (`DC`, §17.3.2): Equivalencia con la invariancia integral sobre `C_c(G)`,
  positividad estricta en abiertos no vacíos y en `C_c(G)⁺ \ {0}`, y criterio exacto de compacidad
  `μ(G) < +∞ ↔ G` compacto.
-/

namespace TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef

open TratadoIntegracion.Chapter5.ExtendedReals
open TratadoIntegracion.Chapter5.ExtendedReals.TINT_DEF_00015_NNExtReal
open TratadoIntegracion.Chapter5.SigmaAlgebrasBorel
open TratadoIntegracion.Chapter5.Caratheodory
open TratadoIntegracion.Chapter6.MeasurableFunctions
open TratadoIntegracion.Chapter6.LebesgueIntegralNN
open TratadoIntegracion.Chapter6.DominatedConvergence
open TratadoIntegracion.Chapter16.LCHTopologyUrysohn
open TratadoIntegracion.Chapter16.RadonMeasures
open TratadoIntegracion.Chapter16.RieszMarkovKakutani

/-! ### `TINT-DEF-00063` (§17.2.1, `none`): Topología producto, grupo topológico LCH y traslaciones -/

/-- `TINT-DEF-00063` (Parte 1a): Topología producto `τ_X × τ_Y` sobre `X × Y`. -/
def TINT_DEF_00063_prodTop {X Y : Type*}
    (TX : TINT_DEF_00060_TopSpace X) (TY : TINT_DEF_00060_TopSpace Y) :
    TINT_DEF_00060_TopSpace (X × Y) where
  IsOpen W := ∀ p ∈ W, ∃ U : Set X, ∃ V : Set Y,
    TX.IsOpen U ∧ TY.IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ U ×ˢ V ⊆ W
  isOpen_empty := fun _ hp => False.elim hp
  isOpen_univ := fun _ _ => ⟨Set.univ, Set.univ, TX.isOpen_univ, TY.isOpen_univ,
    trivial, trivial, fun _ _ => trivial⟩
  isOpen_inter := fun hW₁ hW₂ p hp => by
    obtain ⟨U₁, V₁, hU₁, hV₁, hp1, hp2, hsub1⟩ := hW₁ p hp.1
    obtain ⟨U₂, V₂, hU₂, hV₂, hq1, hq2, hsub2⟩ := hW₂ p hp.2
    refine ⟨U₁ ∩ U₂, V₁ ∩ V₂, TX.isOpen_inter hU₁ hU₂, TY.isOpen_inter hV₁ hV₂,
      ⟨hp1, hq1⟩, ⟨hp2, hq2⟩, fun q hq => ⟨hsub1 ⟨hq.1.1, hq.2.1⟩, hsub2 ⟨hq.1.2, hq.2.2⟩⟩⟩
  isOpen_sUnion := fun 𝒮 h𝒮 p hp => by
    obtain ⟨W, hW𝒮, hpW⟩ := hp
    obtain ⟨U, V, hUo, hVo, hp1, hp2, hsub⟩ := h𝒮 W hW𝒮 p hpW
    exact ⟨U, V, hUo, hVo, hp1, hp2, fun q hq => ⟨W, hW𝒮, hsub hq⟩⟩

/-- `TINT-DEF-00063` (Parte 1b): Continuidad general entre espacios `TINT_DEF_00060_TopSpace`. -/
def TINT_DEF_00063_IsContinuousMap {X Y : Type*}
    (TX : TINT_DEF_00060_TopSpace X) (TY : TINT_DEF_00060_TopSpace Y) (φ : X → Y) : Prop :=
  ∀ O : Set Y, TY.IsOpen O → TX.IsOpen (φ ⁻¹' O)

/-- `TINT-DEF-00063` (Parte 2a): Grupo topológico `(G, ·, τ)`. -/
structure TINT_DEF_00063_TopGroup (G : Type*) [Group G] where
  top : TINT_DEF_00060_TopSpace G
  mul_continuous :
    TINT_DEF_00063_IsContinuousMap (TINT_DEF_00063_prodTop top top) top (fun p : G × G => p.1 * p.2)
  inv_continuous :
    TINT_DEF_00063_IsContinuousMap top top (fun x : G => x⁻¹)

/-- `TINT-DEF-00063` (Parte 2b): Grupo topológico localmente compacto de Hausdorff (LCH). -/
def TINT_DEF_00063_LCHGroup {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G) : Prop :=
  TINT_DEF_00060_IsLCH TG.top

/-- `TINT-DEF-00063` (Parte 3a): Producto de subconjuntos `A · B`. -/
def TINT_DEF_00063_setMul {G : Type*} [Group G] (A B : Set G) : Set G :=
  { z : G | ∃ x ∈ A, ∃ y ∈ B, z = x * y }

/-- `TINT-DEF-00063` (Parte 3b): Traslación izquierda de un subconjunto `a · B`. -/
def TINT_DEF_00063_leftMulSet {G : Type*} [Group G] (a : G) (B : Set G) : Set G :=
  (fun x : G => a * x) '' B

/-- `TINT-DEF-00063` (Parte 3c): Traslación derecha de un subconjunto `B · a`. -/
def TINT_DEF_00063_rightMulSet {G : Type*} [Group G] (B : Set G) (a : G) : Set G :=
  (fun x : G => x * a) '' B

/-- `TINT-DEF-00063` (Parte 3d): Inverso de un subconjunto `A⁻¹`. -/
def TINT_DEF_00063_setInv {G : Type*} [Group G] (A : Set G) : Set G :=
  { z : G | z⁻¹ ∈ A }

/-- `TINT-DEF-00063` (Parte 3e): Potencias naturales de un subconjunto `A^k`. -/
def TINT_DEF_00063_setPow {G : Type*} [Group G] (A : Set G) : ℕ → Set G
  | 0 => {1}
  | k + 1 => TINT_DEF_00063_setMul (TINT_DEF_00063_setPow A k) A

/-- `TINT-DEF-00063` (Parte 3f): Subconjunto simétrico (`U⁻¹ = U`). -/
def TINT_DEF_00063_IsSymmetric {G : Type*} [Group G] (U : Set G) : Prop :=
  TINT_DEF_00063_setInv U = U

/-- `TINT-DEF-00063` (Parte 4a): Traslación izquierda `L_a f(x) = f(a⁻¹ x)`. -/
def TINT_DEF_00063_leftTranslate {G : Type*} [Group G] (a : G) (f : G → ℝ) : G → ℝ :=
  fun x => f (a⁻¹ * x)

/-- `TINT-DEF-00063` (Parte 4b): Traslación derecha `R_a f(x) = f(x a)`. -/
def TINT_DEF_00063_rightTranslate {G : Type*} [Group G] (a : G) (f : G → ℝ) : G → ℝ :=
  fun x => f (x * a)

/-- `TINT-DEF-00063` (Parte 4c): Reflexión `f̌(x) = f(x⁻¹)`. -/
def TINT_DEF_00063_reflectFun {G : Type*} [Group G] (f : G → ℝ) : G → ℝ :=
  fun x => f x⁻¹

/-! ### Auxiliares topológicos para aplicaciones continuas y conjuntos en grupos -/

lemma isContinuousMap_comp {X Y Z : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    {TZ : TINT_DEF_00060_TopSpace Z} {φ : X → Y} {ψ : Y → Z}
    (hψ : TINT_DEF_00063_IsContinuousMap TY TZ ψ)
    (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ) :
    TINT_DEF_00063_IsContinuousMap TX TZ (ψ ∘ φ) :=
  fun O hO => hφ (ψ ⁻¹' O) (hψ O hO)

lemma isContinuousReal_comp_map {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    {φ : X → Y} {f : Y → ℝ}
    (hf : TINT_DEF_00060_IsContinuousReal TY f)
    (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ) :
    TINT_DEF_00060_IsContinuousReal TX (f ∘ φ) :=
  fun W hW => hφ (f ⁻¹' W) (hf W hW)

lemma isCompact_image_of_continuous {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    {φ : X → Y} (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ)
    {K : Set X} (hK : TINT_DEF_00060_IsCompact TX K) :
    TINT_DEF_00060_IsCompact TY (φ '' K) := by
  classical
  intro 𝒰 h𝒰 hcov
  let 𝒱 : Set (Set X) := { V : Set X | ∃ U ∈ 𝒰, V = φ ⁻¹' U }
  have h𝒱o : ∀ V ∈ 𝒱, TX.IsOpen V := by
    rintro V ⟨U, hU, rfl⟩
    exact hφ U (h𝒰 U hU)
  have hKcov : K ⊆ ⋃₀ 𝒱 := by
    intro x hxK
    obtain ⟨U, hU, hφxU⟩ := hcov ⟨x, hxK, rfl⟩
    exact ⟨φ ⁻¹' U, ⟨U, hU, rfl⟩, hφxU⟩
  obtain ⟨ℱV, hℱVsub, hKfin⟩ := hK 𝒱 h𝒱o hKcov
  let pickU : Set X → Set Y := fun V =>
    if h : ∃ U ∈ 𝒰, V = φ ⁻¹' U then h.choose else ∅
  have hpick_mem : ∀ V ∈ ℱV, pickU V ∈ 𝒰 := fun V hV => by
    have h : ∃ U ∈ 𝒰, V = φ ⁻¹' U := hℱVsub V hV
    dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.1
  have hpick_eq : ∀ V ∈ ℱV, V = φ ⁻¹' pickU V := fun V hV => by
    have h : ∃ U ∈ 𝒰, V = φ ⁻¹' U := hℱVsub V hV
    dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.2
  refine ⟨ℱV.image pickU, ?_, ?_⟩
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
    exact hpick_mem V hV
  · rintro y ⟨x, hxK, rfl⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (hKfin hxK)
    rw [hpick_eq V hV] at hxV
    exact Set.mem_iUnion₂.mpr ⟨pickU V, Finset.mem_image_of_mem pickU hV, hxV⟩

lemma closure_image_homeo {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (φ : X → Y) (ψ : Y → X)
    (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ)
    (hψ : TINT_DEF_00063_IsContinuousMap TY TX ψ)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x) (A : Set X) :
    TINT_DEF_00060_closure TY (φ '' A) = φ '' TINT_DEF_00060_closure TX A := by
  ext y
  rw [mem_closure_iff]
  constructor
  · intro hy
    refine ⟨ψ y, ?_, hφψ y⟩
    rw [mem_closure_iff]
    intro U hUo hψyU
    have hVo : TY.IsOpen (ψ ⁻¹' U) := hψ U hUo
    obtain ⟨z, hzV, ⟨a, haA, rfl⟩⟩ := hy (ψ ⁻¹' U) hVo hψyU
    refine ⟨a, ?_, haA⟩
    simpa [Set.mem_preimage, hψφ a] using hzV
  · rintro ⟨x, hxcl, rfl⟩ V hVo hφxV
    have hUo : TX.IsOpen (φ ⁻¹' V) := hφ V hVo
    obtain ⟨a, haU, haA⟩ := (mem_closure_iff TX).mp hxcl (φ ⁻¹' V) hUo hφxV
    exact ⟨φ a, haU, ⟨a, haA, rfl⟩⟩

lemma isOpen_leftMulSet {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G)
    (a : G) {U : Set G} (hUo : TG.top.IsOpen U) :
    TG.top.IsOpen (TINT_DEF_00063_leftMulSet a U) := by
  have hcont_left : TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => a⁻¹ * x) := by
    have hpair : TINT_DEF_00063_IsContinuousMap TG.top
        (TINT_DEF_00063_prodTop TG.top TG.top) (fun x => (a⁻¹, x)) := by
      intro W hW
      refine isOpen_of_forall_mem TG.top fun x hx => ?_
      obtain ⟨U₁, U₂, _, hU₂o, haU₁, hxU₂, hsub⟩ := hW (a⁻¹, x) hx
      exact ⟨U₂, hU₂o, hxU₂, fun z hz => hsub ⟨haU₁, hz⟩⟩
    exact isContinuousMap_comp (ψ := fun p : G × G => p.1 * p.2) TG.mul_continuous hpair
  have hEq : TINT_DEF_00063_leftMulSet a U = (fun x => a⁻¹ * x) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simp [hy]
    · intro hx; exact ⟨a⁻¹ * x, hx, by simp⟩
  rw [hEq]
  exact hcont_left U hUo

lemma isOpen_rightMulSet {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G)
    (a : G) {U : Set G} (hUo : TG.top.IsOpen U) :
    TG.top.IsOpen (TINT_DEF_00063_rightMulSet U a) := by
  have hcont_right : TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => x * a⁻¹) := by
    have hpair : TINT_DEF_00063_IsContinuousMap TG.top
        (TINT_DEF_00063_prodTop TG.top TG.top) (fun x => (x, a⁻¹)) := by
      intro W hW
      refine isOpen_of_forall_mem TG.top fun x hx => ?_
      obtain ⟨U₁, U₂, hU₁o, _, hxU₁, haU₂, hsub⟩ := hW (x, a⁻¹) hx
      exact ⟨U₁, hU₁o, hxU₁, fun z hz => hsub ⟨hz, haU₂⟩⟩
    exact isContinuousMap_comp (ψ := fun p : G × G => p.1 * p.2) TG.mul_continuous hpair
  have hEq : TINT_DEF_00063_rightMulSet U a = (fun x => x * a⁻¹) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simp [hy]
    · intro hx; exact ⟨x * a⁻¹, hx, by simp⟩
  rw [hEq]
  exact hcont_right U hUo

lemma isOpen_setInv {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G)
    {U : Set G} (hUo : TG.top.IsOpen U) :
    TG.top.IsOpen (TINT_DEF_00063_setInv U) :=
  TG.inv_continuous U hUo

lemma mem_setMul_iff {G : Type*} [Group G] {A B : Set G} {z : G} :
    z ∈ TINT_DEF_00063_setMul A B ↔ ∃ x ∈ A, ∃ y ∈ B, z = x * y := Iff.rfl

lemma setPow_one {G : Type*} [Group G] (A : Set G) :
    TINT_DEF_00063_setPow A 1 = A := by
  ext z
  simp [TINT_DEF_00063_setPow, TINT_DEF_00063_setMul]

lemma setPow_two {G : Type*} [Group G] (A : Set G) :
    TINT_DEF_00063_setPow A 2 = TINT_DEF_00063_setMul A A := by
  ext z
  simp [TINT_DEF_00063_setPow, TINT_DEF_00063_setMul]

lemma setMul_mono {G : Type*} [Group G] {A₁ A₂ B₁ B₂ : Set G}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    TINT_DEF_00063_setMul A₁ B₁ ⊆ TINT_DEF_00063_setMul A₂ B₂ := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hA hx, y, hB hy, rfl⟩

lemma setPow_mono {G : Type*} [Group G] {A B : Set G} (hAB : A ⊆ B) (k : ℕ) :
    TINT_DEF_00063_setPow A k ⊆ TINT_DEF_00063_setPow B k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact setMul_mono ih hAB

lemma one_mem_setPow {G : Type*} [Group G] {A : Set G} (h1 : (1 : G) ∈ A) (k : ℕ) :
    (1 : G) ∈ TINT_DEF_00063_setPow A k := by
  induction k with
  | zero => exact Set.mem_singleton 1
  | succ k ih => exact ⟨1, ih, 1, h1, (mul_one 1).symm⟩

/-! ### `TINT-PRO-00076` (§17.2.2, `none`): Homogeneidad, compacidad de productos y uniformidad -/

/-- `TINT-PRO-00076` (Parte 1): Las traslaciones y la inversión son homeomorfismos, un grupo de
Hausdorff es LCH si y solo si el neutro posee un entorno compacto, y `C_c(G)` es estable bajo
`L_a`, `R_a` y reflexión con transformación exacta de soportes. -/
theorem TINT_PRO_00076_group_homeomorphisms_and_cc {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) :
    (∀ a : G,
      TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => a * x) ∧
      TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => x * a) ∧
      TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => x⁻¹)) ∧
    (TINT_DEF_00060_IsHausdorff TG.top →
      (TINT_DEF_00063_LCHGroup TG ↔
        ∃ U K : Set G, TG.top.IsOpen U ∧ (1 : G) ∈ U ∧
          TINT_DEF_00060_IsCompact TG.top K ∧ U ⊆ K)) ∧
    (∀ (f : G → ℝ) (a : G), TINT_DEF_00060_IsCc TG.top f →
      (TINT_DEF_00060_IsCc TG.top (TINT_DEF_00063_leftTranslate a f) ∧
        TINT_DEF_00060_supp TG.top (TINT_DEF_00063_leftTranslate a f) =
          TINT_DEF_00063_leftMulSet a (TINT_DEF_00060_supp TG.top f)) ∧
      (TINT_DEF_00060_IsCc TG.top (TINT_DEF_00063_rightTranslate a f) ∧
        TINT_DEF_00060_supp TG.top (TINT_DEF_00063_rightTranslate a f) =
          TINT_DEF_00063_rightMulSet (TINT_DEF_00060_supp TG.top f) a⁻¹) ∧
      (TINT_DEF_00060_IsCc TG.top (TINT_DEF_00063_reflectFun f) ∧
        TINT_DEF_00060_supp TG.top (TINT_DEF_00063_reflectFun f) =
          TINT_DEF_00063_setInv (TINT_DEF_00060_supp TG.top f))) := by
  have hleft_cont : ∀ a : G, TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => a * x) := by
    intro a O hO
    have hEq : (fun x : G => a * x) ⁻¹' O = TINT_DEF_00063_leftMulSet a⁻¹ O := by
      ext x
      constructor
      · intro hx; exact ⟨a * x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩; simp [hy]
    rw [hEq]
    exact isOpen_leftMulSet TG a⁻¹ hO
  have hright_cont : ∀ a : G, TINT_DEF_00063_IsContinuousMap TG.top TG.top (fun x => x * a) := by
    intro a O hO
    have hEq : (fun x : G => x * a) ⁻¹' O = TINT_DEF_00063_rightMulSet O a⁻¹ := by
      ext x
      constructor
      · intro hx; exact ⟨x * a, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩; simp [hy]
    rw [hEq]
    exact isOpen_rightMulSet TG a⁻¹ hO
  refine ⟨fun a => ⟨hleft_cont a, hright_cont a, TG.inv_continuous⟩, ?_, ?_⟩
  · intro hT
    constructor
    · intro hLCH
      obtain ⟨V, h1V, hVo, hclVc⟩ := hLCH.2 1
      exact ⟨V, TINT_DEF_00060_closure TG.top V, hVo, h1V, hclVc, subset_closure TG.top V⟩
    · rintro ⟨U, K, hUo, h1U, hKc, hUK⟩
      refine ⟨hT, fun x => ?_⟩
      refine ⟨TINT_DEF_00063_leftMulSet x U, ⟨1, h1U, mul_one x⟩,
        isOpen_leftMulSet TG x hUo, ?_⟩
      have hxKc : TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00063_leftMulSet x K) :=
        isCompact_image_of_continuous (hleft_cont x) hKc
      have hxKcl : TINT_DEF_00060_IsClosed TG.top (TINT_DEF_00063_leftMulSet x K) :=
        (TINT_PRO_00070_compact_closed_and_extrema TG.top).1 hT hxKc
      have hsub : TINT_DEF_00060_closure TG.top (TINT_DEF_00063_leftMulSet x U) ⊆
          TINT_DEF_00063_leftMulSet x K :=
        closure_minimal TG.top (Set.image_mono hUK) hxKcl
      exact (TINT_PRO_00070_compact_closed_and_extrema TG.top).2.1 hxKc
        (isClosed_closure TG.top _) hsub
  · intro f a hf
    refine ⟨?_, ?_, ?_⟩
    · have hsupp : TINT_DEF_00060_supp TG.top (TINT_DEF_00063_leftTranslate a f) =
          TINT_DEF_00063_leftMulSet a (TINT_DEF_00060_supp TG.top f) := by
        unfold TINT_DEF_00060_supp TINT_DEF_00063_leftMulSet
        have hnz : { x : G | TINT_DEF_00063_leftTranslate a f x ≠ 0 } =
            (fun y => a * y) '' { y : G | f y ≠ 0 } := by
          ext x
          constructor
          · intro hx; exact ⟨a⁻¹ * x, hx, by simp⟩
          · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_leftTranslate] using hy
        rw [hnz]
        exact closure_image_homeo (fun y => a * y) (fun x => a⁻¹ * x)
          (hleft_cont a) (hleft_cont a⁻¹) (fun x => by simp) (fun y => by simp) _
      refine ⟨⟨isContinuousReal_comp_map hf.1 (hleft_cont a⁻¹), ?_⟩, hsupp⟩
      rw [hsupp]
      exact isCompact_image_of_continuous (hleft_cont a) hf.2
    · have hsupp : TINT_DEF_00060_supp TG.top (TINT_DEF_00063_rightTranslate a f) =
          TINT_DEF_00063_rightMulSet (TINT_DEF_00060_supp TG.top f) a⁻¹ := by
        unfold TINT_DEF_00060_supp TINT_DEF_00063_rightMulSet
        have hnz : { x : G | TINT_DEF_00063_rightTranslate a f x ≠ 0 } =
            (fun y => y * a⁻¹) '' { y : G | f y ≠ 0 } := by
          ext x
          constructor
          · intro hx; exact ⟨x * a, hx, by simp⟩
          · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_rightTranslate] using hy
        rw [hnz]
        exact closure_image_homeo (fun y => y * a⁻¹) (fun x => x * a)
          (hright_cont a⁻¹) (hright_cont a) (fun x => by simp) (fun y => by simp) _
      refine ⟨⟨isContinuousReal_comp_map hf.1 (hright_cont a), ?_⟩, hsupp⟩
      rw [hsupp]
      exact isCompact_image_of_continuous (hright_cont a⁻¹) hf.2
    · have hsupp : TINT_DEF_00060_supp TG.top (TINT_DEF_00063_reflectFun f) =
          TINT_DEF_00063_setInv (TINT_DEF_00060_supp TG.top f) := by
        unfold TINT_DEF_00060_supp
        have hnz : { x : G | TINT_DEF_00063_reflectFun f x ≠ 0 } =
            (fun y : G => y⁻¹) '' { y : G | f y ≠ 0 } := by
          ext x
          constructor
          · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
          · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_reflectFun] using hy
        have hinv_im : ∀ A : Set G, (fun y : G => y⁻¹) '' A = TINT_DEF_00063_setInv A := by
          intro A; ext x
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
          · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
        rw [hnz, closure_image_homeo (fun y : G => y⁻¹) (fun x : G => x⁻¹)
          TG.inv_continuous TG.inv_continuous inv_inv inv_inv, hinv_im]
      refine ⟨⟨isContinuousReal_comp_map hf.1 TG.inv_continuous, ?_⟩, hsupp⟩
      rw [hsupp]
      have hinv_im : TINT_DEF_00063_setInv (TINT_DEF_00060_supp TG.top f) =
          (fun y : G => y⁻¹) '' TINT_DEF_00060_supp TG.top f := by
        ext x
        constructor
        · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
        · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
      rw [hinv_im]
      exact isCompact_image_of_continuous TG.inv_continuous hf.2

/-- Lema del tubo en `prodTop`: compacidad del producto de dos compactos (sin elección). -/
lemma isCompact_prod {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    {K₁ : Set X} {K₂ : Set Y}
    (hK₁ : TINT_DEF_00060_IsCompact TX K₁) (hK₂ : TINT_DEF_00060_IsCompact TY K₂) :
    TINT_DEF_00060_IsCompact (TINT_DEF_00063_prodTop TX TY) (K₁ ×ˢ K₂) := by
  classical
  intro 𝒪 h𝒪 hcov
  let 𝒜 : Set (Set X) :=
    { A : Set X | TX.IsOpen A ∧ ∃ ℱ : Finset (Set (X × Y)),
      (∀ O ∈ ℱ, O ∈ 𝒪) ∧ A ×ˢ K₂ ⊆ ⋃ O ∈ ℱ, O }
  have h𝒜cov : K₁ ⊆ ⋃₀ 𝒜 := by
    intro x hxK₁
    let 𝒱 : Set (Set Y) :=
      { V : Set Y | TY.IsOpen V ∧ ∃ U : Set X, ∃ O ∈ 𝒪, TX.IsOpen U ∧ x ∈ U ∧ U ×ˢ V ⊆ O }
    have h𝒱cov : K₂ ⊆ ⋃₀ 𝒱 := by
      intro y hyK₂
      obtain ⟨O, hO𝒪, hxyO⟩ := hcov (show (x, y) ∈ K₁ ×ˢ K₂ from ⟨hxK₁, hyK₂⟩)
      obtain ⟨U, V, hUo, hVo, hxU, hyV, hUVO⟩ := h𝒪 O hO𝒪 (x, y) hxyO
      exact ⟨V, ⟨hVo, U, O, hO𝒪, hUo, hxU, hUVO⟩, hyV⟩
    obtain ⟨ℱV, hℱVsub, hK₂fin⟩ := hK₂ 𝒱 (fun _ h => h.1) h𝒱cov
    let pickU : Set Y → Set X := fun V =>
      if h : ∃ U : Set X, ∃ O ∈ 𝒪, TX.IsOpen U ∧ x ∈ U ∧ U ×ˢ V ⊆ O then h.choose else Set.univ
    let pickO : Set Y → Set (X × Y) := fun V =>
      if h : ∃ U : Set X, ∃ O ∈ 𝒪, TX.IsOpen U ∧ x ∈ U ∧ U ×ˢ V ⊆ O then
        h.choose_spec.choose
      else ∅
    have hUopen : ∀ V ∈ ℱV, TX.IsOpen (pickU V) := fun V hV => by
      have h := (hℱVsub V hV).2
      dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.choose_spec.2.1
    have hxU : ∀ V ∈ ℱV, x ∈ pickU V := fun V hV => by
      have h := (hℱVsub V hV).2
      dsimp only [pickU]; rw [dif_pos h]; exact h.choose_spec.choose_spec.2.2.1
    have hOmem : ∀ V ∈ ℱV, pickO V ∈ 𝒪 := fun V hV => by
      have h := (hℱVsub V hV).2
      dsimp only [pickO]; rw [dif_pos h]; exact h.choose_spec.choose_spec.1
    have hUVO : ∀ V ∈ ℱV, pickU V ×ˢ V ⊆ pickO V := fun V hV => by
      have h := (hℱVsub V hV).2
      dsimp only [pickU, pickO]; rw [dif_pos h, dif_pos h]; exact h.choose_spec.choose_spec.2.2.2
    let A : Set X := ⋂ V ∈ ℱV, pickU V
    refine ⟨A, ⟨isOpen_finset_biInter TX ℱV hUopen, ℱV.image pickO, ?_, ?_⟩,
      Set.mem_iInter₂.mpr hxU⟩
    · intro O hO
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hO
      exact hOmem V hV
    · rintro ⟨x', y'⟩ ⟨hx'A, hy'K₂⟩
      obtain ⟨V, hV, hy'V⟩ := Set.mem_iUnion₂.mp (hK₂fin hy'K₂)
      have hx'U : x' ∈ pickU V := Set.mem_iInter₂.mp hx'A V hV
      exact Set.mem_iUnion₂.mpr ⟨pickO V, Finset.mem_image_of_mem pickO hV,
        hUVO V hV ⟨hx'U, hy'V⟩⟩
  obtain ⟨ℱA, hℱAsub, hK₁fin⟩ := hK₁ 𝒜 (fun _ h => h.1) h𝒜cov
  let pickℱ : Set X → Finset (Set (X × Y)) := fun A =>
    if h : ∃ ℱ : Finset (Set (X × Y)), (∀ O ∈ ℱ, O ∈ 𝒪) ∧ A ×ˢ K₂ ⊆ ⋃ O ∈ ℱ, O then
      h.choose
    else ∅
  refine ⟨ℱA.biUnion pickℱ, ?_, ?_⟩
  · intro O hO
    obtain ⟨A, hA, hOA⟩ := Finset.mem_biUnion.mp hO
    have h := (hℱAsub A hA).2
    dsimp only [pickℱ] at hOA; rw [dif_pos h] at hOA
    exact h.choose_spec.1 O hOA
  · rintro ⟨x, y⟩ ⟨hxK₁, hyK₂⟩
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hK₁fin hxK₁)
    have h := (hℱAsub A hA).2
    have hsub : A ×ˢ K₂ ⊆ ⋃ O ∈ pickℱ A, O := by
      dsimp only [pickℱ]; rw [dif_pos h]; exact h.choose_spec.2
    obtain ⟨O, hOA, hxyO⟩ := Set.mem_iUnion₂.mp (hsub ⟨hxA, hyK₂⟩)
    exact Set.mem_iUnion₂.mpr ⟨O, Finset.mem_biUnion.mpr ⟨A, hA, hOA⟩, hxyO⟩

lemma isLCH_prod {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (hX : TINT_DEF_00060_IsLCH TX) (hY : TINT_DEF_00060_IsLCH TY) :
    TINT_DEF_00060_IsLCH (TINT_DEF_00063_prodTop TX TY) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun h => hne (Prod.ext hx h)
      obtain ⟨V₁, V₂, hV₁, hV₂, hy₁, hy₂, hdisj⟩ := hY.1 y₁ y₂ hy
      refine ⟨Set.univ ×ˢ V₁, Set.univ ×ˢ V₂,
        fun p hp => ⟨Set.univ, V₁, TX.isOpen_univ, hV₁, trivial, hp.2, Set.Subset.rfl⟩,
        fun p hp => ⟨Set.univ, V₂, TX.isOpen_univ, hV₂, trivial, hp.2, Set.Subset.rfl⟩,
        ⟨trivial, hy₁⟩, ⟨trivial, hy₂⟩, ?_⟩
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      exact Set.disjoint_left.mp hdisj hp₁.2 hp₂.2
    · obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ := hX.1 x₁ x₂ hx
      refine ⟨U₁ ×ˢ Set.univ, U₂ ×ˢ Set.univ,
        fun p hp => ⟨U₁, Set.univ, hU₁, TY.isOpen_univ, hp.1, trivial, Set.Subset.rfl⟩,
        fun p hp => ⟨U₂, Set.univ, hU₂, TY.isOpen_univ, hp.1, trivial, Set.Subset.rfl⟩,
        ⟨hx₁, trivial⟩, ⟨hx₂, trivial⟩, ?_⟩
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      exact Set.disjoint_left.mp hdisj hp₁.1 hp₂.1
  · rintro ⟨x, y⟩
    obtain ⟨U, hxU, hUo, hclUc⟩ := hX.2 x
    obtain ⟨V, hyV, hVo, hclVc⟩ := hY.2 y
    refine ⟨U ×ˢ V, ⟨hxU, hyV⟩,
      fun p hp => ⟨U, V, hUo, hVo, hp.1, hp.2, Set.Subset.rfl⟩, ?_⟩
    have hprod_comp : TINT_DEF_00060_IsCompact (TINT_DEF_00063_prodTop TX TY)
        (TINT_DEF_00060_closure TX U ×ˢ TINT_DEF_00060_closure TY V) :=
      isCompact_prod hclUc hclVc
    have hprod_closed : TINT_DEF_00060_IsClosed (TINT_DEF_00063_prodTop TX TY)
        (TINT_DEF_00060_closure TX U ×ˢ TINT_DEF_00060_closure TY V) := by
      intro p hp
      have hnot : ¬ (p.1 ∈ TINT_DEF_00060_closure TX U ∧ p.2 ∈ TINT_DEF_00060_closure TY V) := hp
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · refine ⟨(TINT_DEF_00060_closure TX U)ᶜ, Set.univ, isClosed_closure TX U,
          TY.isOpen_univ, h1, trivial, fun q hq hqmem => hq.1 hqmem.1⟩
      · refine ⟨Set.univ, (TINT_DEF_00060_closure TY V)ᶜ, TX.isOpen_univ,
          isClosed_closure TY V, trivial, h2, fun q hq hqmem => hq.2 hqmem.2⟩
    have hsub : TINT_DEF_00060_closure (TINT_DEF_00063_prodTop TX TY) (U ×ˢ V) ⊆
        TINT_DEF_00060_closure TX U ×ˢ TINT_DEF_00060_closure TY V :=
      closure_minimal _ (Set.prod_mono (subset_closure TX U) (subset_closure TY V)) hprod_closed
    exact (TINT_PRO_00070_compact_closed_and_extrema _).2.1 hprod_comp
      (isClosed_closure _ _) hsub

private lemma symmetric_nbhd_pow {G : Type*} [Group G] (TG : TINT_DEF_00063_TopGroup G)
    (U : Set G) (hUo : TG.top.IsOpen U) (h1U : (1 : G) ∈ U) (k : ℕ) (hk : 1 ≤ k) :
    ∃ W : Set G, TG.top.IsOpen W ∧ (1 : G) ∈ W ∧ TINT_DEF_00063_IsSymmetric W ∧
      TINT_DEF_00063_setPow W k ⊆ U := by
  have hsym2 : ∀ (V : Set G), TG.top.IsOpen V → (1 : G) ∈ V →
      ∃ W : Set G, TG.top.IsOpen W ∧ (1 : G) ∈ W ∧ TINT_DEF_00063_IsSymmetric W ∧
        TINT_DEF_00063_setMul W W ⊆ V := by
    intro V hVo h1V
    have hm : (TINT_DEF_00063_prodTop TG.top TG.top).IsOpen ((fun p : G × G => p.1 * p.2) ⁻¹' V) :=
      TG.mul_continuous V hVo
    obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, h1U₂, hsub⟩ := hm (1, 1) (by simpa using h1V)
    let W : Set G := (U₁ ∩ U₂) ∩ (TINT_DEF_00063_setInv U₁ ∩ TINT_DEF_00063_setInv U₂)
    have hWo : TG.top.IsOpen W :=
      TG.top.isOpen_inter (TG.top.isOpen_inter hU₁o hU₂o)
        (TG.top.isOpen_inter (isOpen_setInv TG hU₁o) (isOpen_setInv TG hU₂o))
    have h1W : (1 : G) ∈ W := by
      refine ⟨⟨h1U₁, h1U₂⟩, ?_, ?_⟩ <;> simpa [TINT_DEF_00063_setInv]
    have hsym : TINT_DEF_00063_IsSymmetric W := by
      ext x
      simp only [W, TINT_DEF_00063_setInv, Set.mem_inter_iff, Set.mem_setOf_eq, inv_inv]
      tauto
    refine ⟨W, hWo, h1W, hsym, ?_⟩
    rintro z ⟨x, hxW, y, hyW, rfl⟩
    exact hsub (show (x, y) ∈ U₁ ×ˢ U₂ from ⟨hxW.1.1, hyW.1.2⟩)
  induction k generalizing U with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      let W : Set G := U ∩ TINT_DEF_00063_setInv U
      refine ⟨W, TG.top.isOpen_inter hUo (isOpen_setInv TG hUo),
        ⟨h1U, by simpa [TINT_DEF_00063_setInv] using h1U⟩, ?_, ?_⟩
      · ext x; simp only [W, TINT_DEF_00063_setInv, Set.mem_inter_iff, Set.mem_setOf_eq, inv_inv]
        tauto
      · rw [setPow_one]; exact Set.inter_subset_left
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      obtain ⟨W₁, hW₁o, h1W₁, hW₁sym, hW₁sq⟩ := hsym2 U hUo h1U
      obtain ⟨W₂, hW₂o, h1W₂, hW₂sym, hW₂pow⟩ := ih W₁ hW₁o h1W₁ hm1
      let W : Set G := W₁ ∩ W₂
      have hWo : TG.top.IsOpen W := TG.top.isOpen_inter hW₁o hW₂o
      have h1W : (1 : G) ∈ W := ⟨h1W₁, h1W₂⟩
      have hWsym : TINT_DEF_00063_IsSymmetric W := by
        ext x
        have h1 : x⁻¹ ∈ W₁ ↔ x ∈ W₁ := by
          simpa [TINT_DEF_00063_setInv] using Set.ext_iff.mp hW₁sym x
        have h2 : x⁻¹ ∈ W₂ ↔ x ∈ W₂ := by
          simpa [TINT_DEF_00063_setInv] using Set.ext_iff.mp hW₂sym x
        simp only [W, TINT_DEF_00063_setInv, Set.mem_inter_iff, Set.mem_setOf_eq, h1, h2]
      refine ⟨W, hWo, h1W, hWsym, ?_⟩
      have hstep : TINT_DEF_00063_setPow W (m + 1) ⊆ TINT_DEF_00063_setMul W₁ W₁ := by
        change TINT_DEF_00063_setMul (TINT_DEF_00063_setPow W m) W ⊆ TINT_DEF_00063_setMul W₁ W₁
        exact setMul_mono ((setPow_mono Set.inter_subset_right m).trans hW₂pow)
          Set.inter_subset_left
      exact hstep.trans hW₁sq

/-- `TINT-PRO-00076` (Parte 2): Entornos abiertos simétricos `W^k ⊆ U`, compacidad de `K₁ × K₂`
y de `K₁⁻¹`, `K₁ · K₂`. -/
theorem TINT_PRO_00076_symmetric_nbhd_and_compact_prod {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) :
    (∀ (U : Set G), TG.top.IsOpen U → (1 : G) ∈ U → ∀ k : ℕ, 1 ≤ k →
      ∃ W : Set G, TG.top.IsOpen W ∧ (1 : G) ∈ W ∧ TINT_DEF_00063_IsSymmetric W ∧
        TINT_DEF_00063_setPow W k ⊆ U) ∧
    (∀ {X Y : Type*} (TX : TINT_DEF_00060_TopSpace X) (TY : TINT_DEF_00060_TopSpace Y)
      {K₁ : Set X} {K₂ : Set Y},
      TINT_DEF_00060_IsCompact TX K₁ → TINT_DEF_00060_IsCompact TY K₂ →
      TINT_DEF_00060_IsCompact (TINT_DEF_00063_prodTop TX TY) (K₁ ×ˢ K₂)) ∧
    (∀ {K₁ K₂ : Set G}, TINT_DEF_00060_IsCompact TG.top K₁ → TINT_DEF_00060_IsCompact TG.top K₂ →
      TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00063_setInv K₁) ∧
      TINT_DEF_00060_IsCompact TG.top (TINT_DEF_00063_setMul K₁ K₂)) := by
  refine ⟨symmetric_nbhd_pow TG, fun _ _ _ _ h1 h2 => isCompact_prod h1 h2, ?_⟩
  · intro K₁ K₂ hK₁ hK₂
    constructor
    · have hEq : TINT_DEF_00063_setInv K₁ = (fun x : G => x⁻¹) '' K₁ := by
        ext x
        constructor
        · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
        · rintro ⟨y, hy, rfl⟩; simpa [TINT_DEF_00063_setInv] using hy
      rw [hEq]
      exact isCompact_image_of_continuous TG.inv_continuous hK₁
    · have hEq : TINT_DEF_00063_setMul K₁ K₂ = (fun p : G × G => p.1 * p.2) '' (K₁ ×ˢ K₂) := by
        ext z
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
      rw [hEq]
      exact isCompact_image_of_continuous TG.mul_continuous (isCompact_prod hK₁ hK₂)

/-- `TINT-PRO-00076` (Parte 3): Continuidad uniforme derecha e izquierda de toda `f ∈ C_c(G)` con
un único entorno abierto simétrico `V` de `1`. -/
theorem TINT_PRO_00076_cc_uniform_continuity {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) {f : G → ℝ} (hf : TINT_DEF_00060_IsCc TG.top f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ TINT_DEF_00063_IsSymmetric V ∧
      (∀ x y : G, y⁻¹ * x ∈ V → |f x - f y| < ε) ∧
      (∀ x y : G, x * y⁻¹ ∈ V → |f x - f y| < ε) ∧
      (∀ s ∈ V, ∀ x : G,
        |TINT_DEF_00063_rightTranslate s f x - f x| < ε ∧
        |TINT_DEF_00063_leftTranslate s f x - f x| < ε) := by
  classical
  have hright_unif : ∀ (g : G → ℝ), TINT_DEF_00060_IsCc TG.top g →
      ∃ V : Set G, TG.top.IsOpen V ∧ (1 : G) ∈ V ∧ TINT_DEF_00063_IsSymmetric V ∧
        (∀ x y : G, y⁻¹ * x ∈ V → |g x - g y| < ε) := by
    intro g hg
    let K := TINT_DEF_00060_supp TG.top g
    let 𝒰 : Set (Set G) :=
      { U : Set G | TG.top.IsOpen U ∧ ∃ z ∈ K, ∃ W : Set G,
        TG.top.IsOpen W ∧ (1 : G) ∈ W ∧ TINT_DEF_00063_IsSymmetric W ∧
        U = TINT_DEF_00063_leftMulSet z W ∧
        ∀ w ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W), |g w - g z| < ε / 2 }
    have h𝒰cov : K ⊆ ⋃₀ 𝒰 := by
      intro z hzK
      have hOz : TG.top.IsOpen (g ⁻¹' { r : ℝ | g z - ε / 2 < r ∧ r < g z + ε / 2 }) :=
        hg.1 _ (isRealOpen_Ioo _ _)
      let O := g ⁻¹' { r : ℝ | g z - ε / 2 < r ∧ r < g z + ε / 2 }
      have hzO : z ∈ O := by
        show g z - ε / 2 < g z ∧ g z < g z + ε / 2; constructor <;> linarith
      have h1zO : (1 : G) ∈ TINT_DEF_00063_leftMulSet z⁻¹ O := ⟨z, hzO, inv_mul_cancel z⟩
      have hzOo : TG.top.IsOpen (TINT_DEF_00063_leftMulSet z⁻¹ O) := isOpen_leftMulSet TG z⁻¹ hOz
      obtain ⟨W, hWo, h1W, hWsym, hW2⟩ :=
        symmetric_nbhd_pow TG _ hzOo h1zO 2 (by omega)
      rw [setPow_two] at hW2
      refine ⟨TINT_DEF_00063_leftMulSet z W, ⟨isOpen_leftMulSet TG z hWo,
        z, hzK, W, hWo, h1W, hWsym, rfl, ?_⟩, ⟨1, h1W, mul_one z⟩⟩
      rintro w ⟨u, huW2, rfl⟩
      obtain ⟨v, hvO, hvEq⟩ := hW2 huW2
      have hzv : z * u = v := by rw [← hvEq, mul_inv_cancel_left]
      dsimp only
      rw [hzv]
      exact abs_lt.mpr ⟨by linarith [hvO.1], by linarith [hvO.2]⟩
    obtain ⟨ℱ, hℱsub, hKfin⟩ := hg.2 𝒰 (fun _ h => h.1) h𝒰cov
    let pickW : Set G → Set G := fun U =>
      if h : ∃ z ∈ K, ∃ W : Set G, TG.top.IsOpen W ∧ (1 : G) ∈ W ∧
          TINT_DEF_00063_IsSymmetric W ∧ U = TINT_DEF_00063_leftMulSet z W ∧
          ∀ w ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W), |g w - g z| < ε / 2
      then h.choose_spec.2.choose else Set.univ
    have hWopen : ∀ U ∈ ℱ, TG.top.IsOpen (pickW U) := fun U hU => by
      have h := (hℱsub U hU).2
      dsimp only [pickW]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.1
    have h1W : ∀ U ∈ ℱ, (1 : G) ∈ pickW U := fun U hU => by
      have h := (hℱsub U hU).2
      dsimp only [pickW]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.2.1
    have hWsym : ∀ U ∈ ℱ, TINT_DEF_00063_IsSymmetric (pickW U) := fun U hU => by
      have h := (hℱsub U hU).2
      dsimp only [pickW]; rw [dif_pos h]; exact h.choose_spec.2.choose_spec.2.2.1
    let VR : Set G := ⋂ U ∈ ℱ, pickW U
    have hVRo : TG.top.IsOpen VR := isOpen_finset_biInter TG.top ℱ hWopen
    have h1VR : (1 : G) ∈ VR := Set.mem_iInter₂.mpr h1W
    have hVRsym : TINT_DEF_00063_IsSymmetric VR := by
      ext x
      simp only [VR, TINT_DEF_00063_setInv, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hx U hU
        have hs := Set.ext_iff.mp (hWsym U hU) x
        exact hs.mp (hx U hU)
      · intro hx U hU
        have hs := Set.ext_iff.mp (hWsym U hU) x
        exact hs.mpr (hx U hU)
    refine ⟨VR, hVRo, h1VR, hVRsym, ?_⟩
    intro x y hyx
    have hxy : x⁻¹ * y ∈ VR := by
      have hs := Set.ext_iff.mp hVRsym (y⁻¹ * x)
      have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by simp
      have : (y⁻¹ * x)⁻¹ ∈ VR := hs.mpr hyx
      rwa [hinv] at this
    by_cases hyK : y ∈ K
    · obtain ⟨U, hUℱ, hyU⟩ := Set.mem_iUnion₂.mp (hKfin hyK)
      have h := (hℱsub U hUℱ).2
      let z := h.choose
      let W := h.choose_spec.2.choose
      have hW_eq : pickW U = W := by dsimp only [pickW]; rw [dif_pos h]
      have hUeq : U = TINT_DEF_00063_leftMulSet z W := h.choose_spec.2.choose_spec.2.2.2.1
      have h1W' : (1 : G) ∈ W := h.choose_spec.2.choose_spec.2.1
      have hosc : ∀ w ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W),
          |g w - g z| < ε / 2 := h.choose_spec.2.choose_spec.2.2.2.2
      rw [hUeq] at hyU
      obtain ⟨w₁, hw₁W, rfl⟩ := hyU
      have hyxW : (z * w₁)⁻¹ * x ∈ W := by
        rw [← hW_eq]; exact Set.mem_iInter₂.mp hyx U hUℱ
      have hxW2 : x ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W) := by
        refine ⟨w₁ * ((z * w₁)⁻¹ * x), ⟨w₁, hw₁W, (z * w₁)⁻¹ * x, hyxW, rfl⟩, ?_⟩
        group
      have hyW2 : z * w₁ ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W) :=
        ⟨w₁ * 1, ⟨w₁, hw₁W, 1, h1W', rfl⟩, by simp⟩
      have h1 := hosc x hxW2
      have h2 := hosc (z * w₁) hyW2
      have htri : |g x - g (z * w₁)| ≤ |g x - g z| + |g (z * w₁) - g z| := by
        have : g x - g (z * w₁) = (g x - g z) - (g (z * w₁) - g z) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    · by_cases hxK : x ∈ K
      · obtain ⟨U, hUℱ, hxU⟩ := Set.mem_iUnion₂.mp (hKfin hxK)
        have h := (hℱsub U hUℱ).2
        let z := h.choose
        let W := h.choose_spec.2.choose
        have hW_eq : pickW U = W := by dsimp only [pickW]; rw [dif_pos h]
        have hUeq : U = TINT_DEF_00063_leftMulSet z W := h.choose_spec.2.choose_spec.2.2.2.1
        have h1W' : (1 : G) ∈ W := h.choose_spec.2.choose_spec.2.1
        have hosc : ∀ w ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W),
            |g w - g z| < ε / 2 := h.choose_spec.2.choose_spec.2.2.2.2
        rw [hUeq] at hxU
        obtain ⟨w₁, hw₁W, rfl⟩ := hxU
        have hxyW : (z * w₁)⁻¹ * y ∈ W := by
          rw [← hW_eq]; exact Set.mem_iInter₂.mp hxy U hUℱ
        have hyW2 : y ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W) := by
          refine ⟨w₁ * ((z * w₁)⁻¹ * y), ⟨w₁, hw₁W, (z * w₁)⁻¹ * y, hxyW, rfl⟩, ?_⟩
          group
        have hxW2 : z * w₁ ∈ TINT_DEF_00063_leftMulSet z (TINT_DEF_00063_setMul W W) :=
          ⟨w₁ * 1, ⟨w₁, hw₁W, 1, h1W', rfl⟩, by simp⟩
        have h1 := hosc (z * w₁) hxW2
        have h2 := hosc y hyW2
        have htri : |g (z * w₁) - g y| ≤ |g (z * w₁) - g z| + |g y - g z| := by
          have : g (z * w₁) - g y = (g (z * w₁) - g z) - (g y - g z) := by ring
          rw [this]; exact abs_sub _ _
        linarith
      · have hgx : g x = 0 := by
          by_contra hne; exact hxK (subset_closure TG.top _ hne)
        have hgy : g y = 0 := by
          by_contra hne; exact hyK (subset_closure TG.top _ hne)
        simpa [hgx, hgy] using hε
  obtain ⟨VR, hVRo, h1VR, hVRs, hR⟩ := hright_unif f hf
  have hcheck_cc : TINT_DEF_00060_IsCc TG.top (TINT_DEF_00063_reflectFun f) :=
    ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).2.2 f 1 hf).2.2.1
  obtain ⟨VL, hVLo, h1VL, hVLs, hL⟩ := hright_unif (TINT_DEF_00063_reflectFun f) hcheck_cc
  let V : Set G := VR ∩ VL
  have hVo : TG.top.IsOpen V := TG.top.isOpen_inter hVRo hVLo
  have h1V : (1 : G) ∈ V := ⟨h1VR, h1VL⟩
  have hVs : TINT_DEF_00063_IsSymmetric V := by
    ext x
    have h1 := Set.ext_iff.mp hVRs x
    have h2 := Set.ext_iff.mp hVLs x
    simp only [V, TINT_DEF_00063_setInv, Set.mem_inter_iff, Set.mem_setOf_eq] at h1 h2 ⊢
    tauto
  have hleft_ineq : ∀ x y : G, x * y⁻¹ ∈ V → |f x - f y| < ε := by
    intro x y hxy
    have hxyL : x * y⁻¹ ∈ VL := hxy.2
    have hyxL : (y⁻¹)⁻¹ * x⁻¹ ∈ VL := by
      have hs : (x * y⁻¹)⁻¹ ∈ VL := (Set.ext_iff.mp hVLs (x * y⁻¹)).mpr hxyL
      have hinv : (x * y⁻¹)⁻¹ = (y⁻¹)⁻¹ * x⁻¹ := by group
      rwa [hinv] at hs
    have h := hL x⁻¹ y⁻¹ hyxL
    simpa [TINT_DEF_00063_reflectFun, inv_inv] using h
  refine ⟨V, hVo, h1V, hVs, fun x y h => hR x y h.1, hleft_ineq, ?_⟩
  intro s hs x
  constructor
  · have hmem : x⁻¹ * (x * s) ∈ V := by simpa [inv_mul_cancel_left] using hs
    exact hR (x * s) x hmem.1
  · have hmem : (s⁻¹ * x) * x⁻¹ ∈ V := by
      have hs' : s⁻¹ ∈ V := (Set.ext_iff.mp hVs s).mpr hs
      simpa [mul_inv_cancel_right] using hs'
    exact hleft_ineq (s⁻¹ * x) x hmem

/-! ### `TINT-DEF-00064` (§17.3.1, `none`): Medidas de Haar izquierda, derecha y bi-invariante -/

/-- `TINT-DEF-00064` (Parte 1): Medida de Haar izquierda sobre `(G, ℬ(G))`. -/
def TINT_DEF_00064_IsLeftHaarMeasure {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)) : Prop :=
  TINT_DEF_00061_IsRadonMeasure TG.top μ ∧
  (∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ E ≠ 0) ∧
  (∀ (a : G) (E : Set G), E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
    μ (TINT_DEF_00063_leftMulSet a E) = μ E)

/-- `TINT-DEF-00064` (Parte 2): Medida de Haar derecha sobre `(G, ℬ(G))`. -/
def TINT_DEF_00064_IsRightHaarMeasure {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)) : Prop :=
  TINT_DEF_00061_IsRadonMeasure TG.top μ ∧
  (∃ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μ E ≠ 0) ∧
  (∀ (a : G) (E : Set G), E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
    μ (TINT_DEF_00063_rightMulSet E a) = μ E)

/-- `TINT-DEF-00064` (Parte 3): Medida de Haar bi-invariante. -/
def TINT_DEF_00064_IsBiInvariantHaar {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top)) : Prop :=
  TINT_DEF_00064_IsLeftHaarMeasure TG μ ∧ TINT_DEF_00064_IsRightHaarMeasure TG μ

/-! ### Auxiliares para pushforward de medidas bajo homeomorfismos de grupo -/

lemma preimage_mem_borelSigmaTop {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    {φ : X → Y} (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ)
    {E : Set Y} (hE : E ∈ (TINT_DEF_00061_borelSigmaTop TY).sets) :
    φ ⁻¹' E ∈ (TINT_DEF_00061_borelSigmaTop TX).sets := by
  let M : TINT_DEF_00017_SigmaAlgebra Y := {
    sets := { E : Set Y | φ ⁻¹' E ∈ (TINT_DEF_00061_borelSigmaTop TX).sets }
    univ_mem := by simpa using (TINT_DEF_00061_borelSigmaTop TX).univ_mem
    compl_mem := fun hA => by
      simpa [Set.preimage_compl] using (TINT_DEF_00061_borelSigmaTop TX).compl_mem hA
    iUnion_mem := fun _ hA => by
      simpa [Set.preimage_iUnion] using (TINT_DEF_00061_borelSigmaTop TX).iUnion_mem _ hA
  }
  exact hE M (fun U hUo => isOpen_mem_borelSigmaTop TX (hφ U hUo))

lemma image_mem_borelSigmaTop_homeo {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (φ : X → Y) (ψ : Y → X)
    (hψ : TINT_DEF_00063_IsContinuousMap TY TX ψ)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x)
    {E : Set X} (hE : E ∈ (TINT_DEF_00061_borelSigmaTop TX).sets) :
    φ '' E ∈ (TINT_DEF_00061_borelSigmaTop TY).sets := by
  have hEq : φ '' E = ψ ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [Set.mem_preimage, hψφ x] using hx
    · intro hy; exact ⟨ψ y, hy, hφψ y⟩
  rw [hEq]
  exact preimage_mem_borelSigmaTop hψ hE

/-- Medida trasladada por un homeomorfismo `φ` con inversa `ψ`: `ν(E) := μ(φ '' E)`. -/
noncomputable def homeoPullbackMeasure {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (φ : X → Y) (ψ : Y → X)
    (hψ : TINT_DEF_00063_IsContinuousMap TY TX ψ)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TY)) :
    TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TX) where
  toFun E := μ (φ '' E)
  empty := by simp [μ.empty]
  iUnion_disjoint := fun E hEm hdisj => by
    rw [Set.image_iUnion]
    refine μ.iUnion_disjoint (fun n => φ '' E n)
      (fun n => image_mem_borelSigmaTop_homeo φ ψ hψ hφψ hψφ (hEm n)) ?_
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hxx : x₁ = x₂ := by
      have := congrArg ψ heq
      simpa [hψφ] using this.symm
    subst hxx
    exact Set.disjoint_left.mp (hdisj hij) hx₁ hx₂

lemma homeoPullbackMeasure_isRadon {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (φ : X → Y) (ψ : Y → X)
    (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ)
    (hψ : TINT_DEF_00063_IsContinuousMap TY TX ψ)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TY))
    (hR : TINT_DEF_00061_IsRadonMeasure TY μ) :
    TINT_DEF_00061_IsRadonMeasure TX (homeoPullbackMeasure φ ψ hψ hφψ hψφ μ) := by
  let ν := homeoPullbackMeasure φ ψ hψ hφψ hψφ μ
  have him_open : ∀ U : Set X, TX.IsOpen U → TY.IsOpen (φ '' U) := by
    intro U hUo
    have hEq : φ '' U = ψ ⁻¹' U := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa [hψφ] using hx
      · intro hy; exact ⟨ψ y, hy, hφψ y⟩
    rw [hEq]; exact hψ U hUo
  have hpre_open : ∀ V : Set Y, TY.IsOpen V → TX.IsOpen (ψ '' V) := by
    intro V hVo
    have hEq : ψ '' V = φ ⁻¹' V := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [hφψ] using hy
      · intro hx; exact ⟨φ x, hx, hψφ x⟩
    rw [hEq]; exact hφ V hVo
  have him_pre : ∀ V : Set Y, φ '' (ψ '' V) = V := by
    intro V; ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [hφψ]
    · intro hy; exact ⟨ψ y, ⟨y, hy, rfl⟩, hφψ y⟩
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    exact hR.1 (φ '' K) (isCompact_image_of_continuous hφ hK)
  · intro E hE
    unfold TINT_DEF_00061_IsOuterRegular
    have hE' : φ '' E ∈ (TINT_DEF_00061_borelSigmaTop TY).sets :=
      image_mem_borelSigmaTop_homeo φ ψ hψ hφψ hψφ hE
    change μ (φ '' E) = _
    rw [hR.2.1 (φ '' E) hE']
    congr 1; ext s
    constructor
    · rintro ⟨V, hVo, hEV, rfl⟩
      refine ⟨ψ '' V, hpre_open V hVo, ?_, by change μ V = μ (φ '' (ψ '' V)); rw [him_pre]⟩
      intro x hxE
      exact ⟨φ x, hEV ⟨x, hxE, rfl⟩, hψφ x⟩
    · rintro ⟨U, hUo, hEU, rfl⟩
      exact ⟨φ '' U, him_open U hUo, Set.image_mono hEU, rfl⟩
  · intro U hUo
    unfold TINT_DEF_00061_IsInnerRegular
    change μ (φ '' U) = _
    rw [hR.2.2 (φ '' U) (him_open U hUo)]
    congr 1; ext s
    constructor
    · rintro ⟨K', hK'c, hK'U, rfl⟩
      refine ⟨ψ '' K', isCompact_image_of_continuous hψ hK'c, ?_,
        by change μ K' = μ (φ '' (ψ '' K')); rw [him_pre]⟩
      rintro x ⟨y, hyK', rfl⟩
      obtain ⟨z, hzU, hzy⟩ := hK'U hyK'
      have : ψ y = z := by rw [← hzy, hψφ]
      rwa [this]
    · rintro ⟨K, hKc, hKU, rfl⟩
      exact ⟨φ '' K, isCompact_image_of_continuous hφ hKc, Set.image_mono hKU, rfl⟩

lemma nnIntegral_homeoPullbackMeasure {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (φ : X → Y) (ψ : Y → X)
    (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ)
    (hψ : TINT_DEF_00063_IsContinuousMap TY TX ψ)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TY))
    (g : X → TINT_DEF_00015_NNExtReal) :
    TINT_DEF_00026_nnIntegral (homeoPullbackMeasure φ ψ hψ hφψ hψφ μ) g =
      TINT_DEF_00026_nnIntegral μ (fun y => g (ψ y)) := by
  let ν := homeoPullbackMeasure φ ψ hψ hφψ hψφ μ
  unfold TINT_DEF_00026_nnIntegral
  refine le_antisymm ?_ ?_
  · refine nnSup_le ?_
    rintro _ ⟨s, hle, rfl⟩
    let s' : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop TY) := {
      toFun := fun y => s (ψ y)
      nonneg := fun y => s.nonneg (ψ y)
      measurable := fun a => by
        have hEq : { y : Y | TINT_DEF_00015_ExtReal.finite a < .finite (s (ψ y)) } =
            ψ ⁻¹' { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (s x) } := rfl
        rw [hEq]
        exact preimage_mem_borelSigmaTop hψ (s.measurable a)
      finite_range := by
        refine s.finite_range.subset ?_
        rintro _ ⟨y, rfl⟩; exact ⟨ψ y, rfl⟩
    }
    have hrange_eq : Set.range s'.toFun = Set.range s.toFun := by
      ext r; constructor
      · rintro ⟨y, rfl⟩; exact ⟨ψ y, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨φ x, by dsimp only [s']; rw [hψφ]⟩
    have hcv : s'.canonicalValues = s.canonicalValues := by
      ext c
      simp only [TINT_DEF_00024_SimpleNNFun.canonicalValues, Set.Finite.mem_toFinset, hrange_eq]
    have hfib : ∀ c, s'.fiber c = φ '' s.fiber c := by
      intro c; ext y; constructor
      · intro hy; exact ⟨ψ y, hy, hφψ y⟩
      · rintro ⟨x, hx, rfl⟩; show s (ψ (φ x)) = c; rwa [hψφ]
    have hint_eq : TINT_DEF_00025_simpleIntegral ν s = TINT_DEF_00025_simpleIntegral μ s' := by
      unfold TINT_DEF_00025_simpleIntegral
      rw [hcv]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hfib c]; rfl
    rw [hint_eq]
    exact le_nnSup ⟨s', fun y => hle (ψ y), rfl⟩
  · refine nnSup_le ?_
    rintro _ ⟨s', hle', rfl⟩
    let s : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop TX) := {
      toFun := fun x => s' (φ x)
      nonneg := fun x => s'.nonneg (φ x)
      measurable := fun a => by
        have hEq : { x : X | TINT_DEF_00015_ExtReal.finite a < .finite (s' (φ x)) } =
            φ ⁻¹' { y : Y | TINT_DEF_00015_ExtReal.finite a < .finite (s' y) } := rfl
        rw [hEq]
        exact preimage_mem_borelSigmaTop hφ (s'.measurable a)
      finite_range := by
        refine s'.finite_range.subset ?_
        rintro _ ⟨x, rfl⟩; exact ⟨φ x, rfl⟩
    }
    have hrange_eq : Set.range s.toFun = Set.range s'.toFun := by
      ext r; constructor
      · rintro ⟨x, rfl⟩; exact ⟨φ x, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨ψ y, by dsimp only [s]; rw [hφψ]⟩
    have hcv : s.canonicalValues = s'.canonicalValues := by
      ext c
      simp only [TINT_DEF_00024_SimpleNNFun.canonicalValues, Set.Finite.mem_toFinset, hrange_eq]
    have hfib : ∀ c, φ '' s.fiber c = s'.fiber c := by
      intro c; ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨ψ y, by show s' (φ (ψ y)) = c; rwa [hφψ], hφψ y⟩
    have hint_eq : TINT_DEF_00025_simpleIntegral μ s' = TINT_DEF_00025_simpleIntegral ν s := by
      unfold TINT_DEF_00025_simpleIntegral
      rw [hcv]
      refine Finset.sum_congr rfl fun c _ => ?_
      change ofReal c * μ (s'.fiber c) = ofReal c * μ (φ '' s.fiber c)
      rw [hfib c]
    rw [hint_eq]
    exact le_nnSup ⟨s, fun x => by
      dsimp only [TINT_DEF_00024_SimpleNNFun.toNNFun, s]
      have h := hle' (φ x)
      dsimp only at h
      rw [hψφ x] at h
      exact h, rfl⟩

lemma l1IntegralR_homeoPullbackMeasure {X Y : Type*}
    {TX : TINT_DEF_00060_TopSpace X} {TY : TINT_DEF_00060_TopSpace Y}
    (φ : X → Y) (ψ : Y → X)
    (hφ : TINT_DEF_00063_IsContinuousMap TX TY φ)
    (hψ : TINT_DEF_00063_IsContinuousMap TY TX ψ)
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TY))
    (f : X → ℝ) :
    l1IntegralR (homeoPullbackMeasure φ ψ hψ hφψ hψφ μ) f =
      l1IntegralR μ (fun y => f (ψ y)) := by
  unfold l1IntegralR TINT_DEF_00028_l1Integral ofRealFun
  rw [nnIntegral_homeoPullbackMeasure φ ψ hφ hψ hφψ hψφ μ (fun x => extPosPart (TINT_DEF_00015_ExtReal.finite (f x))),
      nnIntegral_homeoPullbackMeasure φ ψ hφ hψ hφψ hψφ μ (fun x => extNegPart (TINT_DEF_00015_ExtReal.finite (f x)))]

lemma cc_l1IntegrableR_of_radon {X : Type*}
    (T : TINT_DEF_00060_TopSpace X) (hLCH : TINT_DEF_00060_IsLCH T)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop T))
    (hR : TINT_DEF_00061_IsRadonMeasure T μ)
    {f : X → ℝ} (hf : TINT_DEF_00060_IsCc T f) :
    L1IntegrableR μ f :=
  ((TINT_PRO_00072_cc_daniell_stone_bridge T hLCH).2 μ hR.1).1 f hf

/-! ### `TINT-PRO-00077` (§17.3.2, `DC`): Equivalencia integral, positividad y compacidad -/

/-- `TINT-PRO-00077` (Parte 1): Equivalencia entre invariancia por traslaciones sobre `ℬ(G)` e
invariancia de la integral sobre `C_c(G)` (tanto por la izquierda como por la derecha). -/
theorem TINT_PRO_00077_haar_equiv_integral {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hR : TINT_DEF_00061_IsRadonMeasure TG.top μ) :
    ((∀ (a : G) (E : Set G), E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
        μ (TINT_DEF_00063_leftMulSet a E) = μ E) ↔
      (∀ (a : G) (f : G → ℝ), TINT_DEF_00060_IsCc TG.top f →
        l1IntegralR μ (TINT_DEF_00063_leftTranslate a f) = l1IntegralR μ f)) ∧
    ((∀ (a : G) (E : Set G), E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets →
        μ (TINT_DEF_00063_rightMulSet E a) = μ E) ↔
      (∀ (a : G) (f : G → ℝ), TINT_DEF_00060_IsCc TG.top f →
        l1IntegralR μ (TINT_DEF_00063_rightTranslate a f) = l1IntegralR μ f)) := by
  have hhomeo := (TINT_PRO_00076_group_homeomorphisms_and_cc TG).1
  have hΛ : TINT_THM_00086_IsPositiveCcFunctional TG.top (fun f => l1IntegralR μ f) := by
    refine ⟨fun f g hf hg α β => ?_, fun f _ hfn => ?_⟩
    · have hfl := cc_l1IntegrableR_of_radon TG.top hLCH μ hR hf
      have hgl := cc_l1IntegrableR_of_radon TG.top hLCH μ hR hg
      have hlin := (TINT_PRO_00033_linearity μ hfl hgl α β).2
      have hfun : TINT_DEF_00028_l1Add (fun x => extSmul α (ofRealFun f x))
          (fun x => extSmul β (ofRealFun g x)) = ofRealFun (fun x => α * f x + β * g x) := by
        ext x; rfl
      rw [hfun] at hlin
      exact hlin
    · dsimp only
      rw [l1IntegralR_of_nonneg μ hfn]
      exact TINT_DEF_00015_NNExtReal.toReal_nonneg _
  have hrmk := TINT_THM_00086_rmk_positive_representation TG.top hLCH
    (fun f => l1IntegralR μ f) hΛ
  have hμ_eq_rmk : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets,
      μ E = (TINT_THM_00086_rmkBorelMeasure TG.top hLCH (fun f => l1IntegralR μ f) hΛ) E :=
    hrmk.2.2.2.1 μ hR (fun f hf => ⟨cc_l1IntegrableR_of_radon TG.top hLCH μ hR hf, rfl⟩)
  constructor
  · constructor
    · intro hinv a f _
      let μa := homeoPullbackMeasure (fun x => a * x) (fun x => a⁻¹ * x)
        (hhomeo a⁻¹).1 (fun x => by simp) (fun x => by simp) μ
      have heq_m : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μa E = μ E :=
        fun E hE => hinv a E hE
      have hEq_int : l1IntegralR μa f = l1IntegralR μ f := by
        unfold l1IntegralR TINT_DEF_00028_l1Integral
        have hnn : ∀ g : G → TINT_DEF_00015_NNExtReal,
            TINT_DEF_00026_nnIntegral μa g = TINT_DEF_00026_nnIntegral μ g := by
          intro g
          unfold TINT_DEF_00026_nnIntegral
          congr 1; ext t; constructor
          · rintro ⟨s, hle, rfl⟩
            refine ⟨s, hle, ?_⟩
            unfold TINT_DEF_00025_simpleIntegral
            refine Finset.sum_congr rfl fun c _ => by rw [heq_m _ (s.fiber_measurable c)]
          · rintro ⟨s, hle, rfl⟩
            refine ⟨s, hle, ?_⟩
            unfold TINT_DEF_00025_simpleIntegral
            refine Finset.sum_congr rfl fun c _ => by rw [heq_m _ (s.fiber_measurable c)]
        rw [hnn, hnn]
      rw [← hEq_int]
      exact (l1IntegralR_homeoPullbackMeasure (fun x => a * x) (fun x => a⁻¹ * x)
        (hhomeo a).1 (hhomeo a⁻¹).1 (fun x => by simp) (fun x => by simp) μ f).symm
    · intro hint a E hE
      let μa := homeoPullbackMeasure (fun x => a * x) (fun x => a⁻¹ * x)
        (hhomeo a⁻¹).1 (fun x => by simp) (fun x => by simp) μ
      have hRa : TINT_DEF_00061_IsRadonMeasure TG.top μa :=
        homeoPullbackMeasure_isRadon (fun x => a * x) (fun x => a⁻¹ * x)
          (hhomeo a).1 (hhomeo a⁻¹).1 (fun x => by simp) (fun x => by simp) μ hR
      have hrep : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
          L1IntegrableR μa f ∧ l1IntegralR μa f = l1IntegralR μ f := by
        intro f hf
        refine ⟨cc_l1IntegrableR_of_radon TG.top hLCH μa hRa hf, ?_⟩
        rw [l1IntegralR_homeoPullbackMeasure (fun x => a * x) (fun x => a⁻¹ * x)
          (hhomeo a).1 (hhomeo a⁻¹).1 (fun x => by simp) (fun x => by simp) μ f]
        exact hint a f hf
      have h1 := hrmk.2.2.2.1 μa hRa hrep E hE
      have h2 := hμ_eq_rmk E hE
      exact h1.trans h2.symm
  · constructor
    · intro hinv a f _
      let μa := homeoPullbackMeasure (fun x => x * a⁻¹) (fun x => x * a)
        (hhomeo a).2.1 (fun x => by simp) (fun x => by simp) μ
      have heq_m : ∀ E ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets, μa E = μ E :=
        fun E hE => hinv a⁻¹ E hE
      have hEq_int : l1IntegralR μa f = l1IntegralR μ f := by
        unfold l1IntegralR TINT_DEF_00028_l1Integral
        have hnn : ∀ g : G → TINT_DEF_00015_NNExtReal,
            TINT_DEF_00026_nnIntegral μa g = TINT_DEF_00026_nnIntegral μ g := by
          intro g
          unfold TINT_DEF_00026_nnIntegral
          congr 1; ext t; constructor
          · rintro ⟨s, hle, rfl⟩
            refine ⟨s, hle, ?_⟩
            unfold TINT_DEF_00025_simpleIntegral
            refine Finset.sum_congr rfl fun c _ => by rw [heq_m _ (s.fiber_measurable c)]
          · rintro ⟨s, hle, rfl⟩
            refine ⟨s, hle, ?_⟩
            unfold TINT_DEF_00025_simpleIntegral
            refine Finset.sum_congr rfl fun c _ => by rw [heq_m _ (s.fiber_measurable c)]
        rw [hnn, hnn]
      rw [← hEq_int]
      exact (l1IntegralR_homeoPullbackMeasure (fun x => x * a⁻¹) (fun x => x * a)
        (hhomeo a⁻¹).2.1 (hhomeo a).2.1 (fun x => by simp) (fun x => by simp) μ f).symm
    · intro hint a E hE
      let μa := homeoPullbackMeasure (fun x => x * a) (fun x => x * a⁻¹)
        (hhomeo a⁻¹).2.1 (fun x => by simp) (fun x => by simp) μ
      have hRa : TINT_DEF_00061_IsRadonMeasure TG.top μa :=
        homeoPullbackMeasure_isRadon (fun x => x * a) (fun x => x * a⁻¹)
          (hhomeo a).2.1 (hhomeo a⁻¹).2.1 (fun x => by simp) (fun x => by simp) μ hR
      have hrep : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f →
          L1IntegrableR μa f ∧ l1IntegralR μa f = l1IntegralR μ f := by
        intro f hf
        refine ⟨cc_l1IntegrableR_of_radon TG.top hLCH μa hRa hf, ?_⟩
        rw [l1IntegralR_homeoPullbackMeasure (fun x => x * a) (fun x => x * a⁻¹)
          (hhomeo a).2.1 (hhomeo a⁻¹).2.1 (fun x => by simp) (fun x => by simp) μ f]
        exact hint a⁻¹ f hf
      have h1 := hrmk.2.2.2.1 μa hRa hrep E hE
      have h2 := hμ_eq_rmk E hE
      exact h1.trans h2.symm

/-- `TINT-PRO-00077` (Partes 2 y 3): Positividad estricta en abiertos no vacíos y en `C_c(G)⁺ \ {0}`,
y criterio de compacidad `μ(G) < +∞ ↔ G` compacto. -/
theorem TINT_PRO_00077_haar_positivity_and_compact_iff {G : Type*} [Group G]
    (TG : TINT_DEF_00063_TopGroup G) (hLCH : TINT_DEF_00063_LCHGroup TG)
    (μ : TINT_DEF_00020_Measure (TINT_DEF_00061_borelSigmaTop TG.top))
    (hH : TINT_DEF_00064_IsLeftHaarMeasure TG μ) :
    (∀ U : Set G, TG.top.IsOpen U → U.Nonempty → (0 : TINT_DEF_00015_NNExtReal) < μ U) ∧
    (∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
      0 < l1IntegralR μ f) ∧
    (μ Set.univ < posInf ↔ TINT_DEF_00060_IsCompact TG.top Set.univ) := by
  classical
  have hopen_pos : ∀ U : Set G, TG.top.IsOpen U → U.Nonempty →
      (0 : TINT_DEF_00015_NNExtReal) < μ U := by
    intro U hUo ⟨u₀, hu₀U⟩
    by_contra hnot
    have hU0 : μ U = 0 := le_antisymm (le_of_not_gt hnot) (zero_le _)
    have hK0 : ∀ K : Set G, TINT_DEF_00060_IsCompact TG.top K → μ K = 0 := by
      intro K hKc
      have hcov : K ⊆ ⋃ x : G, TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U := by
        intro x _
        exact Set.mem_iUnion.mpr ⟨x, ⟨u₀, hu₀U, by simp⟩⟩
      obtain ⟨F, hFcov⟩ := isCompact_indexed_cover TG.top hKc
        (fun x : G => TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U)
        (fun x => isOpen_leftMulSet TG (x * u₀⁻¹) hUo) hcov
      have hsum0 : ∀ F₀ : Finset G,
          μ (⋃ x ∈ F₀, TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U) = 0 := by
        intro F₀
        induction F₀ using Finset.induction_on with
        | empty => simp [μ.empty]
        | @insert a s ha ih =>
          have hEq : (⋃ x ∈ insert a s, TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U) =
              TINT_DEF_00063_leftMulSet (a * u₀⁻¹) U ∪
                (⋃ x ∈ s, TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U) := by
            ext z; simp
          rw [hEq]
          have hm1 : TINT_DEF_00063_leftMulSet (a * u₀⁻¹) U ∈
              (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
            isOpen_mem_borelSigmaTop TG.top (isOpen_leftMulSet TG (a * u₀⁻¹) hUo)
          have hm2 : (⋃ x ∈ s, TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U) ∈
              (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
            isOpen_mem_borelSigmaTop TG.top
              (isOpen_finset_biUnion TG.top s fun x _ => isOpen_leftMulSet TG (x * u₀⁻¹) hUo)
          have hle := measure_union_le μ hm1 hm2
          rw [hH.2.2 (a * u₀⁻¹) U (isOpen_mem_borelSigmaTop TG.top hUo), hU0, ih] at hle
          exact le_antisymm (by simpa using hle) (zero_le _)
      have hleK : μ K ≤ μ (⋃ x ∈ F, TINT_DEF_00063_leftMulSet (x * u₀⁻¹) U) :=
        (TINT_PRO_00026_mono_and_sdiff μ (isCompact_mem_borelSigmaTop TG.top hLCH.1 hKc)
          (isOpen_mem_borelSigmaTop TG.top
            (isOpen_finset_biUnion TG.top F fun x _ => isOpen_leftMulSet TG (x * u₀⁻¹) hUo))
          hFcov).2.1
      rw [hsum0 F] at hleK
      exact le_antisymm hleK (zero_le _)
    have hW0 : ∀ W : Set G, TG.top.IsOpen W → μ W = 0 := by
      intro W hWo
      rw [hH.1.2.2 W hWo]
      refine le_antisymm (nnSup_le ?_) (zero_le _)
      rintro _ ⟨K, hKc, _, rfl⟩
      rw [hK0 K hKc]
    obtain ⟨E, hEm, hEne⟩ := hH.2.1
    apply hEne
    rw [hH.1.2.1 E hEm]
    refine le_antisymm ?_ (zero_le _)
    have hle : TINT_PRO_00023_nnInf { s | ∃ W : Set G, TG.top.IsOpen W ∧ E ⊆ W ∧ s = μ W } ≤
        μ Set.univ := nnInf_le ⟨Set.univ, TG.top.isOpen_univ, Set.subset_univ E, rfl⟩
    rwa [hW0 Set.univ TG.top.isOpen_univ] at hle
  have hcc_pos : ∀ f : G → ℝ, TINT_DEF_00060_IsCc TG.top f → (∀ x, 0 ≤ f x) →
      (∃ x, 0 < f x) → 0 < l1IntegralR μ f := by
    intro f hf hfn ⟨x₀, hx₀⟩
    let c : ℝ := f x₀ / 2
    have hc : 0 < c := by dsimp only [c]; linarith
    let U : Set G := f ⁻¹' { z : ℝ | c < z }
    have hUo : TG.top.IsOpen U := hf.1 _ (isRealOpen_Ioi c)
    have hUne : U.Nonempty := ⟨x₀, by show c < f x₀; dsimp only [c]; linarith⟩
    have hμU_pos : (0 : TINT_DEF_00015_NNExtReal) < μ U := hopen_pos U hUo hUne
    have hUm : U ∈ (TINT_DEF_00061_borelSigmaTop TG.top).sets :=
      isOpen_mem_borelSigmaTop TG.top hUo
    have hfl1 : L1IntegrableR μ f := cc_l1IntegrableR_of_radon TG.top hLCH μ hH.1 hf
    have hpos_fin : TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x)) < posInf := by
      have hEq : (fun x => ofReal (f x)) = fun x => extPosPart (ofRealFun f x) := by
        ext x; dsimp only [ofRealFun]; rw [extPosPart_finite, max_eq_left (hfn x)]
      rw [hEq]; exact hfl1.2.1
    let s : TINT_DEF_00024_SimpleNNFun (TINT_DEF_00061_borelSigmaTop TG.top) := {
      toFun := fun x => c * TINT_DEF_00024_indicator U x
      nonneg := fun x => mul_nonneg (le_of_lt hc) (indicator_nonneg U x)
      measurable := realMeasurable_smul (realMeasurable_indicator hUm) c
      finite_range := by
        refine Set.Finite.subset (Set.toFinite ({0, c} : Set ℝ)) ?_
        rintro _ ⟨x, rfl⟩
        dsimp only [TINT_DEF_00024_indicator]
        split_ifs <;> simp
    }
    have hs_le : ∀ x, s.toNNFun x ≤ ofReal (f x) := fun x => by
      dsimp only [TINT_DEF_00024_SimpleNNFun.toNNFun, s]
      rw [ofReal_of_nonneg (hfn x)]
      show c * TINT_DEF_00024_indicator U x ≤ f x
      unfold TINT_DEF_00024_indicator
      split_ifs with hxU
      · rw [mul_one]; exact le_of_lt hxU
      · rw [mul_zero]; exact hfn x
    have hsimple_le : TINT_DEF_00025_simpleIntegral μ s ≤
        TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x)) :=
      le_nnSup ⟨s, hs_le, rfl⟩
    have hs_val : TINT_DEF_00025_simpleIntegral μ s = ofReal c * μ U := by
      rw [TINT_PRO_00031_repr_independent μ s ({0} : Finset ℕ) (fun _ => c) (fun _ => U)
        (fun _ _ => le_of_lt hc) (fun _ _ => hUm)
        (fun x => by simp [s])]
      simp
    rw [hs_val] at hsimple_le
    have hprod_pos : (0 : TINT_DEF_00015_NNExtReal) < ofReal c * μ U := by
      cases hμ : μ U with
      | posInf =>
        rw [ofReal_of_nonneg (le_of_lt hc), finite_mul_posInf_of_pos hc]
        exact finite_lt_posInf 0 le_rfl
      | finite r hr =>
        rw [hμ] at hμU_pos
        have hrpos : 0 < r := hμU_pos
        rw [ofReal_of_nonneg (le_of_lt hc), finite_mul_finite]
        show (0 : ℝ) < c * r; positivity
    have hpos_pos : (0 : TINT_DEF_00015_NNExtReal) <
        TINT_DEF_00026_nnIntegral μ (fun x => ofReal (f x)) :=
      lt_of_lt_of_le hprod_pos hsimple_le
    obtain ⟨r, hr, hEq⟩ := (lt_posInf_iff_exists_finite _).mp hpos_fin
    have hrpos : 0 < r := by rw [hEq] at hpos_pos; exact hpos_pos
    rw [l1IntegralR_of_nonneg μ hfn, hEq]
    exact hrpos
  refine ⟨hopen_pos, hcc_pos, ?_⟩
  constructor
  · intro hfin
    by_contra hnc
    obtain ⟨U, h1U, hUo, hclUc⟩ := hLCH.2 1
    obtain ⟨W, hWo, h1W, hWsym, hW2⟩ :=
      symmetric_nbhd_pow TG U hUo h1U 2 (by omega)
    rw [setPow_two] at hW2
    let K₀ := TINT_DEF_00060_closure TG.top U
    have hW2K₀ : TINT_DEF_00063_setMul W W ⊆ K₀ := hW2.trans (subset_closure TG.top U)
    have hstep : ∀ (n : ℕ) (xs : Fin n → G),
        ∃ y : G, ∀ k : Fin n, y ∉ TINT_DEF_00063_leftMulSet (xs k) K₀ := by
      intro n xs
      by_contra hnone
      push Not at hnone
      have hcov : (Set.univ : Set G) ⊆ ⋃ k : Fin n, TINT_DEF_00063_leftMulSet (xs k) K₀ :=
        fun y _ => by
          obtain ⟨k, hk⟩ := hnone y
          exact Set.mem_iUnion.mpr ⟨k, hk⟩
      have hcomp_union : TINT_DEF_00060_IsCompact TG.top
          (⋃ k ∈ (Finset.univ : Finset (Fin n)), TINT_DEF_00063_leftMulSet (xs k) K₀) :=
        isCompact_finset_biUnion TG.top Finset.univ fun k _ =>
          isCompact_image_of_continuous ((TINT_PRO_00076_group_homeomorphisms_and_cc TG).1 (xs k)).1
            hclUc
      have hEq : (⋃ k ∈ (Finset.univ : Finset (Fin n)), TINT_DEF_00063_leftMulSet (xs k) K₀) =
          Set.univ := by
        ext y; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
        exact hnone y
      rw [hEq] at hcomp_union
      exact hnc hcomp_union
    -- Construcción recursiva de prefijos `pref n : Fin n → G` (elección dependiente `DC`)
    let pref : (n : ℕ) → { xs : Fin n → G // ∀ i j : Fin n, i < j →
        xs j ∉ TINT_DEF_00063_leftMulSet (xs i) K₀ } :=
      Nat.rec
        ⟨Fin.elim0, fun i => i.elim0⟩
        (fun n ⟨xs, hxs⟩ =>
          let y := (hstep n xs).choose
          have hy : ∀ k : Fin n, y ∉ TINT_DEF_00063_leftMulSet (xs k) K₀ :=
            (hstep n xs).choose_spec
          ⟨Fin.snoc (α := fun _ => G) xs y, fun i j hij => by
            revert hij
            refine Fin.lastCases ?_ ?_ j
            · intro hij
              simp only [Fin.snoc_last]
              have hi : i < Fin.last n := hij
              have : ∃ k : Fin n, i = k.castSucc :=
                ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
              obtain ⟨k, rfl⟩ := this
              rw [Fin.snoc_castSucc (α := fun _ => G)]
              exact hy k
            · intro j' hij
              have hi' : i.val < j'.val := hij
              have : ∃ k : Fin n, i = k.castSucc :=
                ⟨⟨i.val, lt_trans hi' j'.isLt⟩, Fin.ext rfl⟩
              obtain ⟨k, rfl⟩ := this
              rw [Fin.snoc_castSucc (α := fun _ => G), Fin.snoc_castSucc (α := fun _ => G)]
              exact hxs k j' hi'⟩)
    -- Coherencia de prefijos: `pref (n + 1)` extiende `pref n`
    have hpref_ext : ∀ (n : ℕ) (k : Fin n),
        (pref (n + 1)).1 k.castSucc = (pref n).1 k := by
      intro n k
      change Fin.snoc (α := fun _ => G) (pref n).1 _ k.castSucc = (pref n).1 k
      exact Fin.snoc_castSucc (α := fun _ => G) _ _ _
    have hpref_le : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin m),
        (pref n).1 ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ = (pref m).1 k := by
      intro m n hmn
      induction hmn with
      | refl => intro k; rfl
      | @step d hmd ih =>
        intro k
        have h1 := hpref_ext d ⟨k.val, lt_of_lt_of_le k.isLt hmd⟩
        exact h1.trans (ih k)
    let x : ℕ → G := fun n => (pref (n + 1)).1 (Fin.last n)
    have hx_sep : ∀ {i j : ℕ}, i < j → x j ∉ TINT_DEF_00063_leftMulSet (x i) K₀ := by
      intro i j hij
      have h1 := (pref (j + 1)).2 ⟨i, lt_trans hij (Nat.lt_succ_self j)⟩ (Fin.last j) hij
      have heq_i : (pref (j + 1)).1 ⟨i, lt_trans hij (Nat.lt_succ_self j)⟩ = x i := by
        have hle : i + 1 ≤ j + 1 := Nat.succ_le_succ (le_of_lt hij)
        exact hpref_le hle (Fin.last i)
      rwa [heq_i] at h1
    have hdisj : Pairwise (fun i j =>
        Disjoint (TINT_DEF_00063_leftMulSet (x i) W) (TINT_DEF_00063_leftMulSet (x j) W)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Set.disjoint_left]
      rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
      have hw₂inv : w₂⁻¹ ∈ W := (Set.ext_iff.mp hWsym w₂).mpr hw₂
      have hxj : x j = x i * (w₁ * w₂⁻¹) := by
        have : x i * w₁ = x j * w₂ := heq.symm
        calc x j = (x j * w₂) * w₂⁻¹ := by group
          _ = (x i * w₁) * w₂⁻¹ := by rw [← this]
          _ = x i * (w₁ * w₂⁻¹) := mul_assoc _ _ _
      exact hx_sep hlt ⟨w₁ * w₂⁻¹, hW2K₀ ⟨w₁, hw₁, w₂⁻¹, hw₂inv, rfl⟩, hxj.symm⟩
    have hWpos : (0 : TINT_DEF_00015_NNExtReal) < μ W := hopen_pos W hWo ⟨1, h1W⟩
    have hμun : μ (⋃ n : ℕ, TINT_DEF_00063_leftMulSet (x n) W) =
        TINT_DEF_00016_extSeries (fun n => μ (TINT_DEF_00063_leftMulSet (x n) W)) :=
      μ.iUnion_disjoint (fun n => TINT_DEF_00063_leftMulSet (x n) W)
        (fun n => isOpen_mem_borelSigmaTop TG.top (isOpen_leftMulSet TG (x n) hWo)) hdisj
    have hser_inf : TINT_DEF_00016_extSeries (fun n => μ (TINT_DEF_00063_leftMulSet (x n) W)) =
        posInf := by
      have hterm : ∀ n, μ (TINT_DEF_00063_leftMulSet (x n) W) = μ W :=
        fun n => hH.2.2 (x n) W (isOpen_mem_borelSigmaTop TG.top hWo)
      simp_rw [hterm]
      refine le_antisymm (le_posInf _) ?_
      by_contra hlt
      obtain ⟨M, hM, hEqM⟩ := (lt_posInf_iff_exists_finite _).mp (lt_of_not_ge hlt)
      cases hμW : μ W with
      | posInf =>
        have h1 := TINT_DEF_00016_term_le_extSeries (fun _ : ℕ => μ W) 0
        rw [hEqM, hμW] at h1
        exact not_lt_of_ge h1 (finite_lt_posInf M hM)
      | finite w hw =>
        rw [hμW] at hWpos
        have hwpos : 0 < w := hWpos
        obtain ⟨N, hN⟩ := exists_nat_gt (M / w)
        have hpart : TINT_DEF_00016_partialSum (fun _ : ℕ => finite w hw) N ≤
            TINT_DEF_00016_extSeries (fun _ : ℕ => finite w hw) :=
          TINT_DEF_00016_partialSum_le_extSeries _ N
        have hsumN : ∀ k : ℕ, TINT_DEF_00016_partialSum (fun _ : ℕ => finite w hw) k =
            finite (((k + 1 : ℕ) : ℝ) * w) (by positivity) := by
          intro k
          unfold TINT_DEF_00016_partialSum
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, finite_add_finite]
            congr 1; push_cast; ring
        rw [hsumN N, ← hμW, hEqM] at hpart
        have hNw : M < ((N + 1 : ℕ) : ℝ) * w := by
          have := (div_lt_iff₀ hwpos).mp hN
          push_cast; nlinarith
        exact not_lt_of_ge hpart hNw
    have hle_univ : μ (⋃ n : ℕ, TINT_DEF_00063_leftMulSet (x n) W) ≤ μ Set.univ :=
      (TINT_PRO_00026_mono_and_sdiff μ
        ((TINT_DEF_00061_borelSigmaTop TG.top).iUnion_mem
          (fun n => TINT_DEF_00063_leftMulSet (x n) W)
          (fun n => isOpen_mem_borelSigmaTop TG.top (isOpen_leftMulSet TG (x n) hWo)))
        (TINT_DEF_00061_borelSigmaTop TG.top).univ_mem
        (Set.subset_univ _)).2.1
    rw [hμun, hser_inf] at hle_univ
    exact not_lt_of_ge hle_univ hfin
  · intro hcomp
    exact hH.1.1 Set.univ hcomp

end TratadoIntegracion.Chapter17.TopologicalGroupsHaarDef
