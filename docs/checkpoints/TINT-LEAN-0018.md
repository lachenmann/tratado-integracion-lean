# TINT-LEAN-0018 — Formalización Lean 4 del Capítulo 17 (`18/18` nodos, `closed v1.0.0` / `v0.18.0`)

- **unit-id:** `TINT-LEAN-0018`
- **source-unit:** `TINT-C17 v1.0.0` (cerrado en bóveda — `17 de 20 — 85,0 %`; `18` nodos propios; Tomo III, cierre de la Parte V)
- **status:** `closed` (`18/18` nodos de C17 en `pass`; `0` en `proof-review`; cotejo semántico línea a línea aprobado en **`PASS TOTAL`** por A. Peña)
- **version:** `1.0.0`
- **date:** `2026-12-30`
- **scope:** Capítulo 17 **completo** (§§17.2–17.7: **`18/18` nodos**, **`65` declaraciones auditadas** — reparto exacto **`5 none + 1 AC_omega + 10 DC + 2 BPI + 0 AC`**; acumulado Capítulos 1–17 — Tomo I, Tomo II y Parte V del Tomo III completos al 100 %: **`345/345` nodos** en `pass` / **`1 149` declaraciones auditadas**)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **release:** [`v0.18.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.18.0) (tag anotado apuntando exactamente al commit de código certificado `5f3412e90471f4afc941c2587ff3796c53789f27`)

## 1. Módulos de `Chapter17/` (`18/18` nodos, `65` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C17`) | Declaraciones auditadas | `choice-use` | SHA-256 |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter17/TopologicalGroupsHaarDef.lean` | §§17.2–17.3 | `TINT-DEF-00063`, `TINT-PRO-00076`, `TINT-DEF-00064`, `TINT-PRO-00077` (`4`) | `21` | `3 none + 1 DC` (`0` `AC` pleno) | `db0029a0226f719ee68c81aa0d5bd34719b2463f94fdc74673e36506bf5b443b` |
| `TratadoIntegracion/Chapter17/HaarExistence.lean` | §17.4 | `TINT-DEF-00065`, `TINT-LEM-00024`, `TINT-LEM-00025`, `TINT-THM-00090`, `TINT-LEM-00026`, `TINT-THM-00091` (`6`) | `13` | `2 none + 2 DC + 2 BPI` (`0` `AC` pleno) | `00c8bbce18a3fd7302e5ba2652e7554042417a2774a22b744d72503ae9b16f56` |
| `TratadoIntegracion/Chapter17/HaarUniquenessModular.lean` | §§17.5–17.6.2 | `TINT-LEM-00027`, `TINT-THM-00092`, `TINT-COR-00028`, `TINT-THM-00093`, `TINT-PRO-00078` (`5`) | `14` | `5 DC` (`0` `BPI`, `0` `AC` pleno) | `181463f3a002bf9163eb5ec88aa5d5d9e72e1c962899f8753c49d884d5b05b55` |
| `TratadoIntegracion/Chapter17/HaarExamplesConvolution.lean` | §§17.6.3–17.7 | `TINT-EXA-00009`, `TINT-CEX-00040`, `TINT-PRO-00079` (`3`) | `17` | `1 AC_omega + 2 DC` (`0` `BPI`, `0` `AC` pleno) | `a48830b1c46e770ba5e082731a077ef20ba4d4ec116430fb79bc0823c5f99d91` |
| **Total Capítulo 17 (`TINT-LEAN-0018 v1.0.0`)** | **§§17.2–17.7** | **`18/18` nodos (`pass`)** | **`65` declaraciones** | **`5 none + 1 AC_omega + 10 DC + 2 BPI + 0 AC`** | — |

### Declaraciones públicas auditadas (`65`)

- **`TopologicalGroupsHaarDef.lean` (`21`, `3 none + 1 DC`):**
  - `TINT-DEF-00063` (`none`): `TINT_DEF_00063_prodTop`, `TINT_DEF_00063_IsContinuousMap`, `TINT_DEF_00063_TopGroup`, `TINT_DEF_00063_LCHGroup`, `TINT_DEF_00063_setMul`, `TINT_DEF_00063_leftMulSet`, `TINT_DEF_00063_rightMulSet`, `TINT_DEF_00063_setInv`, `TINT_DEF_00063_setPow`, `TINT_DEF_00063_IsSymmetric`, `TINT_DEF_00063_leftTranslate`, `TINT_DEF_00063_rightTranslate`, `TINT_DEF_00063_reflectFun`.
  - `TINT-PRO-00076` (`none`): `TINT_PRO_00076_group_homeomorphisms_and_cc`, `TINT_PRO_00076_symmetric_nbhd_and_compact_prod`, `TINT_PRO_00076_cc_uniform_continuity`.
  - `TINT-DEF-00064` (`none`): `TINT_DEF_00064_IsLeftHaarMeasure`, `TINT_DEF_00064_IsRightHaarMeasure`, `TINT_DEF_00064_IsBiInvariantHaar`.
  - `TINT-PRO-00077` (`DC`): `TINT_PRO_00077_haar_equiv_integral`, `TINT_PRO_00077_haar_positivity_and_compact_iff`.
- **`HaarExistence.lean` (`13`, `2 none + 2 DC + 2 BPI`):**
  - `TINT-DEF-00065` (`none`): `TINT_DEF_00065_HaarCoverSet`, `TINT_DEF_00065_haarRatio`, `TINT_DEF_00065_normHaarRatio`.
  - `TINT-LEM-00024` (`none`): `TINT_LEM_00024_haarRatio_props`.
  - `TINT-LEM-00025` (`DC`): `TINT_LEM_00025_cartan_weil_quasi_additivity`.
  - `TINT-THM-00090` (`DC`): `TINT_THM_00090_haar_existence_secondCountable`.
  - `TINT-LEM-00026` (`BPI`): `TINT_LEM_00026_PiIcc`, `TINT_LEM_00026_piIccTop`, `TINT_LEM_00026_HasFIP`, `TINT_LEM_00026_ProperFilter`, `TINT_LEM_00026_IsMaxProperFilter`, `TINT_LEM_00026_tychonoff_Icc_pi`.
  - `TINT-THM-00091` (`BPI`): `TINT_THM_00091_haar_existence_general`.
- **`HaarUniquenessModular.lean` (`14`, `5 DC`, sin `BPI`):**
  - `TINT-LEM-00027` (`DC`): `TINT_LEM_00027_continuous_fubini_radon`.
  - `TINT-THM-00092` (`DC`): `TINT_THM_00092_haar_uniqueness`.
  - `TINT-COR-00028` (`DC`): `TINT_COR_00028_euclidTop`, `TINT_COR_00028_lebesgueBorelMeasure`, `TINT_COR_00028_euclidAddTopGroup`, `TINT_COR_00028_lebesgue_haar_char`.
  - `TINT-THM-00093` (`DC`): `TINT_THM_00093_modularFunc`, `TINT_THM_00093_reflectedMeasure`, `TINT_THM_00093_modular_props_and_inversion`.
  - `TINT-PRO-00078` (`DC`): `TINT_PRO_00078_IsUnimodular`, `TINT_PRO_00078_discreteTop`, `TINT_PRO_00078_discreteTopGroup`, `TINT_PRO_00078_countingMeasure`, `TINT_PRO_00078_unimodular_criteria`.
- **`HaarExamplesConvolution.lean` (`17`, `1 AC_omega + 2 DC`, sin `BPI`):**
  - `TINT-EXA-00009` (`AC_omega`): `TINT_EXA_00009_PosReal`, `TINT_EXA_00009_posRealTopGroup`, `TINT_EXA_00009_posRealHaarMeasure`, `TINT_EXA_00009_NZReal`, `TINT_EXA_00009_nzRealTopGroup`, `TINT_EXA_00009_nzRealHaarMeasure`, `TINT_EXA_00009_Circle`, `TINT_EXA_00009_circleTopGroup`, `TINT_EXA_00009_circleHaarMeasure`, `TINT_EXA_00009_canonical_unimodular_haar`.
  - `TINT-CEX-00040` (`DC`): `TINT_CEX_00040_AffPos`, `TINT_CEX_00040_affPosTopGroup`, `TINT_CEX_00040_affLeftMeasure`, `TINT_CEX_00040_affRightMeasure`, `TINT_CEX_00040_affPos_non_unimodular`.
  - `TINT-PRO-00079` (`DC`): `TINT_PRO_00079_conv`, `TINT_PRO_00079_convolution_props`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-04` / `DQA-08` / `DQA-18`)

1. **Infraestructura topológica y de filtros autocontenida:** toda la topología de grupos LCH, la topología producto binaria `TINT_DEF_00063_prodTop`, la topología producto arbitraria sobre cajas compactas reales `TINT_LEM_00026_piIccTop`, los filtros propios (`TINT_LEM_00026_ProperFilter`) y filtros propios maximales (`TINT_LEM_00026_IsMaxProperFilter`) se construyen sobre nuestra estructura propia `TINT_DEF_00060_TopSpace` sin importar teoremas externos de Tychonoff, Fubini, separación continua ni existencia de medida invariante de Mathlib.
2. **Separación fundacional quirúrgica (`DQA-18`):**
   - `TINT-THM-00090` (`DC`) demuestra la existencia de medida de Haar izquierda en grupos LCH segundo-numerables sin Tychonoff ni filtros maximales, mediante exhaución precompacta (`TINT_THM_00085_secondCountable_exhaustion`), subconjunto numerable denso `𝒟 ⊆ C_c(G)⁺`, bisección determinista sobre intervalos compactos, extracción diagonal de Cantor y extensión de Cauchy.
   - `TINT-LEM-00026` y `TINT-THM-00091` (`BPI`) demuestran Tychonoff en `∏_{s ∈ S} [a_s, b_s]` y la existencia de medidas de Haar izquierda y derecha (`μR(E) = μL(E⁻¹)`) en todo grupo LCH arbitrario.
   - **Aislamiento total de `BPI` en Fase 2/2 (`BPI_LEAKS_PHASE2=0`):** ni `HaarUniquenessModular.lean` ni `HaarExamplesConvolution.lean` importan directa ni transitivamente `HaarExistence.lean`.
3. **Cero fugas de `AC` pleno y cero atajos:** `AC_LEAKS_C17=0` (cero imports directos ni transitivos de `RegularityVitali`, `ProductMeasure` ni `LinearLebesgue`), `BPI_LEAKS_PHASE2=0`, `C17_RAW_ERRORS=0`, `LEAN_SRC_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `1676b7da8c091973885dc0632e76360f8b7d8c54`, run [`52690149848`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52690149848) (`2m55s`, `2026-12-30`).
- **Fase 2/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `3162` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `TOTAL=1149`, `WITH_AX=1118`, `ZERO_AX=31`, `C17_COUNT=65`, `SORRY_AX=0`, `BAD=0`), `STATIC_FILES=79`, `STATIC_ERRORS=0`, `C17_RAW_ERRORS=0`, `AC_LEAKS_C17=0`, `BPI_LEAKS_PHASE2=0`, `C17_BOM_BAD=0`, `C17_CRLF_BAD=0`, `C01_C16_AND_PHASE1_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 2/2 (remoto, `Lean CI`):** **`PASS`** — commit certificado `5f3412e90471f4afc941c2587ff3796c53789f27`, run [`52801935491`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52801935491) (`2m58s`, `2026-12-30`).
- **Release pública:** [`v0.18.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.18.0) (tag anotado sobre `5f3412e90471f4afc941c2587ff3796c53789f27`, `LEAN_SRC_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`).

## 7. Cotejo semántico línea a línea (`PASS TOTAL`, `18/18`)

El cotejo semántico línea a línea de los cuatro módulos de `TratadoIntegracion/Chapter17/` (`18/18` nodos de `TINT-C17 v1.0.0`, `65` declaraciones auditadas) ha sido aprobado en **`PASS TOTAL`** por A. Peña (`0` bloqueantes, `0` discrepancias semánticas, `0` atajos externos, `AC_LEAKS_C17=0`, `BPI_LEAKS_PHASE2=0`), dejando constancia de cuatro notas transparentes de alcance:

1. **Topología producto de cajas de cilindros y aislamiento `BPI` (`TINT-LEM-00026`, `TINT-THM-00091`):** la topología producto `TINT_LEM_00026_piIccTop` sobre `∏_{s ∈ S} [a_s, b_s]` se define autocontenidamente mediante uniones de cilindros finitos abiertos (exactamente la topología de Tychonoff) y los filtros propios maximales (`TINT_LEM_00026_IsMaxProperFilter`) se construyen desde cero. En la teoría objeto (`ZF`), extender todo filtro propio a uno maximal equivale exactamente al Teorema del Ideal Primo Booleano (`BPI`, estrictamente más débil que `AC` pleno) y la coordenada límite se obtiene deterministamente como supremo real; en el metanivel de Lean 4, la extensión se certifica con `zorn_subset_nonempty` (`Mathlib.Order.Zorn`), manteniéndose separada en `Audit.lean` (`set-theoretic-choice: BPI` vs. `lean-meta-axioms: [propext, Classical.choice, Quot.sound]`), y totalmente aislada de la Fase 2/2 (`BPI_LEAKS_PHASE2=0`).
2. **Transferencia `Multiplicative (Fin n → ℝ)` (`TINT-COR-00028`):** dado que nuestra interfaz de grupos topológicos `TINT_DEF_00063_TopGroup` está parametrizada por la clase multiplicativa `[Group G]`, `TINT_COR_00028_euclidAddTopGroup` equipa el espacio euclidiano aditivo `(ℝⁿ, +)` a través del envoltorio canónico sin sobrecarga `Multiplicative (Fin n → ℝ)` (con biyección definicional `Multiplicative.ofAdd` / `Multiplicative.toAdd`), conservando en el enunciado `TINT_COR_00028_lebesgue_haar_char` la invariancia aditiva explícita `(fun x => x + v) '' E` y la normalización `λ_n([0, 1]ⁿ) = 1` directamente sobre `Fin n → ℝ`.
3. **Prueba local de invariancia de cizallas en `TINT-CEX-00040` (`AC_LEAKS_C17=0`):** para certificar la invariancia derecha de `μ_R = a⁻¹ dλ₂` y la fórmula modular `Δ_G(a, b) = a⁻¹` en `Aff⁺(ℝ)` sin importar `Chapter7/LinearLebesgue.lean` ni `Chapter7/ProductMeasure.lean` (que alcanzan transitivamente `Chapter5/RegularityVitali.lean`), `HaarExamplesConvolution.lean` demuestra localmente el escalamiento diagonal 2D sobre `TINT_DEF_00022_lebesgueOuterVal` y la invariancia de `λ₂` bajo cizallas `(x, y) ↦ (x, c x + y)` mediante `TINT_COR_00028_lebesgue_haar_char 2` y un recubrimiento por `N` bandas verticales (`α(c) ≤ 1` y `α(-c) α(c) = 1`), preservando estrictamente `AC_LEAKS_C17=0`.
4. **No proporcionalidad de `μ_L` y `μ_R` desde no unimodularidad (`TINT-CEX-00040`):** la cláusula final `¬ ∃ c > 0, ∀ E ∈ ℬ(Aff⁺(ℝ)), μ_R(E) = c · μ_L(E)` de `TINT_CEX_00040_affPos_non_unimodular` se deduce directamente reduciéndola por cancelación escalar a la invariancia derecha de `μ_L`, lo que por `TINT_PRO_00078_unimodular_criteria` contradice `Δ_G(2, 0) = 1/2 ≠ 1` (equivalente a evaluar sobre cajas explícitas y más limpia estructuralmente).
