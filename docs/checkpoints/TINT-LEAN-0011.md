---
checkpoint-id: "TINT-LEAN-0011"
project-id: "TINT"
treatise-unit: "TINT-C10"
treatise-version: "1.0.0"
phase: "Completo (Fases 1/2 y 2/2: Secciones 10.2–10.6 — BV, escalera de Cantor, AC, Banach–Zarecki, TFC de Lebesgue, cambio de variable monótono, grieta x² sin(1/x²) y descomposición de Lebesgue en BV)"
version: "1.0.0"
status: "closed"
date: "2026-12-25"
release-tag: "v0.11.0"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.11.0"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-chapter: 20
nodes-total-chapter: 20
nodes-accumulated: 230
nodes-target-total: 230
declarations-in-chapter: 42
declarations-accumulated: 797
semantic-audit: "PASS (20/20 nodos, 42 declaraciones, 0 bloqueantes, 0 atajos, 0 fugas de AC pleno ni DC)"
---

# `TINT-LEAN-0011` — Capítulo 10 completo (§§10.2–10.6) — `closed v1.0.0` / release `v0.11.0`

Formalización completa en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes de Mathlib, y **100 % libre de `AC` pleno y de `DC`**) de los **20/20 nodos** del Capítulo 10 (`TINT-C10 v1.0.0 — CLOSED`): **`20/20` nodos C10**, **`230/230` nodos acumulados (ecuador del tratado — 100 % de paridad formal en Capítulos 1–10)**, **`42` declaraciones nuevas (`19` Fase 1 + `23` Fase 2) / `797` acumuladas**.

> **Estado:** **`closed` (`v1.0.0`, release [`v0.11.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.11.0))** — Aprobado por cotejo semántico línea a línea independiente (**`PASS (20/20 nodos, 42 declaraciones)`**: `0` bloqueantes, `0` atajos, `0` fugas de `AC` pleno ni `DC`) y cerrado oficialmente por autorización expresa de **A. Peña**.

## 1. Módulos y cobertura (`20/20` nodos C10 · `42` declaraciones nuevas · `797` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter10/BoundedVariationLebesgue.lean` | 1/2 (§10.2) | `TINT-DEF-00044`, `TINT-PRO-00049`, `TINT-THM-00054`, `TINT-CEX-00027` | 12 | `3` `none` + `1` `AC_omega` | `pass` |
| `TratadoIntegracion/Chapter10/CantorStaircase.lean` | 1/2 (§10.3) | `TINT-EXA-00005`, `TINT-PRO-00050`, `TINT-CEX-00028` | 7 | `2` `none` + `1` `AC_omega` | `pass` |
| `TratadoIntegracion/Chapter10/AbsoluteContinuityBanachZarecki.lean` | 2/2 (§10.4) | `TINT-DEF-00045`, `TINT-PRO-00051`, `TINT-CEX-00029`, `TINT-PRO-00052`, `TINT-LEM-00014`, `TINT-THM-00055`, `TINT-COR-00020` | 12 | `3` `none` + `4` `AC_omega` | `pass` |
| `TratadoIntegracion/Chapter10/LebesgueFTC.lean` | 2/2 (§10.5) | `TINT-THM-00056`, `TINT-COR-00021`, `TINT-THM-00057`, `TINT-CEX-00030` | 5 | `0` `none` + `4` `AC_omega` | `pass` |
| `TratadoIntegracion/Chapter10/LebesgueDecompositionBV.lean` | 2/2 (§10.6) | `TINT-DEF-00046`, `TINT-THM-00058` | 6 | `1` `none` + `1` `AC_omega` | `pass` |
| **Total Capítulo 10 (`TINT-LEAN-0011`)** | **1/2 + 2/2** | **20/20 nodos C10** | **42** | **`9` `none` + `11` `AC_omega` (`0` `AC` pleno, `0` `DC`)** | **`pass`** |

## 2. Declaraciones públicas y separación `set-theoretic-choice` vs. `lean-meta-axioms`

Todas las 42 declaraciones públicas de `Chapter10/` reportan en `TratadoIntegracion/Audit.lean` únicamente la huella estándar de Mathlib `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` axiomas adicionales).

### Fase 1/2 (§§10.2–10.3 — `7/20` nodos, `19` declaraciones)
- **`TINT-DEF-00044` (`choice-use: none`):** `TINT_DEF_00044_varCum`, `_posVar`, `_negVar`, `_bvNorm`, `_BVSpace`. Normalización a `0` fuera de `[a, b]` para la separación estricta en `TINT_DEF_00035_RealNormedSpace`.
- **`TINT-PRO-00049` (`choice-use: none`):** `TINT_PRO_00049_jordan_minimal_decomp`, `_varCum_continuity_and_lateral`, `_bvNormedSpace`, `_bv_algebra_and_banach`.
- **`TINT-THM-00054` (`choice-use: AC_omega`):** `TINT_THM_00054_bv_diff_and_var_deriv` (vía Fubini 1915, `TINT_COR_00019_fubini_1915_monotone_series`).
- **`TINT-CEX-00027` (`choice-use: none`):** `TINT_CEX_00027_xSinPiOverX`, `_xSinPiOverX_cont_not_bv` (usando `TINT_DEF_00013_sin`, `TINT_PRO_00021_pi` y cota diádica elemental de la serie armónica).
- **`TINT-EXA-00005` (`choice-use: none`):** `TINT_EXA_00005_cantorStageFun`, `_step_bound`, `_eq_piecewise`, `_unif_cauchy`, `_cantorFun`.
- **`TINT-PRO-00050` (`choice-use: none`):** `TINT_PRO_00050_cantorFun_properties`.
- **`TINT-CEX-00028` (`choice-use: AC_omega`):** `TINT_CEX_00028_cantorFun_breaks_ftc_and_lusinN`.

### Fase 2/2 (§§10.4–10.6 — `13/20` nodos, `23` declaraciones)
- **`TINT-DEF-00045` (`choice-use: none`):** `TINT_DEF_00045_IsLipOnIcc`, `_IsACOnIcc`, `_HasLusinN`.
- **`TINT-PRO-00051` (`choice-use: none`):** `TINT_PRO_00051_lip_subset_ac_subset_cont_bv`, `_ACSpace`, `_ac_algebra_and_closed_banach`, `_ac_iff_varCum_and_jordan`.
- **`TINT-CEX-00029` (`choice-use: none`):** `TINT_CEX_00029_sqrt_ac_not_lip` (`√x` en `[0, 1]`).
- **`TINT-PRO-00052` (`choice-use: AC_omega`):** `TINT_PRO_00052_lebesgue_integral_ac` (continuidad absoluta de la integral indefinida de Lebesgue).
- **`TINT-LEM-00014` (`choice-use: AC_omega`):** `TINT_LEM_00014_image_outer_measure_bound` (cota de medida exterior de la imagen por comprensión de bolas, sin selección simultánea ni `AC` pleno).
- **`TINT-THM-00055` (`choice-use: AC_omega`):** `TINT_THM_00055_banach_zarecki` (caracterización `AC([a, b]) ↔ C([a, b]) ∩ BV([a, b]) ∩ (N)`).
- **`TINT-COR-00020` (`choice-use: AC_omega`):** `TINT_COR_00020_const_of_lusinN_and_deriv_zero_ae`.
- **`TINT-THM-00056` (`choice-use: AC_omega`):** `TINT_THM_00056_lebesgue_ftc` (TFC I y II de Lebesgue, variación total `V_a^b(F) = ∫_{[a,b]} |F'| dλ₁` y unicidad salvo constante).
- **`TINT-COR-00021` (`choice-use: AC_omega`):** `TINT_COR_00021_integration_by_parts_ac`.
- **`TINT-THM-00057` (`choice-use: AC_omega`):** `TINT_THM_00057_monotone_ac_change_of_variables` (cambio de variable monótono `AC`).
- **`TINT-CEX-00030` (`choice-use: AC_omega`):** `TINT_CEX_00030_x2SinInvX2`, `_lebesgue_irreducible_gap` (`x² sin(1/x²)` diferenciable en todo `[0, 1]` con derivada fuera de `ℒ¹([0, 1])`).
- **`TINT-DEF-00046` (`choice-use: none`):** `TINT_DEF_00046_IsSingularBV`, `_bvLeftLim`, `_bvRightLim`, `_jumpPart`, `_IsPureJumpBV`.
- **`TINT-THM-00058` (`choice-use: AC_omega`):** `TINT_THM_00058_lebesgue_decomposition_bv` (descomposición canónica única `f = f(a) + f_ac + f_s` con preservación de monotonía y aditividad exacta `V_a^b(f) = ∫_{[a,b]} |f'| dλ₁ + V_a^b(f_s)`, y escisión tripartita única `f = f(a) + f_ac + f_salto + f_cs`).

## 3. Dictamen de cotejo semántico independiente y notas transparentes de alcance

- **Dictamen independiente:** **`PASS (20/20 nodos, 42 declaraciones)`** — `0` bloqueantes, `0` discrepancias semánticas, `0` atajos de Mathlib, `0` fugas de `AC` pleno ni `DC`.
- **Cinco notas transparentes de alcance:**
  1. **Constantes en el álgebra de Banach de `BV` (`TINT_PRO_00049_bv_algebra_and_banach`):** se emplean las constantes explícitas `M_f = ‖f‖_BV` (y análogamente `M_g = ‖g‖_BV`) para la submultiplicatividad / acotación del producto `fg`.
  2. **Normalización de dominio (`BVSpace` / `ACSpace`):** los elementos de `TINT_DEF_00044_BVSpace` y `TINT_PRO_00051_ACSpace` se normalizan a `0` fuera de `[a, b]` para garantizar la separación estricta `‖f‖_BV = 0 ↔ f = 0` en `TINT_DEF_00035_RealNormedSpace`.
  3. **Suficiencia estricta en el recíproco de `TINT-THM-00056`(2):** la formulación formalizada expresa fielmente la suficiencia estricta en el sentido de que si `F` es diferenciable en todo `[a, b]` salvo un conjunto nulo y satisface la representación integral de `F'`, entonces `F ∈ AC([a, b])` con `V_a^b(F) = ∫_{[a, b]} |F'| dλ₁` y unicidad salvo constante.
  4. **Suma incondicional sobre el subtipo numerable `Df` (`TINT-DEF-00046` / `TINT-THM-00058`):** la función de saltos `TINT_DEF_00046_jumpPart` se expresa mediante suma incondicional (`tsum`) sobre el subtipo numerable de discontinuidades `Df = { t ∈ [a, b] | ¬ ContinuousWithinAt f [a, b] t }`, garantizando independencia de la enumeración.
  5. **Límite de heartbeats local (`TINT_THM_00058`):** se emplea `set_option maxHeartbeats 600000 in` únicamente sobre `TINT_THM_00058_lebesgue_decomposition_bv` (siguiendo el precedente de `Chapter9/MonotoneDifferentiation.lean:1745`), sin alterar la configuración global del proyecto.

## 4. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Archivos `.lean` inalterados al cierre (`LEAN_DIFF_EXIT=0`)** y Capítulos 1–9 intactos (`C01_C09_DIFF_EXIT=0`).
- **`lake build`:** `PASS` (`2262 jobs`, `0` errores, `0` warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `AUDIT_EXIT=0 TOTAL=797 WITH_AX=781 ZERO_AX=16 AUDIT_BAD=0 SORRY_AX=0`.
- **Escaneo estático y aislamiento fundacional (`DQA-18`):** `STATIC_ERRORS=0`, `AC_LEAKS_C10=0`.

## 5. CI en GitHub Actions y release `v0.11.0`

- **Fase 1/2 (`main`):** commit `6a89628c2e1b7a02c953ee54b3d82f9e05fc07b0`; `Lean CI` run `50951756040` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50951756040`).
- **Fase 2/2 (`main`):** commit `a95d33611256bfe63003db0955cf5b5fc9a2d98d`; `Lean CI` run `50991853687` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50991853687`).
- **Release estable:** [`v0.11.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.11.0) (`closed v1.0.0`, commit y CI run registrados en `CHANGELOG.md` y en `00 - Administración/LEAN_VERIFICATION_REGISTRY.md`).
