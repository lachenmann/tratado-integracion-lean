---
title: "Checkpoint TINT-LEAN-0008 — Capítulo 7 completo (§§7.2–7.6, 24/24 nodos — closed v1.0.0 / v0.8.0)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0008"
version: "1.0.0"
status: "closed"
date: "2026-12-07"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C07 v1.0.0 (closed, Cap. 7 completo §§7.2–7.6)"
release-tag: "v0.8.0"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.8.0"
---

# `TINT-LEAN-0008` — Capítulo 7 completo (`closed v1.0.0` / [`v0.8.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.8.0) — §§7.2–7.6, `24/24` nodos → `159/159` acumulados)

## 1. Alcance y estado

- **Estado:** **`closed` (`v1.0.0`)** — Release pública [`v0.8.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.8.0) (**Capítulos 1–7 completos 100 % certificados en Lean 4: `159/159` nodos en `pass`, `589` declaraciones auditadas, `0` en `proof-review`**). Cotejo semántico línea a línea independiente de los 5 módulos de `Chapter7/` completado con dictamen **`PASS (24/24 nodos, 100 declaraciones, 0 discrepancias semánticas, 0 atajos, 0 fugas de TINT-CEX-00019)`** y cierre autorizado formalmente por el autor del tratado (A. Peña).
- **Base previa cerrada:** Capítulos 1–6 completos (`TINT-LEAN-0001`–`0007`: `135/135` nodos, `489` declaraciones en `pass`, releases `v0.1.0`–`v0.7.0`).
- **Módulos del Capítulo 7 (`5` módulos, `11 871` líneas, `24/24` nodos, `100` declaraciones):**
  1. `TratadoIntegracion/Chapter7/ExtensionCompletion.lean` (`956` líneas, §7.2, `6` nodos, `17` declaraciones: `4` `none` + `2` `AC_omega`)
  2. `TratadoIntegracion/Chapter7/ProductMeasure.lean` (`1693` líneas, §7.3, `5` nodos, `20` declaraciones: `3` `none` + `1` `AC_omega` + `1` hoja aislada **`AC`** `TINT-CEX-00019`)
  3. `TratadoIntegracion/Chapter7/FubiniTonelli.lean` (`1839` líneas, §7.4, `5` nodos, `12` declaraciones: `3` `none` + `2` `AC_omega`; **sin referencia alguna a `TINT-CEX-00019`**)
  4. `TratadoIntegracion/Chapter7/LinearLebesgue.lean` (`2528` líneas, §7.5, `4` nodos, `31` declaraciones: `2` `none` + `2` `AC_omega`; determinante de Leibniz propio desde inversiones de `Equiv.Perm (Fin n)` sin `Matrix.det`)
  5. `TratadoIntegracion/Chapter7/ChangeOfVariables.lean` (`4855` líneas, §7.6, `4` nodos, `20` declaraciones: `1` `none` + `3` `AC_omega`; cambio de variables `C¹` completo con malla determinista diádica, coordenadas polares reutilizando `TINT_DEF_00013_sin`/`cos` y `TINT_PRO_00021_pi`, exponencial propia por serie de potencias `TINT_COR_00013_exp` e integral gaussiana `∫_ℝ exp(-x²) dλ₁ = √π`)
- **Política anti-atajos (`DQA-14` / `DQA-15`):** `0` imports ni usos de `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal`, `EReal`, `Real.sin`, `Real.cos`, `Real.pi`, `Real.exp` ni `Matrix.det`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`) — Capítulo 7 completo (`24` nodos):**
  - **`13` nodos con `set-theoretic-choice: none`:** `TINT-DEF-00029`, `TINT-THM-00034`, `TINT-COR-00010`, `TINT-DEF-00030`, `TINT-DEF-00031`, `TINT-PRO-00035`, `TINT-THM-00036`, `TINT-THM-00037`, `TINT-THM-00038`, `TINT-CEX-00018`, `TINT-DEF-00032`, `TINT-LEM-00009`, `TINT-DEF-00033`.
  - **`10` nodos con `set-theoretic-choice: AC_omega`:** `TINT-THM-00035`, `TINT-PRO-00034`, `TINT-PRO-00036`, `TINT-COR-00011`, `TINT-CEX-00017`, `TINT-THM-00039`, `TINT-COR-00012`, `TINT-LEM-00010`, `TINT-THM-00040`, `TINT-COR-00013`.
  - **`1` hoja aislada con `set-theoretic-choice: AC`:** `TINT-CEX-00019` (aislada al final de `ProductMeasure.lean`, heredando `AC` exclusivamente de `TINT_THM_00027_vitaliSet`; `CEX19_LEAKS=0`: ningún otro módulo del tratado la importa o invoca).
- **CI remota (`Lean CI`):**
  - **Fase 1 (`TINT-LEAN-0008-A`):** commit `7269f8c31ffff8614718588acb2924bc401c9659`, run [`47942808512`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47942808512) — **`PASS`**.
  - **Fase 2 (`TINT-LEAN-0008-B`):** commit `3ff9f635c646aef73963ecb1385afe19e71246bf`, run [`47955817821`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47955817821) — **`PASS`**.

## 2. Mapa 1-a-1 de nodos del Capítulo 7 (`24/24` nodos — `pass`, `closed v1.0.0` / `v0.8.0`)

| `result-id` | Localizador `TINT-C07` | Módulo Lean | Declaraciones auditadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-DEF-00029` | §7.2.1 | `Chapter7/ExtensionCompletion.lean` | `TINT_DEF_00029_PreMeasure`, `_IsSigmaFinitePreMeasure`, `_IsPiSystem`, `_IsLambdaSystem` | `none` | `none` / `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00034` | §7.2.2 | `Chapter7/ExtensionCompletion.lean` | `TINT_THM_00034_lambdaGenerated`, `_pi_lambda` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00010` | §7.2.3 | `Chapter7/ExtensionCompletion.lean` | `TINT_COR_00010_uniqueness_pi_system` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00035` | §7.2.4 | `Chapter7/ExtensionCompletion.lean` | `TINT_THM_00035_inducedOuterVal`, `_inducedOuter`, `_extendedMeasure`, `_caratheodory_hahn` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00030` | §7.2.5 | `Chapter7/ExtensionCompletion.lean` | `TINT_DEF_00030_completedSets`, `_completedVal` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00034` | §7.2.6 | `Chapter7/ExtensionCompletion.lean` | `TINT_PRO_00034_well_defined`, `_completedSigma`, `_completedMeasure`, `_completion_properties` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00031` | §7.3.1 | `Chapter7/ProductMeasure.lean` | `TINT_DEF_00031_measurableRectangles`, `_productSigma`, `_sectionX`, `_sectionY`, `_funSectionX`, `_funSectionY` | `none` | `none` |
| `TINT-PRO-00035` | §7.3.2 | `Chapter7/ProductMeasure.lean` | `TINT_PRO_00035_section_set_measurable`, `_section_fun_measurable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00036` | §7.3.3 | `Chapter7/ProductMeasure.lean` | `TINT_THM_00036_section_measures_and_iterated`, `_productMeasure`, `_productMeasure_spec` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00036` | §7.3.4 | `Chapter7/ProductMeasure.lean` | `TINT_PRO_00036_prodEquiv`, `_borelLebesgueMeasure`, `_borel_product`, `_lebesgue_eq_borel_completion`, `_borel_product_measure`, `_lebesgueProdTargetSigma`, `_lebesgueProdTargetMeasure`, `_lebesgue_product_and_completion` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00019` | §7.3.5 | `Chapter7/ProductMeasure.lean` | `TINT_CEX_00019_product_lebesgue_not_complete` | **`AC`** (hoja aislada) | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00037` | §7.4.1 | `Chapter7/FubiniTonelli.lean` | `TINT_THM_00037_tonelli` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00038` | §7.4.2 | `Chapter7/FubiniTonelli.lean` | `TINT_THM_00038_fubini` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00011` | §7.4.3 | `Chapter7/FubiniTonelli.lean` | `TINT_COR_00011_completed_approx`, `_completed_tonelli`, `_completed_fubini` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00017` | §7.4.4 | `Chapter7/FubiniTonelli.lean` | `TINT_CEX_00017_borelUnit`, `_lebesgueUnit`, `_countingUnit`, `_diagonal`, `_diagonal_non_sigma_finite` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00018` | §7.4.5 | `Chapter7/FubiniTonelli.lean` | `TINT_CEX_00018_band`, `_alternating_band_no_fubini` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00032` | §7.5.1 | `Chapter7/LinearLebesgue.lean` | `TINT_DEF_00032_IsLinearMapRn`, `_MatrixRn`, `_stdBasis`, `_matApply`, `_matOfLinear`, `_matMul`, `_matId`, `_matTranspose`, `_IsInvertibleMat`, `_vecInfNorm`, `_matInfNorm`, `_permInversions`, `_permSign`, `_leibnizDet`, `_permMat`, `_scaleMat`, `_shearMat`, `_IsOrthogonalMat` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00009` | §7.5.2 | `Chapter7/LinearLebesgue.lean` | `TINT_LEM_00009_ElemMat`, `_ElemMat.toMat`, `_ElemMat.inv`, `_elemListProd`, `_IsRREF`, `_gauss_reduction`, `_row_and_elem_ops`, `_det_mul_transpose_orth`, `_norm_and_continuity` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00039` | §7.5.3 | `Chapter7/LinearLebesgue.lean` | `TINT_THM_00039_linear_measure`, `_linear_nnIntegral`, `_linear_l1Integral` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00012` | §7.5.4 | `Chapter7/LinearLebesgue.lean` | `TINT_COR_00012_orthogonal_isometry_invariance` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00033` | §7.6.1 | `Chapter7/ChangeOfVariables.lean` | `TINT_DEF_00033_HasFrechetDerivAtN`, `_HasPartialDerivAt`, `_partialDeriv`, `_jacobianMat`, `_IsContinuousOnN`, `_IsC1On`, `_IsC1Diffeo` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00010` | §7.6.2 | `Chapter7/ChangeOfVariables.lean` | `TINT_LEM_00010_frechet_and_chain`, `_lipschitz_on_box`, `_lusin_N`, `_cubic_distortion` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00040` | §7.6.3 | `Chapter7/ChangeOfVariables.lean` | `TINT_THM_00040_change_of_variables` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00013` | §7.6.4 | `Chapter7/ChangeOfVariables.lean` | `TINT_COR_00013_polarU`, `_polarSlit`, `_polarV`, `_polarPhi`, `_exp`, `_polarPsi`, `_polar_coordinates`, `_gaussian_integral` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |

## 3. Evidencia de compilación, auditoría y escaneo estático (Fase 2 — Capítulo 7 completo)

```text
✔ [2234/2234] Built TratadoIntegracion.Chapter7.LinearLebesgue (33s)
✔ [2238/2238] Built TratadoIntegracion.Chapter7.ChangeOfVariables (62s)
ℹ [2245/2247] Built TratadoIntegracion.Audit (34s)
✔ [2246/2247] Built TratadoIntegracion (24s)
Build completed successfully (2247 jobs).
LAKE_BUILD_EXIT=0
AUDIT_EXIT=0
TOTAL=589 (WITH_AXIOMS=574, AXIOM_FREE=15)
BAD=0
SORRY_AX=0
FILES_SCANNED=36
STATIC_VIOLATIONS=0
CEX19_LEAKS=0
PIN_DIFF_EXIT=0
```

## 4. Hashes SHA-256 de fuentes (Capítulo 7 completo)

| Archivo | Líneas | SHA-256 |
|---|---:|---|
| `TratadoIntegracion.lean` | 35 | `c6cfcbfedf202264e616283fa1c24b0abb08102088624a59b19ebdffd3ba0bc5` |
| `TratadoIntegracion/Audit.lean` | 706 | `2cdcb21915a5d4c7874cfd4c90f904ae6a25affbb0fd83362c005aa266e3caba` |
| `TratadoIntegracion/Chapter7/ExtensionCompletion.lean` | 956 | `5b5017ede991ab82428af70700802f088df6533fe595ebde34046b90482eeffe` |
| `TratadoIntegracion/Chapter7/ProductMeasure.lean` | 1693 | `4395558c1b8c485f3555c776b414790574cf44a804fb0ca8965ebdb6654b4eea` |
| `TratadoIntegracion/Chapter7/FubiniTonelli.lean` | 1839 | `36a714154260e15b72abad7019f419af8c87b89197d3ea3f96ceaa303cdcf275` |
| `TratadoIntegracion/Chapter7/LinearLebesgue.lean` | 2528 | `98981d9ed23e165eb93320e3956b800301be3ec086cd8012ebeeaf23808fe2fa` |
| `TratadoIntegracion/Chapter7/ChangeOfVariables.lean` | 4855 | `88127b7878f2306b1ed5cbc1f9804838a8ac4896ad540e65f9d27450f40c2db0` |
