---
title: "Checkpoint TINT-LEAN-0008 — Capítulo 7 (Fase 1 §§7.2–7.4, 16/24 nodos — proof-review)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0008"
version: "0.1.0"
status: "proof-review"
date: "2026-12-07"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C07 v1.0.0 (closed, Fase 1 §§7.2–7.4 completada; Fase 2 §§7.5–7.6 en curso)"
---

# `TINT-LEAN-0008` — Capítulo 7 (`proof-review` — Fase 1 §§7.2–7.4, `16/24` nodos → `151/159` acumulados)

## 1. Alcance y estado

- **Estado:** **`proof-review` (`v0.1.0`)** — Fase 1 (`TINT-LEAN-0008-A`, §§7.2–7.4: `16/24` nodos del Capítulo 7, `49` declaraciones nuevas → `151` nodos totales en repositorio: `135` `pass` C01–C06 + `16` `proof-review` C07; `538` declaraciones auditadas). La última release pública cerrada sigue siendo [`v0.7.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.7.0) (Capítulos 1–6 completos).
- **Módulos de Fase 1 (`TINT-LEAN-0008-A`, §§7.2–7.4 — `16/24` nodos, `49` declaraciones):**
  1. `TratadoIntegracion/Chapter7/ExtensionCompletion.lean` (`956` líneas, §7.2, `6` nodos, `17` declaraciones: `4` `none` + `2` `AC_omega`)
  2. `TratadoIntegracion/Chapter7/ProductMeasure.lean` (`1693` líneas, §7.3, `5` nodos, `20` declaraciones: `3` `none` + `1` `AC_omega` + `1` hoja aislada **`AC`** `TINT-CEX-00019`)
  3. `TratadoIntegracion/Chapter7/FubiniTonelli.lean` (`1839` líneas, §7.4, `5` nodos, `12` declaraciones: `3` `none` + `2` `AC_omega`; **sin referencia alguna a `TINT-CEX-00019`**)
- **Política anti-atajos (`DQA-14` / `DQA-15`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal`, `EReal`, `Real.sin`, `Real.cos`, `Real.pi`, `Real.exp` ni `Matrix.det`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`) — Fase 1 (`16` nodos):**
  - **`10` nodos con `set-theoretic-choice: none`:** `TINT-DEF-00029`, `TINT-THM-00034`, `TINT-COR-00010`, `TINT-DEF-00030`, `TINT-DEF-00031`, `TINT-PRO-00035`, `TINT-THM-00036`, `TINT-THM-00037`, `TINT-THM-00038`, `TINT-CEX-00018`.
  - **`5` nodos con `set-theoretic-choice: AC_omega`:** `TINT-THM-00035`, `TINT-PRO-00034`, `TINT-PRO-00036`, `TINT-COR-00011`, `TINT-CEX-00017`.
  - **`1` hoja aislada con `set-theoretic-choice: AC`:** `TINT-CEX-00019` (aislada al final de `ProductMeasure.lean`, heredando `AC` exclusivamente de `TINT_THM_00027_vitaliSet`; ningún otro nodo del Capítulo 7 la invoca).

## 2. Mapa 1-a-1 de nodos del Capítulo 7 — Fase 1 (`16/24` nodos — `proof-review`)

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

## 3. Evidencia de compilación, auditoría y escaneo estático (Fase 1)

```text
✔ [2242/2245] Built TratadoIntegracion.Chapter7.FubiniTonelli (25s)
ℹ [2243/2245] Built TratadoIntegracion.Audit (19s)
✔ [2244/2245] Built TratadoIntegracion (19s)
Build completed successfully (2245 jobs).
LAKE_BUILD_EXIT=0
AUDIT_EXIT=0
TOTAL=538 (WITH_AXIOMS=523, AXIOM_FREE=15)
BAD=0
SORRY_AX=0
FILES_SCANNED=33
STATIC_VIOLATIONS=0
PIN_DIFF_EXIT=0
```

## 4. Hashes SHA-256 de fuentes (Fase 1)

| Archivo | Líneas | SHA-256 |
|---|---:|---|
| `TratadoIntegracion.lean` | 33 | `d8a80beec7fda248aafe2348660c62b2ae7781842e268ea4af8c995149d7fc2b` |
| `TratadoIntegracion/Audit.lean` | 649 | `2d3851cfdbab66e47cad71aa93980b005a8c32f7700edea57bec5344a924ff76` |
| `TratadoIntegracion/Chapter7/ExtensionCompletion.lean` | 956 | `5b5017ede991ab82428af70700802f088df6533fe595ebde34046b90482eeffe` |
| `TratadoIntegracion/Chapter7/ProductMeasure.lean` | 1693 | `4395558c1b8c485f3555c776b414790574cf44a804fb0ca8965ebdb6654b4eea` |
| `TratadoIntegracion/Chapter7/FubiniTonelli.lean` | 1839 | `36a714154260e15b72abad7019f419af8c87b89197d3ea3f96ceaa303cdcf275` |
