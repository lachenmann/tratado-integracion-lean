# Tratado de integración — Verificación formal en Lean 4 (`tratado-integracion-lean`)

Capa de certificación formal en Lean 4 del ***Tratado de integración: teoría e historia de la integral*** (`TINT`), de **A. Peña** (extensión formal especializada del [*Tratado moderno de Análisis*](https://github.com/lachenmann/tratado-analisis-lean), `TA`).

## Relación normativa

El texto matemático en Markdown de la bóveda canónica (`Tratado de integración/`) sigue siendo la única fuente normativa del tratado. Este repositorio actúa como segundo sistema de control de calidad (`prueba humana completa + DAG deductivo + certificación en Lean 4`).

## Nivel de certificación y política anti-atajos (`DQA-14`)

- **Nivel:** `lean-structural` sobre el cuerpo ordenado completo arquimediano `ℝ` de Mathlib (que corresponde al suelo heredado de las unidades cerradas de `TA` Capítulos 0–20 conforme a `TINT-0001` §§1–3).
- **Construcción propia:** todas las definiciones y teoremas propios de `TINT` (funcional de área admisible, principio de exhaución, particiones, sumas de Cauchy–Riemann y Darboux, oscilación, contenido nulo, medida nula elemental, Peano–Jordan, Riemann–Stieltjes y variación acotada) se construyen y demuestran desde cero.
- **Prohibición estricta en Capítulos 1–4:** no se importan `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral` ni equivalentes de integración de Mathlib.
- **Integridad:** cero `sorry`, cero `admit`, cero `axiom` local, cero `unsafe`, `autoImplicit = false` y `warningAsError = true`.

## Versionado fijado

| Componente | Pin fijado |
|---|---|
| Lean 4 | `leanprover/lean4:v4.32.1` |
| Mathlib | `v4.32.1` (`520045ab14e26149ee970e2e617ca04b09bde5d6`) |
| Checkpoint actual | `TINT-LEAN-0001` (`v0.1.0`, muestra vertical C01) |

## Nodos certificados (`TINT-LEAN-0001` — Capítulo 1, §§1.2–1.3)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-PRO-00001` | §1.2.1 | `Chapter1/PowerSums.lean` | `TINT_PRO_00001_sum_naturals` | `none` |
| `TINT-PRO-00002` | §1.2.2 | `Chapter1/PowerSums.lean` | `TINT_PRO_00002_sum_squares` | `none` |
| `TINT-COR-00001` | §1.2.3 | `Chapter1/PowerSums.lean` | `TINT_COR_00001_archimedean_squares_bounds` | `none` |
| `TINT-PRO-00003` | §1.2.4 | `Chapter1/PowerSums.lean` | `TINT_PRO_00003_sum_cubes` | `none` |
| `TINT-THM-00001` | §1.3.1 | `Chapter1/Exhaustion.lean` | `TINT_THM_00001_exhaustion_unique`, `_tendsto`, `_monotone` | `none` |
| `TINT-LEM-00001` | §1.3.2 | `Chapter1/Exhaustion.lean` | `TINT_LEM_00001_eudoxus_archimedes` | `none` |
| `TINT-CEX-00001` | §1.3.3 | `Chapter1/Exhaustion.lean` | `TINT_CEX_00001_exhaustion_necessity` | `none` |
| `TINT-DEF-00001` | §1.3.4 | `Chapter1/Exhaustion.lean` | `TINT_DEF_00001_AdmissibleArea`, `_AdditiveAreaFamily` | `none` |
| `TINT-PRO-00004` | §1.3.5 | `Chapter1/Exhaustion.lean` | `TINT_PRO_00004_finite_additivity`, `_abs_bound`, `_const`, `_locality` | `none` |

## Reproducibilidad local

```bash
lake exe cache get
lake build
lake env lean TratadoIntegracion/Audit.lean
```

> **Nota sobre axiomas:** `#print axioms` reporta los axiomas metateóricos de Lean 4 (`propext`, `Classical.choice`, `Quot.sound`). La presencia de `Classical.choice` en el metanivel proviene de la representación de `ℝ` y los cocientes de Mathlib y no implica uso del axioma de elección en la teoría objeto (`set-theoretic-choice`).

## Licencia

Apache License 2.0 (véanse `LICENSE` y `NOTICE`).
