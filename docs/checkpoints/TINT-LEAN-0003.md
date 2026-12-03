---
title: "Checkpoint TINT-LEAN-0003 — Núcleo Cauchy–Darboux del Capítulo 2 (8 nodos)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0003"
version: "0.1.0"
status: "proof-review"
date: "2026-12-03"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C02 v1.0.0 (§§2.2–2.3.5, closed)"
---

# `TINT-LEAN-0003` — Núcleo Cauchy–Darboux del Capítulo 2 (`8` nodos)

## 1. Alcance y estado

- **Estado:** `proof-review` (pendiente de cotejo semántico línea a línea independiente y autorización autoral de cierre / release).
- **Base previa:**
  - `TINT-LEAN-0001` (`closed v1.0.0`, release `v0.1.0`, commit `5ef5bd70813db6cff468d4f0e1b3a059f134c773`): 9 nodos C01 (§§1.2–1.3), 15 declaraciones.
  - `TINT-LEAN-0002` (`proof-review`, commit `079309a63a7e765823b15e30a46b613fd81a5984`, CI run `47034066965` PASS): 14 nodos C01 (§§1.4–1.8), 40 declaraciones (Capítulo 1 completo: `23/23` nodos).
- **Aporte de `TINT-LEAN-0003`:** certificación del núcleo Cauchy–Darboux del Capítulo 2 (`8` nodos, `34` declaraciones adicionales; **31 nodos / 89 declaraciones acumuladas** en el repositorio):
  1. `TratadoIntegracion/Chapter2/Partitions.lean` (§2.2, 3 nodos, 19 declaraciones)
  2. `TratadoIntegracion/Chapter2/Darboux.lean` (§§2.3.1–2.3.5, 5 nodos, 15 declaraciones)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral` o `MeasureTheory.Integral`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines de toolchain y Mathlib inalterados (`git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json` = `0`).

## 2. Mapa 1-a-1 de nodos certificados en `TINT-LEAN-0003`

| `result-id` | Localizador `TINT-C02` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-DEF-00003` | §2.2.1 | `Chapter2/Partitions.lean` | `TINT_DEF_00003_Partition`, `_Tag`, `_leftTag`, `_riemannSum` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00003` | §2.2.2 | `Chapter2/Partitions.lean` | `TINT_LEM_00003_sum_widths`, `_equidistant`, `_equidistant_mesh`, `_exists_equidistant_mesh_lt`, `_commonRefinement`, `_coverIdx`, `_coverIdx_spec`, `_coverIdx_unique`, `_mesh_le_of_refines`, `_sum_regroup`, `_commonRefinement_unique` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00005` | §2.2.3 | `Chapter2/Partitions.lean` | `TINT_THM_00005_cauchy_exists_unique`, `_cauchyIntegral`, `_cauchyIntegral_spec`, `_cauchyAreaFamily` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00004` | §2.3.1 | `Chapter2/Darboux.lean` | `TINT_DEF_00004_subInf`, `_subSup`, `_lowerSum`, `_upperSum` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00009` | §2.3.2 | `Chapter2/Darboux.lean` | `TINT_PRO_00009_darboux_bounds`, `_refinement_mono`, `_lower_le_upper` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00005` | §2.3.3 | `Chapter2/Darboux.lean` | `TINT_DEF_00005_lowerIntegral`, `_upperIntegral`, `_lower_le_upper`, `_DarbouxIntegrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-NOT-00002` | §2.3.4 | `Chapter2/Darboux.lean` | `TINT_NOT_00002_RiemannSet`, `_integral`, `_integral_eq_upper` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00006` | §2.3.5 | `Chapter2/Darboux.lean` | `TINT_THM_00006_darboux_criterion` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Notas de diseño estructural

1. **Representación canónica de particiones (`TINT-DEF-00003`):** una partición `P : TINT_DEF_00003_Partition a b hab` se modela mediante su conjunto finito de nodos `nodes : Finset ℝ` con `a ∈ nodes`, `b ∈ nodes` y `nodes ⊆ [a, b]`; la lista estrictamente creciente `pts : Fin (P.n + 1) ↪o ℝ` se extrae vía `Finset.orderEmbOfFin`. Esta representación hace extensional la igualdad de particiones y directa la unicidad del refinamiento común `P₁.nodes ∪ P₂.nodes`.
2. **Reagrupación sobre refinamientos (`TINT_LEM_00003_sum_regroup`):** para todo refinamiento `P ≼ P'`, la aplicación `TINT_LEM_00003_coverIdx` asigna a cada subintervalo de `P'` el único subintervalo de `P` que lo contiene y demuestra la identidad exacta `∑ i, c i * Δx_i = ∑ j, c (coverIdx j) * Δz_j`, unificando tanto la estimación de Cauchy (`TINT-THM-00005`) como la monotonía de Darboux por refinamiento (`TINT-PRO-00009`).
3. **Realización del marco axiomático del Capítulo 1 (`TINT_THM_00005_cauchyAreaFamily`):** instancia explícitamente `TINT_DEF_00001_AdditiveAreaFamily a b hab {f | ContinuousOn f (Set.Icc a b)}` demostrando (A1)–(A4) sobre las restricciones de la integral de Cauchy.

## 4. Evidencia de compilación, auditoría y escaneo estático

### 4.1. `lake build`

```text
✔ [1580/1581] Built TratadoIntegracion.Chapter2.Partitions (20s)
✔ [2210/2213] Built TratadoIntegracion.Chapter2.Darboux (17s)
ℹ [2211/2213] Built TratadoIntegracion.Audit (17s)
✔ [2212/2213] Built TratadoIntegracion (17s)
Build completed successfully (2213 jobs).
```

### 4.2. Auditoría de axiomas, escaneo estático y pines

```text
AUDIT_DECLS=89 SORRY_AX=0
Static scan checked 8 files: 0 violations.
PIN_DIFF_EXIT=0
```

Todas las **89 declaraciones** (15 de `TINT-LEAN-0001` + 40 de `TINT-LEAN-0002` + 34 de `TINT-LEAN-0003`) dependen exclusivamente de `[propext, Classical.choice, Quot.sound]` (con `0` apariciones de `sorryAx` ni axiomas locales).

## 5. Hashes SHA-256 de fuentes Lean

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `8f5876a8e4b1471d2eac0d37841a5641ad837b1fc5d567a79f8a5f1c5a54569b` |
| `TratadoIntegracion/Audit.lean` | `8f8c471e9ca2a1be19274b2801b54408cd9a09ef4d649e4d8f4dad1f1030d3cf` |
| `TratadoIntegracion/Chapter1/PowerSums.lean` | `0c8663c40b7c59506a7c7b7d1263190e4301a8d311d77a31d2b8f88af91665e1` |
| `TratadoIntegracion/Chapter1/Exhaustion.lean` | `10c112b6c22dbf6fe552eacdc563ea9debd165922a8b5c5e94fdd0e933b676b5` |
| `TratadoIntegracion/Chapter1/Archimedes.lean` | `e768793ab8a8750c0ea012d87faa9da1c8c221c0e3d1dfc91ca34e19a395505f` |
| `TratadoIntegracion/Chapter1/Fermat.lean` | `47d1c7f6eabfe1d19352cbe45fd22388b9c8cf72d03949d0664147140e1bcb36` |
| `TratadoIntegracion/Chapter1/BarrowDirichlet.lean` | `826d3ce1c58c9fbf442501043f78bdbfca8d43116de8d84c400df251bf5cc517` |
| `TratadoIntegracion/Chapter2/Partitions.lean` | `e7d79e836af998a740babb294ba0f99b00e172a35835c99b2884533a18e184f6` |
| `TratadoIntegracion/Chapter2/Darboux.lean` | `d99853fa8e409cf850280b611c9969cc7c1c8f17d4cd56a6b9cd6bed0aaac334` |

## 6. Commit y CI remoto

- **Commit certificado (`main`):** [`42583672c7a7734feef2b351518f4396ca32cf48`](https://github.com/lachenmann/tratado-integracion-lean/commit/42583672c7a7734feef2b351518f4396ca32cf48) (`TINT-LEAN-0003: nucleo Cauchy-Darboux del Capitulo 2 (8 nodos)`).
- **GitHub Actions (`Lean CI`):** [`run 47036592598`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47036592598) — **`PASS`** (`2m3s`, build + `Audit.lean` 89 declaraciones + escaneo estático `0` violaciones + `git diff --exit-code` en pines).
- **Estado de publicación:** `proof-review` (sin etiqueta ni release hasta cotejo semántico independiente y autorización autoral).
