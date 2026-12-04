---
title: "Checkpoint TINT-LEAN-0003 — Certificación completa del Capítulo 2 (24/24 nodos)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0003"
version: "1.0.0"
status: "closed"
date: "2026-12-04"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.3.0"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C02 v1.0.0 (closed)"
---

# `TINT-LEAN-0003` — Certificación completa del Capítulo 2 (`24/24` nodos)

## 1. Alcance y estado

- **Estado:** `closed` (`v1.0.0`, cierre formal autorizado por el autor del tratado tras cotejo semántico línea a línea independiente **PASS — 0 bloqueantes**; release pública [`v0.3.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.3.0)).
- **Base previa cerrada:** `TINT-LEAN-0001` (`v0.1.0`) + `TINT-LEAN-0002` (`closed v1.0.0`, release [`v0.2.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.2.0)): Capítulo 1 completo (`23/23` nodos, `55` declaraciones).
- **Aporte completo de `TINT-LEAN-0003`:** certificación íntegra de los **24/24 nodos** de `TINT-C02 v1.0.0` (§§2.2–2.6) en seis módulos (`75` declaraciones en C02; **47 nodos / 130 declaraciones acumuladas** en el repositorio):
  1. `TratadoIntegracion/Chapter2/Partitions.lean` (§2.2, 3 nodos, 23 declaraciones)
  2. `TratadoIntegracion/Chapter2/Darboux.lean` (§§2.3.1–2.3.5, 5 nodos, 15 declaraciones)
  3. `TratadoIntegracion/Chapter2/RiemannEquiv.lean` (§§2.3.6–2.3.7, 2 nodos, 3 declaraciones)
  4. `TratadoIntegracion/Chapter2/AlgebraProperties.lean` (§2.4, 5 nodos, 18 declaraciones)
  5. `TratadoIntegracion/Chapter2/Pathologies.lean` (§2.5, 5 nodos, 11 declaraciones)
  6. `TratadoIntegracion/Chapter2/FTC.lean` (§2.6, 4 nodos, 5 declaraciones)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral` o `MeasureTheory.Integral`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines de toolchain y Mathlib inalterados (`PIN_DIFF_EXIT=0`).

## 2. Mapa 1-a-1 de nodos certificados en `TINT-LEAN-0003` (`24/24` nodos)

| `result-id` | Localizador `TINT-C02` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-DEF-00003` | §2.2.1 | `Chapter2/Partitions.lean` | `TINT_DEF_00003_Partition`, `_Tag`, `_leftTag`, `_riemannSum` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00003` | §2.2.2 | `Chapter2/Partitions.lean` | `TINT_LEM_00003_sum_widths`, `_equidistant`, `_equidistant_mesh`, `_exists_equidistant_mesh_lt`, `_commonRefinement`, `_coverIdx`, `_coverIdx_spec`, `_coverIdx_unique`, `_mesh_le_of_refines`, `_sum_regroup`, `_commonRefinement_unique`, `_insertNode`, `_restrictLeft`, `_restrictRight`, `_sum_split_at_node` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00005` | §2.2.3 | `Chapter2/Partitions.lean` | `TINT_THM_00005_cauchy_exists_unique`, `_cauchyIntegral`, `_cauchyIntegral_spec`, `_cauchyAreaFamily` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00004` | §2.3.1 | `Chapter2/Darboux.lean` | `TINT_DEF_00004_subInf`, `_subSup`, `_lowerSum`, `_upperSum` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00009` | §2.3.2 | `Chapter2/Darboux.lean` | `TINT_PRO_00009_darboux_bounds`, `_refinement_mono`, `_lower_le_upper` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00005` | §2.3.3 | `Chapter2/Darboux.lean` | `TINT_DEF_00005_lowerIntegral`, `_upperIntegral`, `_lower_le_upper`, `_DarbouxIntegrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-NOT-00002` | §2.3.4 | `Chapter2/Darboux.lean` | `TINT_NOT_00002_RiemannSet`, `_integral`, `_integral_eq_upper` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00006` | §2.3.5 | `Chapter2/Darboux.lean` | `TINT_THM_00006_darboux_criterion` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00004` | §2.3.6 | `Chapter2/RiemannEquiv.lean` | `TINT_LEM_00004_tag_approx`, `_small_mesh_stability` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00007` | §2.3.7 | `Chapter2/RiemannEquiv.lean` | `TINT_THM_00007_darboux_iff_riemann` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00008` | §2.4.1 | `Chapter2/AlgebraProperties.lean` | `TINT_THM_00008_continuous_integrable`, `_monotone_integrable`, `_antitone_integrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00010` | §2.4.2 | `Chapter2/AlgebraProperties.lean` | `TINT_PRO_00010_add`, `_smul`, `_mono`, `_bounds`, `_abs`, `_mul`, `_finite_mod` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00011` | §2.4.3 | `Chapter2/AlgebraProperties.lean` | `TINT_PRO_00011_interval_additivity`, `_subinterval` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CNV-00001` | §2.4.4 | `Chapter2/AlgebraProperties.lean` | `TINT_CNV_00001_orientedIntegral`, `_self`, `_of_lt`, `_swap` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00003` | §2.4.5 | `Chapter2/AlgebraProperties.lean` | `TINT_COR_00003_oriented_add`, `_riemannAreaFamily` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00004` | §2.5.1 | `Chapter2/Pathologies.lean` | `TINT_CEX_00004_dirichlet_not_integrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00005` | §2.5.2 | `Chapter2/Pathologies.lean` | `TINT_CEX_00005_invSqrt`, `_unbounded_not_integrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-EXA-00002` | §2.5.3 | `Chapter2/Pathologies.lean` | `TINT_EXA_00002_thomae`, `_thomae_rat`, `_thomae_zero`, `_thomae_irr`, `_den_minimal` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00012` | §2.5.4 | `Chapter2/Pathologies.lean` | `TINT_PRO_00012_thomae_properties` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00006` | §2.5.5 | `Chapter2/Pathologies.lean` | `TINT_CEX_00006_stepFun`, `_comp_not_integrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00009` | §2.6.1 | `Chapter2/FTC.lean` | `TINT_THM_00009_ftc1`, `_ftc1_continuous` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00010` | §2.6.2 | `Chapter2/FTC.lean` | `TINT_THM_00010_ftc2` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00011` | §2.6.3 | `Chapter2/FTC.lean` | `TINT_THM_00011_integration_by_parts` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00012` | §2.6.4 | `Chapter2/FTC.lean` | `TINT_THM_00012_change_of_variables` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Notas de diseño y fidelidad semántica

1. **`TINT-LEM-00004` (`RiemannEquiv.lean`):** certifica la cota canónica exacta `2 * K * (Q.n - 1) * δ` (con inyección explícita de subintervalos cortados en los `Q.n - 1` nodos interiores de `Q`).
2. **`TINT-EXA-00002` y `TINT-PRO-00012` (`Pathologies.lean`):** `TINT_EXA_00002_thomae` coincide punto a punto con el Ejemplo 2.5.3 (`T(0) = 1`, `T(p/q) = 1/q` con minimalidad del denominador certificada en `TINT_EXA_00002_den_minimal`, y `T(w) = 0` en irracionales), asegurando `g ∘ T = D` en todo `[0, 1]` para `TINT-CEX-00006`.
3. **`TINT-THM-00011` y `TINT-THM-00012` (`FTC.lean`):** formalizan las hipótesis generales exactas del tratado (`u, v` y `φ` continuas en el cerrado y derivables en el abierto con derivadas en `ℛ`, sin restringir a `C^1`, y regla de la cadena `HasDerivWithinAt.comp` válida incluso si `φ(t)` toca los extremos `a` o `b`).

## 4. Evidencia de compilación, auditoría y escaneo estático

### 4.1. `lake build`

```text
✔ [2204/2209] Built TratadoIntegracion.Chapter2.Partitions (44s)
✔ [2205/2209] Built TratadoIntegracion.Chapter2.Darboux (16s)
✔ [2206/2209] Built TratadoIntegracion.Chapter2.RiemannEquiv (21s)
✔ [2207/2209] Built TratadoIntegracion.Chapter2.AlgebraProperties (18s)
✔ [2208/2209] Built TratadoIntegracion.Chapter2.FTC (22s)
✔ [2214/2217] Built TratadoIntegracion.Chapter2.Pathologies (22s)
ℹ [2215/2217] Built TratadoIntegracion.Audit (16s)
✔ [2216/2217] Built TratadoIntegracion (16s)
Build completed successfully (2217 jobs).
```

### 4.2. Auditoría de axiomas, escaneo estático y pines

```text
TOTAL=130 BAD=0 SORRY_AX=0
Static scan checked 12 files: 0 violations.
PIN_DIFF_EXIT=0
```

Todas las **130 declaraciones** (55 del Capítulo 1 + 75 del Capítulo 2) dependen exclusivamente de `[propext, Classical.choice, Quot.sound]`, con `0` apariciones de `sorryAx` ni axiomas locales.

## 5. Hashes SHA-256 de fuentes Lean

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `8b46ae25c35509139ad6da5725f0ebda28f42568c96b88891bf0ab09f67211f9` |
| `TratadoIntegracion/Audit.lean` | `e91067d2b042d93d4735c78279a4492666a2f687d55e1257e93deca9ade4836a` |
| `TratadoIntegracion/Chapter1/PowerSums.lean` | `0c8663c40b7c59506a7c7b7d1263190e4301a8d311d77a31d2b8f88af91665e1` |
| `TratadoIntegracion/Chapter1/Exhaustion.lean` | `10c112b6c22dbf6fe552eacdc563ea9debd165922a8b5c5e94fdd0e933b676b5` |
| `TratadoIntegracion/Chapter1/Archimedes.lean` | `e768793ab8a8750c0ea012d87faa9da1c8c221c0e3d1dfc91ca34e19a395505f` |
| `TratadoIntegracion/Chapter1/Fermat.lean` | `47d1c7f6eabfe1d19352cbe45fd22388b9c8cf72d03949d0664147140e1bcb36` |
| `TratadoIntegracion/Chapter1/BarrowDirichlet.lean` | `826d3ce1c58c9fbf442501043f78bdbfca8d43116de8d84c400df251bf5cc517` |
| `TratadoIntegracion/Chapter2/Partitions.lean` | `39af47e1f0193d309595076bf8cce07668dd18ac8f7c84fcb2ea27242b27931c` |
| `TratadoIntegracion/Chapter2/Darboux.lean` | `d99853fa8e409cf850280b611c9969cc7c1c8f17d4cd56a6b9cd6bed0aaac334` |
| `TratadoIntegracion/Chapter2/RiemannEquiv.lean` | `71a690e09cf941c8d346edcb6dc9bee2722fd78f281f173ba56546c3c47e328e` |
| `TratadoIntegracion/Chapter2/AlgebraProperties.lean` | `d69ca059d17b23ad86d6362803422a8a6a10bd2be41b968ac6fb197f3ce0b17d` |
| `TratadoIntegracion/Chapter2/Pathologies.lean` | `dfd9cf8f0ca872c4ccf3a64e8eb1c31c2bbf310ac60ff2103c6798496ec21705` |
| `TratadoIntegracion/Chapter2/FTC.lean` | `8d1deedd2ae4127641b1c6ac235dfb7ee654a852d5c3eb888bfb6d0bbf70e61f` |

## 6. Commit, CI remoto y release

- **Commit certificado de código y auditoría (`main`):** [`5be3f401068fe6f50a12aa10f4b9123b6abd098b`](https://github.com/lachenmann/tratado-integracion-lean/commit/5be3f401068fe6f50a12aa10f4b9123b6abd098b) (`TINT-LEAN-0003: certificacion completa del Capitulo 2 (24/24 nodos)`, [Lean CI Run `47247584032` — **PASS**](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47247584032)).
- **Commit etiquetado para `v0.3.0` (`main`):** [`6a3e9ac6e51286914181cbd8881d009edfe17208`](https://github.com/lachenmann/tratado-integracion-lean/commit/6a3e9ac6e51286914181cbd8881d009edfe17208) (`docs(TINT-LEAN-0003): registrar commit certificado y CI PASS`, [Lean CI Run `47248117972` — **PASS**](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47248117972), `0` errores, `0` warnings, `0` violaciones estáticas, `0` `sorryAx`).
- **Release pública:** [`v0.3.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.3.0) (Capítulos 1 y 2 completos: `47/47` nodos, `130` declaraciones acumuladas).

## 7. Cotejo semántico línea a línea (PASS)

El revisor independiente completó el cotejo semántico línea a línea de los seis módulos del Capítulo 2 (`Partitions.lean`, `Darboux.lean`, `RiemannEquiv.lean`, `AlgebraProperties.lean`, `Pathologies.lean` y `FTC.lean`) frente a los 24 nodos cerrados de `TINT-C02 v1.0.0`, con dictamen **PASS (0 bloqueantes — Capítulo 2 100 % certificado: `24/24` nodos)** y las cuatro notas transparentes de alcance siguientes:

1. **Modelado extensional de particiones (`Partitions.lean`):** `TINT_DEF_00003_Partition` representa cada partición mediante su conjunto finito de nodos `nodes : Finset ℝ` con los extremos `a, b ∈ nodes` y recupera la tupla estrictamente creciente vía `Finset.orderEmbOfFin`, lo que identifica automáticamente particiones con idénticos nodos y dota de unicidad extensional al refinamiento común (`TINT_LEM_00003_commonRefinement_unique`).
2. **Elección finita y cota en `RiemannEquiv.lean`:** el uso de `choose` en `TINT_LEM_00004_tag_approx` actúa sobre el tipo finito `Fin P.n` (elección finita, equivalente a inducción finita en ZF sin axioma de elección); además se omite la hipótesis redundante `0 ≤ K` porque se deduce automáticamente de `∀ x ∈ Set.Icc a b, |f x| ≤ K` con `a < b`.
3. **Uso acíclico de la equivalencia de Riemann y modificación finita (`AlgebraProperties.lean`):** `_add`, `_smul` y `_finite_mod` aprovechan de forma acíclica `TINT_THM_00007_darboux_iff_riemann` (ya demostrado en `RiemannEquiv.lean`, §2.3.7, antes de §2.4.2), y `_finite_mod` se enuncia para un `E : Finset ℝ` arbitrario (estrictamente más general que restringirlo a `E ⊆ [a, b]`).
4. **Equivalencia de denominadores en Thomae (`Pathologies.lean`):** la definición de `TINT_EXA_00002_thomae` emplea el denominador reducido `q.den` de `ℚ` en Mathlib, cuya equivalencia exacta con la definición por principio de buen orden del Ejemplo 2.5.3 queda certificada explícitamente por el lema `TINT_EXA_00002_den_minimal`.
