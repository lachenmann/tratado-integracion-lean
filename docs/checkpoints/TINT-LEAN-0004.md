---
title: "Checkpoint TINT-LEAN-0004 — Capítulo 3 §§3.2–3.3 (Oscilación, medida nula, Lebesgue–Vitali y Cantor, 10/24 nodos)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0004"
version: "0.1.0"
status: "proof-review"
date: "2026-12-03"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C03 v1.0.0 (closed, §§3.2–3.3)"
---

# `TINT-LEAN-0004` — Capítulo 3 §§3.2–3.3 (`10/24` nodos)

## 1. Alcance y estado

- **Estado:** `proof-review` (pendiente de cotejo semántico línea a línea independiente y autorización autoral de cierre / release; última release estable: [`v0.2.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.2.0)).
- **Base previa:**
  - `TINT-LEAN-0001` (`v0.1.0`) + `TINT-LEAN-0002` (`closed v1.0.0`, release `v0.2.0`): Capítulo 1 completo (`23/23` nodos, `55` declaraciones).
  - `TINT-LEAN-0003` (`proof-review`, commit `5be3f401068fe6f50a12aa10f4b9123b6abd098b`, CI run `47247584032` PASS): Capítulo 2 completo (`24/24` nodos, `75` declaraciones).
- **Aporte de `TINT-LEAN-0004` (arranque del Capítulo 3, §§3.2–3.3):** certificación de **10/24 nodos** de `TINT-C03 v1.0.0` en dos módulos nuevos (`35` declaraciones nuevas; **57 nodos / 165 declaraciones acumuladas** en el repositorio):
  1. `TratadoIntegracion/Chapter3/OscillationMeasureZero.lean` (§3.2, 6 nodos, 24 declaraciones)
  2. `TratadoIntegracion/Chapter3/LebesgueVitaliCantor.lean` (§3.3, 4 nodos, 11 declaraciones)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral` o `MeasureTheory.Integral` (las series de longitudes para la medida nula elemental se formulan íntegramente con `Summable` y `tsum` reales sobre `ℝ`, sin `ENNReal` ni medida de Lebesgue de Mathlib); `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`):** se preserva la separación estricta entre `set-theoretic-choice` (`choice-use` del tratado objeto) y `lean-meta-axioms`:
  - **`set-theoretic-choice: AC_omega` (3 nodos):** `TINT-LEM-00005` (unión numerable de conjuntos de medida nula elemental), `TINT-THM-00013` (dirección `→` de Lebesgue–Vitali vía `TINT-LEM-00005`) y `TINT-COR-00004` (heredado de `TINT-THM-00013`).
  - **`set-theoretic-choice: none` (7 nodos):** `TINT-DEF-00006`, `TINT-PRO-00013`, `TINT-DEF-00007`, `TINT-PRO-00014`, `TINT-CEX-00007`, `TINT-EXA-00003` y `TINT-PRO-00015` (incluyendo la no numerabilidad de Cantor por recursión determinista y la integrabilidad directa de `1_C` por Darboux sin invocar `TINT-THM-00013`).

## 2. Mapa 1-a-1 de nodos certificados en `TINT-LEAN-0004` (`10/24` nodos de C03)

| `result-id` | Localizador `TINT-C03` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-DEF-00006` | §3.2.1 | `Chapter3/OscillationMeasureZero.lean` | `TINT_DEF_00006_setOsc`, `_pointOsc`, `_discontSet`, `_oscGeSet` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00013` | §3.2.2 | `Chapter3/OscillationMeasureZero.lean` | `TINT_PRO_00013_setOsc_eq_sSup_abs_diff`, `_setOsc_mono`, `_continuousWithinAt_iff_pointOsc_zero`, `_oscGeSet_isClosed_isCompact`, `_discontSet_eq_iUnion` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00007` | §3.2.3 | `Chapter3/OscillationMeasureZero.lean` | `TINT_DEF_00007_HasContentZero`, `_HasElementalMeasureZero` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00014` | §3.2.4 | `Chapter3/OscillationMeasureZero.lean` | `TINT_PRO_00014_subset_mono`, `_finite_contentZero`, `_contentZero_imp_measureZero`, `_countable_measureZero`, `_rat_measureZero`, `_union_contentZero`, `_finset_biUnion_contentZero`, `_compact_measureZero_iff_contentZero`, `_interval_cover_length_gt`, `_interval_not_measureZero` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00007` | §3.2.5 | `Chapter3/OscillationMeasureZero.lean` | `TINT_CEX_00007_rat_unit_cover_length_ge`, `_rat_unit_measureZero_not_contentZero` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00005` | §3.2.6 | `Chapter3/OscillationMeasureZero.lean` | `TINT_LEM_00005_countable_iUnion_measureZero` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00013` | §3.3.1 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_THM_00013_lebesgue_vitali` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00004` | §3.3.2 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_COR_00004_comp_continuous`, `_div` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-EXA-00003` | §3.3.3 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_EXA_00003_cantorStage`, `_cantorSet` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00015` | §3.3.4 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_PRO_00015_cantorLeft`, `_cantor_structure`, `_cantor_contentZero`, `_cantor_uncountable`, `_cantorIndicator`, `_cantorIndicator_properties` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Notas de diseño y fidelidad semántica

1. **Medida nula elemental pura sobre `ℝ` (`OscillationMeasureZero.lean`):** `TINT_DEF_00007_HasElementalMeasureZero` usa directamente familias `(a b : ℕ → ℝ)` con `a j < b j`, `Summable (fun j => b j - a j)` y `∑' j, (b j - a j) < ε`; en `TINT-LEM-00005` el reordenamiento diagonal emplea `Nat.pair` / `Nat.unpair` con cota finita por cajas `Finset.range (K + 1) ×ˢ Finset.range (J + 1)` y `summable_of_sum_range_le`.
2. **Suficiencia de Lebesgue–Vitali (`TINT-THM-00013`):** construye directamente la partición `P` en `TINT_DEF_00003_Partition hab` reuniendo `{a, b}` y los extremos en `[a, b]` del cubrimiento abierto finito `U` de `D_η` y del subcubrimiento finito de `F = [a, b] \ U`, clasificando cada subintervalo por su punto medio y acotando las anchuras en cada `(u_j, v_j)` mediante telescopía (`sum_widths_contained_in`).
3. **Conjunto ternario de Cantor sin `AC_omega` (`TINT-EXA-00003`, `TINT-PRO-00015`):** `TINT_EXA_00003_cantorStage` reproduce exactamente la recursión afín `C_{n+1} = (C_n / 3) ∪ ((2 + C_n) / 3)`; la no numerabilidad se demuestra por recursión determinista `cantorAvoidLeft` de intervalos cerrados encajados y `sSup`; la integrabilidad de `1_C` con `∫_0^1 1_C = 0` se prueba directamente por el criterio de Darboux sin invocar `TINT-THM-00013`.

## 4. Evidencia de compilación, auditoría y escaneo estático

### 4.1. `lake build`

```text
✔ [1716/1716] Built TratadoIntegracion.Chapter3.OscillationMeasureZero (19s)
✔ [2216/2219] Built TratadoIntegracion.Chapter3.LebesgueVitaliCantor (21s)
ℹ [2217/2219] Built TratadoIntegracion.Audit (16s)
✔ [2218/2219] Built TratadoIntegracion (16s)
Build completed successfully (2219 jobs).
```

### 4.2. Auditoría de axiomas, escaneo estático y pines

```text
TOTAL=165 BAD=0 SORRY_AX=0
Static scan checked 13 files: 0 violations.
PIN_DIFF_EXIT=0
```

Todas las **165 declaraciones** (55 del Capítulo 1 + 75 del Capítulo 2 + 35 del Capítulo 3 §§3.2–3.3) dependen exclusivamente de `[propext, Classical.choice, Quot.sound]`, con `0` apariciones de `sorryAx` ni axiomas locales.

## 5. Hashes SHA-256 de fuentes Lean

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `102f23f8562c6f52e3467c8f7ec203d1d204ac77094269af072ee61a3ba83c10` |
| `TratadoIntegracion/Audit.lean` | `a286bcf8db6aa795e5d3facb17b2b8c3ea64e7cb4541264df33e012486dd0752` |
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
| `TratadoIntegracion/Chapter3/OscillationMeasureZero.lean` | `90e40a30cb6dbc4848d98711e8cf616a009f62bc3a920a0eb3cff07cae3fc1c6` |
| `TratadoIntegracion/Chapter3/LebesgueVitaliCantor.lean` | `f6c000222d9fe3127c99f30cea18a9dadd40b7e93389c6664cf1aa06689e78aa` |

## 6. Commit y CI remoto

- **Commit certificado (`main`, código + auditoría):** [`b9f327e22fea552188767dab484ce4740ae377dc`](https://github.com/lachenmann/tratado-integracion-lean/commit/b9f327e22fea552188767dab484ce4740ae377dc) (`TINT-LEAN-0004: Capitulo 3 §§3.2-3.3 (oscilacion, medida nula, Lebesgue-Vitali y Cantor, 10/24 nodos)`, integrado vía `merge --ff-only` desde `wip/tint-lean-0004`).
- **Flujo `Lean CI`:** [Run `47250125491` — **PASS**](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47250125491) (`conclusion: success`, `0` errores, `0` warnings, `0` violaciones estáticas, `0` `sorryAx`).
- **Release:** sin nueva etiqueta ni release todavía (`status: proof-review`, pendiente de cotejo semántico línea a línea independiente y autorización autoral; última release estable: `v0.2.0`).
