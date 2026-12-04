---
title: "Checkpoint TINT-LEAN-0006 — Capítulo 5 §§5.2–5.4 (16/24 nodos — Fase 1)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0006"
version: "0.1.0"
status: "proof-review"
date: "2026-12-04"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C05 v1.0.0 (closed, Fase 1 §§5.2–5.4)"
---

# `TINT-LEAN-0006` — Capítulo 5 (`16/24` nodos — Fase 1 `proof-review`)

## 1. Alcance y estado

- **Estado:** `proof-review` (`v0.1.0`, pendiente de Fase 2 §§5.5–5.7 y de cotejo semántico línea a línea independiente; sin release todavía; última release pública: [`v0.5.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.5.0)).
- **Base previa cerrada:** Parte I completa (`TINT-LEAN-0001`–`0005`, Capítulos 1–4: `88/88` nodos, `289` declaraciones en `pass`, releases `v0.1.0`–`v0.5.0`).
- **Aporte de Fase 1 (`TINT-LEAN-0006-A`, §§5.2–5.4 — `16/24` nodos, `92` declaraciones nuevas → `104/112` nodos acumulados, `381` declaraciones totales):**
  1. `TratadoIntegracion/Chapter5/ExtendedReals.lean` (§5.2, 5 nodos, 41 declaraciones, `choice-use: none`)
  2. `TratadoIntegracion/Chapter5/SigmaAlgebrasBorel.lean` (§5.3, 6 nodos, 32 declaraciones, `choice-use: none`)
  3. `TratadoIntegracion/Chapter5/Caratheodory.lean` (§5.4, 5 nodos, 19 declaraciones, `choice-use: none`)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal` ni `EReal`; `ExtReal` y `NNExtReal` construidos desde cero sobre `ℝ`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`):** los **16/16 nodos** de la Fase 1 (§§5.2–5.4) tienen **`set-theoretic-choice: none`**.

## 2. Mapa 1-a-1 de nodos certificados en Fase 1 (`16/24` nodos de C05)

| `result-id` | Localizador `TINT-C05` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-DEF-00015` | §5.2.1 | `Chapter5/ExtendedReals.lean` | `TINT_DEF_00015_ExtReal`, `_AddDefined`, `_addPartial`, `_addPartial_isSome_iff`, `_MulPartialDefined`, `_mulPartial`, `_NNExtReal` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CNV-00002` | §5.2.2 | `Chapter5/ExtendedReals.lean` | `TINT_CNV_00002_mulMeasure`, `_zero_mul_posInf`, `_posInf_mul_zero`, `_zero_mul_negInf`, `_negInf_mul_zero` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00023` | §5.2.3 | `Chapter5/ExtendedReals.lean` | `TINT_PRO_00023_extSup`, `_extInf`, `_isLUB_extSup`, `_isGLB_extInf`, `_extSup_empty`, `_extInf_empty`, `_nnSup`, `_nnInf`, `_nnSup_add_const`, `_arithmetic_laws`, `_monotone_limit` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00016` | §5.2.4 | `Chapter5/ExtendedReals.lean` | `TINT_DEF_00016_partialSum`, `_extSeries`, `_partialSum_mono`, `_partialSum_le_extSeries`, `_term_le_extSeries`, `_extSeries_zero` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00022` | §5.2.5 | `Chapter5/ExtendedReals.lean` | `TINT_THM_00022_extSeries_eq_sSup_finset`, `_mono`, `_add`, `_mul_const`, `_rearrangement`, `_triNum`, `_triNum_eq_sum_naturals`, `_cantorPair`, `_cantorPair_bijective`, `_cantorEquiv`, `_finset_sum_extSeries`, `_discrete_tonelli` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00017` | §5.3.1 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_DEF_00017_SetAlgebra`, `_SigmaAlgebra`, `_MeasurableSpace`, `_generateSigmaAlgebra` | `none` | `[]` / `[propext]` |
| `TINT-PRO-00024` | §5.3.2 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_PRO_00024_stability`, `_generate_minimal` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00018` | §5.3.3 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_DEF_00018_IsOpenN`, `_IsClosedN`, `_IsBoundedN`, `_IsCompactN`, `_openBox`, `_closedBox`, `_halfOpenBox`, `_openBoxes`, `_closedBoxes`, `_halfOpenBoxes` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00023` | §5.3.4 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_THM_00023_open_basic`, `_compact_basic`, `_heine_borel_box`, `_heine_borel` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00019` | §5.3.5 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_DEF_00019_borelSigma`, `_borelSigmaR`, `_IsGDelta`, `_IsFSigma`, `_open_mem_borel`, `_closed_mem_borel`, `_gDelta_mem_borel`, `_fSigma_mem_borel` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00025` | §5.3.6 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_PRO_00025_ratOpenBoxes`, `_open_eq_countable_union_ratBoxes`, `_borel_generators_Rn`, `_borel_generators_R` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00020` | §5.4.1 | `Chapter5/Caratheodory.lean` | `TINT_DEF_00020_powersetSigma`, `_Measure`, `_IsFinite`, `_IsSigmaFinite`, `_IsComplete` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00026` | §5.4.2 | `Chapter5/Caratheodory.lean` | `TINT_PRO_00026_fin_additivity`, `_union_disjoint`, `_mono_and_sdiff`, `_countable_subadditivity`, `_continuity_from_below`, `_continuity_from_above` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00013` | §5.4.3 | `Chapter5/Caratheodory.lean` | `TINT_CEX_00013_countingVal`, `_countingMeasure`, `_continuity_from_above_fails` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00021` | §5.4.4 | `Chapter5/Caratheodory.lean` | `TINT_DEF_00021_OuterMeasure`, `_CaratheodoryMeasurable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00024` | §5.4.5 | `Chapter5/Caratheodory.lean` | `TINT_THM_00024_caratheodorySigma`, `_caratheodoryMeasure`, `_caratheodory` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Evidencia de compilación, auditoría y escaneo estático (Fase 1)

```text
✔ [2230/2235] Built TratadoIntegracion.Chapter5.ExtendedReals (18s)
✔ [2231/2235] Built TratadoIntegracion.Chapter5.SigmaAlgebrasBorel (21s)
✔ [2232/2235] Built TratadoIntegracion.Chapter5.Caratheodory (17s)
ℹ [2233/2235] Built TratadoIntegracion.Audit (16s)
✔ [2234/2235] Built TratadoIntegracion (16s)
Build completed successfully (2235 jobs).
TOTAL=381 BAD=0 SORRY_AX=0
Static scan checked 23 files: 0 violations.
PIN_DIFF_EXIT=0
```

## 4. Hashes SHA-256 de fuentes nuevas/modificadas (Fase 1)

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `47ea87ec5c2657f8c2d0fb75f7c5ac6b7c66ee8a6c331658f58b1357cd70ab56` |
| `TratadoIntegracion/Audit.lean` | `11d1a752ff625081daef30917dd698e5a61ece6c02a200c94641cf61661af02d` |
| `TratadoIntegracion/Chapter5/ExtendedReals.lean` | `244829a1861b34a22ed75d686ff9905f4b93cfdd971b669b8a53c7fb4b9cffad` |
| `TratadoIntegracion/Chapter5/SigmaAlgebrasBorel.lean` | `298804548e21b4dcbaabedbc8a9c8baf8102c982cc5958d72c0cbe0233c8b347` |
| `TratadoIntegracion/Chapter5/Caratheodory.lean` | `76a3331fd16cc7b87a798f71ae50912f79382e0774c2eb2079cbef8217e547b6` |
