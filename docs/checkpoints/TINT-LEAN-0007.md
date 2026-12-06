---
title: "Checkpoint TINT-LEAN-0007 — Capítulo 6 Fase 1 (§§6.2–6.4, 14/23 nodos — proof-review v0.1.0)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0007"
version: "0.1.0"
status: "proof-review"
date: "2026-12-06"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C06 v1.0.0 (closed, Fase 1 §§6.2–6.4)"
---

# `TINT-LEAN-0007` — Capítulo 6 (`proof-review v0.1.0` — Fase 1 §§6.2–6.4, `14/23` nodos)

## 1. Alcance y estado

- **Estado:** **`proof-review` (`v0.1.0`)** — Fase 1 (`TINT-LEAN-0007-A`, §§6.2–6.4, `14/23` nodos del Capítulo 6) compilada con `0` errores, `0` warnings y `0` violaciones estáticas; pendiente Fase 2 (`TINT-LEAN-0007-B`, §§6.5–6.7, `+9/23` nodos) y posterior cotejo semántico independiente.
- **Base previa cerrada:** Capítulos 1–5 completos (`TINT-LEAN-0001`–`0006`: `112/112` nodos, `412` declaraciones en `pass`, releases `v0.1.0`–`v0.6.0`).
- **Aporte de Fase 1 (`TINT-LEAN-0007-A`, §§6.2–6.4 — `14/23` nodos, `47` declaraciones nuevas → `126` nodos y `459` declaraciones auditadas):**
  1. `TratadoIntegracion/Chapter6/MeasurableFunctions.lean` (§6.2, `5` nodos, `23` declaraciones, `choice-use: none`)
  2. `TratadoIntegracion/Chapter6/LebesgueIntegralNN.lean` (§6.3, `5` nodos, `15` declaraciones, `choice-use: none`)
  3. `TratadoIntegracion/Chapter6/MonotoneFatou.lean` (§6.4, `4` nodos, `9` declaraciones: `3` `none` + `1` `AC_omega`)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal` ni `EReal`; toda la teoría de funciones medibles, funciones simples no negativas, integral de Etapas 1–2, convergencia monótona (Beppo Levi 1906) y lema de Fatou (1906) se construye íntegramente sobre `Chapter1`–`Chapter5`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`) en Fase 1 (`14/23` nodos):**
  - **`13` nodos con `set-theoretic-choice: none`:** todos los nodos de §§6.2–6.3 (`TINT-DEF-00023`, `TINT-PRO-00029`, `TINT-PRO-00030`, `TINT-DEF-00024`, `TINT-THM-00028`, `TINT-DEF-00025`, `TINT-PRO-00031`, `TINT-DEF-00026`, `TINT-DEF-00027`, `TINT-PRO-00032`) más `TINT-THM-00029`, `TINT-COR-00007` y `TINT-THM-00030` en §6.4.
  - **`1` nodo con `set-theoretic-choice: AC_omega`:** `TINT-CEX-00014` (§6.4.4, heredado de `λ₁` de `Chapter5/LebesgueMeasure.lean`).
  - **`0` nodos con `set-theoretic-choice: AC`.**

## 2. Mapa 1-a-1 de nodos de Fase 1 (`14/23` nodos — `proof-review`)

| `result-id` | Localizador `TINT-C06` | Módulo Lean | Declaraciones auditadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-DEF-00023` | §6.2.1 | `Chapter6/MeasurableFunctions.lean` | `TINT_DEF_00023_traceSigma`, `_ExtMeasurable`, `_NNMeasurable`, `_RealMeasurable`, `_BorelMeasurable`, `_BorelMeasurableR`, `_LebesgueMeasurable`, `_LebesgueMeasurableR` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00029` | §6.2.2 | `Chapter6/MeasurableFunctions.lean` | `TINT_PRO_00029_ray_equivalences`, `_borel_characterization`, `_continuous_borel_measurable`, `_comp_borel_measurable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00030` | §6.2.3 | `Chapter6/MeasurableFunctions.lean` | `TINT_PRO_00030_algebra`, `_countable_limits` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00024` | §6.2.4 | `Chapter6/MeasurableFunctions.lean` | `TINT_DEF_00024_indicator`, `_nnIndicator`, `_SimpleNNFun`, `_SimpleNNFun.canonical_repr`, `_SimpleNNFun.ofFinsetSum` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00028` | §6.2.5 | `Chapter6/MeasurableFunctions.lean` | `TINT_THM_00028_dyadicLevel`, `_dyadicTop`, `_dyadicApprox`, `_simple_approximation` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00025` | §6.3.1 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_DEF_00025_simpleIntegral`, `_simpleIntegralOn` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00031` | §6.3.2 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_PRO_00031_repr_independent`, `_simpleIntegralOn_eq`, `_linearity_and_mono`, `_inducedMeasure`, `_inducedMeasure_spec` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00026` | §6.3.3 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_DEF_00026_nnIntegral`, `_nnIntegralOn` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00027` | §6.3.4 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_DEF_00027_AlmostEverywhere` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00032` | §6.3.5 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_PRO_00032_consistent_simple`, `_mono_homog_null`, `_markov`, `_zero_and_finite_ae`, `_ae_invariance` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00029` | §6.4.1 | `Chapter6/MonotoneFatou.lean` | `TINT_THM_00029_monotone_convergence` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00007` | §6.4.2 | `Chapter6/MonotoneFatou.lean` | `TINT_COR_00007_add_and_linear`, `_beppo_levi_series`, `_inducedMeasure` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00030` | §6.4.3 | `Chapter6/MonotoneFatou.lean` | `TINT_THM_00030_fatou` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00014` | §6.4.4 | `Chapter6/MonotoneFatou.lean` | `TINT_CEX_00014_spike`, `_sliding`, `_tail`, `_strict_fatou_and_decreasing_failure` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |

## 3. Evidencia de compilación, auditoría y escaneo estático (Fase 1)

```text
✔ [2239/2240] Built TratadoIntegracion (18s)
Build completed successfully (2240 jobs).
TOTAL=459 (452 con axiomas + 7 sin axiomas) BAD=0 SORRY_AX=0
STATIC_VIOLATIONS=0 (28 archivos .lean)
PIN_DIFF_EXIT=0
```

## 4. Hashes SHA-256 de fuentes (Fase 1)

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `4f91540ca62f2bb6dec1f5d22cdb7fe18fbb19fe28a4999fd08850e6d5c04f4b` |
| `TratadoIntegracion/Audit.lean` | `bb4c31a7d3bc61560fedaef8bd498604f4915747b244561246f3d1fa73f42c76` |
| `TratadoIntegracion/Chapter6/MeasurableFunctions.lean` | `dcd83c114d73a6236002406ae63e4b09664af79944f494c2e66413d3ac196d58` |
| `TratadoIntegracion/Chapter6/LebesgueIntegralNN.lean` | `bfe5341a9516fe382296d74d49d562e27852400f1f35ba3b6e2055d469a4fa49` |
| `TratadoIntegracion/Chapter6/MonotoneFatou.lean` | `a578a3989eb80a461495eb8faf0ccba94933412b26101acc3b6b7ce5808908f7` |
