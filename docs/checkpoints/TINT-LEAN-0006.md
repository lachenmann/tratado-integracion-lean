---
title: "Checkpoint TINT-LEAN-0006 — Capítulo 5 completo (24/24 nodos — closed v1.0.0)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0006"
version: "1.0.0"
status: "closed"
date: "2026-12-04"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C05 v1.0.0 (closed, completo §§5.2–5.7)"
release-tag: "v0.6.0"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.6.0"
---

# `TINT-LEAN-0006` — Capítulo 5 completo (`24/24` nodos — `closed v1.0.0` / `v0.6.0`)

## 1. Alcance y estado

- **Estado:** **`closed` (`v1.0.0`)** — cotejo semántico línea a línea independiente **PASS (0 bloqueantes)** y cierre formal autorizado por el autor del tratado (A. Peña). Release pública asociada: [`v0.6.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.6.0).
- **Base previa cerrada:** Parte I completa (`TINT-LEAN-0001`–`0005`, Capítulos 1–4: `88/88` nodos, `289` declaraciones en `pass`, releases `v0.1.0`–`v0.5.0`).
- **Aporte total del Capítulo 5 (`TINT-LEAN-0006`, §§5.2–5.7 — `24/24` nodos, `123` declaraciones nuevas → Capítulos 1–5 completos `112/112` nodos, `412` declaraciones en `pass`):**
  - **Fase 1 (`TINT-LEAN-0006-A`, §§5.2–5.4 — `16/24` nodos, `92` declaraciones; commit `190da8bc3bf9148e7b74ac99dfa14944faf1ed1c`, [Lean CI run 47450890320 — PASS](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47450890320)):**
    1. `TratadoIntegracion/Chapter5/ExtendedReals.lean` (§5.2, 5 nodos, 41 declaraciones, `choice-use: none`)
    2. `TratadoIntegracion/Chapter5/SigmaAlgebrasBorel.lean` (§5.3, 6 nodos, 32 declaraciones, `choice-use: none`)
    3. `TratadoIntegracion/Chapter5/Caratheodory.lean` (§5.4, 5 nodos, 19 declaraciones, `choice-use: none`)
  - **Fase 2 (`TINT-LEAN-0006-B`, §§5.5–5.7 — `+8/24` nodos → `24/24` C05, `+31` declaraciones; commit de código `bc5e4b6f6058cc7f1d2ef1362d0f88865a461d08`, [Lean CI run 47454161537 — PASS](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47454161537)):**
    4. `TratadoIntegracion/Chapter5/LebesgueMeasure.lean` (§5.5, 5 nodos, 20 declaraciones: `2` `none` + `3` `AC_omega`)
    5. `TratadoIntegracion/Chapter5/RegularityVitali.lean` (§§5.6–5.7, 3 nodos, 11 declaraciones: `2` `AC_omega` + `1` **`AC`** pleno)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal` ni `Mathlib.Data.Real.EReal`; `ExtReal`, `NNExtReal`, `SigmaAlgebra`, `OuterMeasure`, `λ_n*`, `ℒ(ℝⁿ)`, `λ_n`, regularidad y el conjunto de Vitali construidos íntegramente desde cero sobre `ℝ`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`) en el Capítulo 5 (`24/24` nodos):**
  - **`18` nodos con `set-theoretic-choice: none`:** los `16` nodos de Fase 1 (§§5.2–5.4) más `TINT-DEF-00022` (§5.5.1) y `TINT-LEM-00008` (§5.5.3).
  - **`5` nodos con `set-theoretic-choice: AC_omega`:** `TINT-PRO-00027` (§5.5.2), `TINT-THM-00025` (§5.5.4), `TINT-COR-00006` (§5.5.5), `TINT-PRO-00028` (§5.6.1) y `TINT-THM-00026` (§5.6.2).
  - **`1` nodo con `set-theoretic-choice: AC` (primera aparición del axioma de elección pleno en `TINT`):** `TINT-THM-00027` (§5.7.1, Teorema de Vitali 1905).

## 2. Mapa 1-a-1 de nodos certificados del Capítulo 5 (`24/24` nodos — `pass`)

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
| `TINT-DEF-00022` | §5.5.1 | `Chapter5/LebesgueMeasure.lean` | `TINT_DEF_00022_boxSet`, `_boxVol`, `_lebesgueOuterVal`, `_embed1D`, `_lebesgueSigma`, `_lebesgueMeasure`, `_lebesgueOuter1D`, `_lebesgueSigma1D`, `_lebesgueMeasure1D` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00027` | §5.5.2 | `Chapter5/LebesgueMeasure.lean` | `TINT_PRO_00027_lebesgueOuter`, `_null_iff_elementalMeasureZero`, `_countable_null` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00008` | §5.5.3 | `Chapter5/LebesgueMeasure.lean` | `TINT_LEM_00008_finite_box_subadd` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00025` | §5.5.4 | `Chapter5/LebesgueMeasure.lean` | `TINT_THM_00025_box_vol`, `_borel_subset_lebesgue`, `_complete_and_sigmaFinite`, `_extends_peano_jordan` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00006` | §5.5.5 | `Chapter5/LebesgueMeasure.lean` | `TINT_COR_00006_rationals`, `_cantor`, `_smith_volterra_cantor` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00028` | §5.6.1 | `Chapter5/RegularityVitali.lean` | `TINT_PRO_00028_translateSet`, `_scaleSet`, `_translation_invariance`, `_scaling_and_reflection`, `_translation_invariance_1D` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00026` | §5.6.2 | `Chapter5/RegularityVitali.lean` | `TINT_THM_00026_regularity_characterization`, `_outer_inner_regularity` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00027` | §5.7.1 | `Chapter5/RegularityVitali.lean` | `TINT_THM_00027_vitaliSet`, `_vitali_nonmeasurable`, `_vitali_rigidity`, `_impossibility_universal_measure` | **`AC`** | `[propext, Classical.choice, Quot.sound]` |

## 3. Evidencia de compilación, auditoría, escaneo estático y CI

```text
✔ [2234/2237] Built TratadoIntegracion.Chapter5.RegularityVitali (20s)
ℹ [2235/2237] Built TratadoIntegracion.Audit (17s)
✔ [2236/2237] Built TratadoIntegracion (16s)
Build completed successfully (2237 jobs).
TOTAL=412 BAD=0 SORRY_AX=0
Static scan checked 25 files: 0 violations.
PIN_DIFF_EXIT=0
```

- **CI Fase 1 (`TINT-LEAN-0006-A`, commit `190da8bc3bf9148e7b74ac99dfa14944faf1ed1c`):** [Lean CI run 47450890320 — PASS](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47450890320).
- **CI Fase 2 (`TINT-LEAN-0006-B`, Capítulo 5 completo `24/24`, commit de código `bc5e4b6f6058cc7f1d2ef1362d0f88865a461d08`):** [Lean CI run 47454161537 — PASS](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47454161537).
- **Release pública cerrada:** [`v0.6.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.6.0) (cero modificaciones a ningún archivo `.lean` ni a los pines desde el código verificado `bc5e4b6f6058cc7f1d2ef1362d0f88865a461d08`).

## 4. Cotejo semántico línea a línea (PASS) y notas transparentes de alcance

El revisor independiente completó el cotejo semántico línea a línea de los cinco módulos del Capítulo 5 (`ExtendedReals.lean`, `SigmaAlgebrasBorel.lean`, `Caratheodory.lean`, `LebesgueMeasure.lean` y `RegularityVitali.lean`) contra los 24 nodos cerrados de `TINT-C05 v1.0.0`, con dictamen **PASS (0 bloqueantes — Capítulo 5 100 % certificado: 24/24 nodos, 112/112 acumulados, 412 declaraciones)**. Se dejan asentadas las cuatro notas transparentes de alcance verificadas en el cotejo:

1. **Extremos del vacío en `NNExtReal` vs. `ExtReal` y continuidad desde arriba:** en el subtipo no negativo `[0, +∞]` (`NNExtReal`) rige `nnSup ∅ = 0` (el elemento mínimo de `[0, +∞]`), frente a `extSup ∅ = negInf` y `extInf ∅ = posInf` en `ExtReal`; en `TINT_PRO_00026_continuity_from_above`, la conclusión se formula directamente con el ínfimo `nnInf` de la sucesión decreciente $(\mu(E_n))_{n \ge 0}$, coincidente con su límite monótono por `TINT_PRO_00023_monotone_limit`.
2. **Uso puramente finito de `choose` en el metanivel Lean y rayos en `ℝ`:** en `TINT_THM_00023_heine_borel_box` y `TINT_PRO_00025_open_eq_countable_union_ratBoxes`, la invocación de `choose` opera únicamente sobre dominios finitos (`Finset.range (2 ^ n)` y `Fin n`, respectivamente), lo cual es equivalente a inducción finita en `ZF` y conserva estrictamente `set-theoretic-choice: none`; además, `TINT_PRO_00025_borel_generators_R` certifica explícitamente las cuatro familias de rayos (`(a, +∞)`, `[a, +∞)`, `(-∞, b)` y `(-∞, b]`).
3. **Incrustación canónica `1D`/`nD` de la medida de Lebesgue:** la medida 1-dimensional `λ₁` sobre `ℝ` se construye vía el isomorfismo canónico `TINT_DEF_00022_embed1D : ℝ ≃ (Fin 1 → ℝ)`, garantizando compatibilidad estructural exacta entre `ℝ` y `ℝ¹` (incluyendo los resultados del Corolario 5.5.5 y la invariancia por traslaciones 1D).
4. **Elección plena `AC` y compacidad 1D en Vitali (`TINT-THM-00027`):** la selección de un representante por clase de equivalencia en el conjunto de Vitali se formaliza explícitamente mediante `Quotient.out` sobre el cociente no numerable `Quotient vitaliSetoid`, y la rigidez interna `TINT_THM_00027_vitali_rigidity` expresa el supremo interior sobre `IsCompact` en `ℝ`, equivalente a `TINT_DEF_00018_IsCompactN` en dimensión `n = 1` vía `isOpenN_one_iff_isOpen`.

## 5. Hashes SHA-256 de fuentes certificadas (`TINT-LEAN-0006` completo, inalterados tras CI PASS)

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `a457d92440095043fde7adfb9c3fcdb383ec1ba6b23080fb07108714592fea01` |
| `TratadoIntegracion/Audit.lean` | `f08a211718b52dea0d8dbe693a4b2bd02dbbc06842b6559b564c9fdcdd6772c1` |
| `TratadoIntegracion/Chapter5/ExtendedReals.lean` | `244829a1861b34a22ed75d686ff9905f4b93cfdd971b669b8a53c7fb4b9cffad` |
| `TratadoIntegracion/Chapter5/SigmaAlgebrasBorel.lean` | `298804548e21b4dcbaabedbc8a9c8baf8102c982cc5958d72c0cbe0233c8b347` |
| `TratadoIntegracion/Chapter5/Caratheodory.lean` | `76a3331fd16cc7b87a798f71ae50912f79382e0774c2eb2079cbef8217e547b6` |
| `TratadoIntegracion/Chapter5/LebesgueMeasure.lean` | `dcb2822af5f7f39f0aac3cfd7f84e42335f32ff255534233e373a5aef6596929` |
| `TratadoIntegracion/Chapter5/RegularityVitali.lean` | `629b9f4fb554bdb150cf5c129e21afa8a06c759d88d40daf45255b94693b6002` |
