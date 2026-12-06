---
title: "Checkpoint TINT-LEAN-0007 — Capítulo 6 completo (§§6.2–6.7, 23/23 nodos — closed v1.0.0 / v0.7.0)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0007"
version: "1.0.0"
status: "closed"
date: "2026-12-06"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C06 v1.0.0 (closed, §§6.2–6.7 completos)"
release-tag: "v0.7.0"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.7.0"
---

# `TINT-LEAN-0007` — Capítulo 6 completo (`closed v1.0.0` / [`v0.7.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.7.0) — §§6.2–6.7, `23/23` nodos → `135/135` acumulados)

## 1. Alcance y estado

- **Estado:** **`closed` (`v1.0.0`)** — Release pública [`v0.7.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.7.0) (**Capítulos 1–6 completos 100 % certificados en Lean 4: `135/135` nodos en `pass`, `489` declaraciones auditadas, `0` en `proof-review`**). Cotejo semántico línea a línea independiente completado con dictamen **PASS (`0` bloqueantes)** y cierre autorizado formalmente por el autor del tratado (A. Peña).
- **Base previa cerrada:** Capítulos 1–5 completos (`TINT-LEAN-0001`–`0006`: `112/112` nodos, `412` declaraciones en `pass`, releases `v0.1.0`–`v0.6.0`).
- **Aporte total del Capítulo 6 (`TINT-LEAN-0007` — `23/23` nodos, `77` declaraciones nuevas → `135/135` nodos y `489` declaraciones auditadas):**
  - **Fase 1 (`TINT-LEAN-0007-A`, §§6.2–6.4 — `14/23` nodos, `47` declaraciones; commit `92d2582069e880986ec72a824dd5cc1b75b9944e`, `Lean CI` run [`47685158596`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47685158596) PASS):**
    1. `TratadoIntegracion/Chapter6/MeasurableFunctions.lean` (`1931` líneas, §6.2, `5` nodos, `23` declaraciones, `choice-use: none`)
    2. `TratadoIntegracion/Chapter6/LebesgueIntegralNN.lean` (`855` líneas, §6.3, `5` nodos, `15` declaraciones, `choice-use: none`)
    3. `TratadoIntegracion/Chapter6/MonotoneFatou.lean` (`663` líneas, §6.4, `4` nodos, `9` declaraciones: `3` `none` + `1` `AC_omega`)
  - **Fase 2 (`TINT-LEAN-0007-B`, §§6.5–6.7 — `+9/23` nodos, `+30` declaraciones → `23/23` C06, `135/135` acumulados; commit `4f8086aeba7acf10923aa2c55edfc963e9a3110c`, `Lean CI` run [`47690504704`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47690504704) PASS):**
    4. `TratadoIntegracion/Chapter6/DominatedConvergence.lean` (`2338` líneas, §6.5, `5` nodos, `20` declaraciones: `4` `none` + `1` `AC_omega`)
    5. `TratadoIntegracion/Chapter6/RiemannComparisonVolterra.lean` (`1920` líneas, §§6.6–6.7, `4` nodos, `10` declaraciones: `4` `AC_omega`)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal` ni `EReal`; toda la teoría de funciones medibles, funciones simples, integral en Etapas 1–3 (`ℒ¹`), teoremas de convergencia (Beppo Levi, Fatou, Lebesgue), comparación Riemann–Lebesgue, TFC de Lebesgue para derivadas acotadas y rescate de la función de Volterra (`TINT-THM-00021`) se construye íntegramente sobre `Chapter1`–`Chapter5`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`) del Capítulo 6 (`23/23` nodos):**
  - **`17` nodos con `set-theoretic-choice: none`:** todos los nodos de §§6.2–6.3 (`TINT-DEF-00023`, `TINT-PRO-00029`, `TINT-PRO-00030`, `TINT-DEF-00024`, `TINT-THM-00028`, `TINT-DEF-00025`, `TINT-PRO-00031`, `TINT-DEF-00026`, `TINT-DEF-00027`, `TINT-PRO-00032`), los teoremas abstractos de §6.4 (`TINT-THM-00029`, `TINT-COR-00007`, `TINT-THM-00030`) y los teoremas abstractos de §6.5 (`TINT-DEF-00028`, `TINT-PRO-00033`, `TINT-THM-00031`, `TINT-COR-00008`).
  - **`6` nodos con `set-theoretic-choice: AC_omega`:** `TINT-CEX-00014` (§6.4.4), `TINT-CEX-00015` (§6.5.5), `TINT-THM-00032` (§6.6.1), `TINT-CEX-00016` (§6.6.2), `TINT-THM-00033` (§6.7.1) y `TINT-COR-00009` (§6.7.2) — todos heredando `AC_omega` exclusivamente de la medida de Lebesgue `λ₁` de `Chapter5/LebesgueMeasure.lean`.
  - **`0` nodos con `set-theoretic-choice: AC`.**

## 2. Mapa 1-a-1 de nodos del Capítulo 6 (`23/23` nodos — `pass`, `closed v1.0.0`)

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
| `TINT-DEF-00028` | §6.5.1 | `Chapter6/DominatedConvergence.lean` | `TINT_DEF_00028_L1Integrable`, `_l1Integrable_iff_abs`, `_l1Integral`, `_l1IntegralOn`, `_l1Add`, `_l1Sub` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00033` | §6.5.2 | `Chapter6/DominatedConvergence.lean` | `TINT_PRO_00033_linearity`, `_mono_and_triangle`, `_ae_invariance`, `_countable_additivity` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00031` | §6.5.3 | `Chapter6/DominatedConvergence.lean` | `TINT_THM_00031_dominated_convergence`, `_dominated_convergence_real` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00008` | §6.5.4 | `Chapter6/DominatedConvergence.lean` | `TINT_COR_00008_bounded_convergence`, `_continuity_under_integral`, `_leibniz_diff_under_integral` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00015` | §6.5.5 | `Chapter6/DominatedConvergence.lean` | `TINT_CEX_00015_flatBlock`, `_flatEnvelope`, `_spikeEnvelope`, `_triangleEnvelope`, `_dominant_essential` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00032` | §6.6.1 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_THM_00032_dyadicPart`, `_dyadicLower`, `_dyadicUpper`, `_darboux_envelopes`, `_riemann_subset_lebesgue`, `_strict_inclusion_and_crisis1` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00016` | §6.6.2 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_CEX_00016_altHarmonicStep`, `_improper_riemann_not_L1` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00033` | §6.7.1 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_THM_00033_lebesgue_ftc_bounded_deriv` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00009` | §6.7.2 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_COR_00009_volterra_rescue` | **`AC_omega`** | `[propext, Classical.choice, Quot.sound]` |

## 3. Cotejo semántico línea a línea (PASS) y notas transparentes de alcance

El revisor independiente completó el cotejo semántico línea a línea de los cinco módulos del Capítulo 6 (`MeasurableFunctions.lean`, `LebesgueIntegralNN.lean`, `MonotoneFatou.lean`, `DominatedConvergence.lean` y `RiemannComparisonVolterra.lean`) frente a los 23 nodos cerrados de `TINT-C06 v1.0.0`, emitiendo dictamen **PASS (`0` bloqueantes — Capítulo 6 100 % certificado en Lean 4: `23/23` nodos → `135/135` nodos acumulados, `489` declaraciones auditadas)**. Se registran las siguientes cuatro notas transparentes de alcance (ninguna debilita ni altera el contenido matemático normativo):

1. **Traza sobre subtipos y aproximación diádica (`MeasurableFunctions.lean`):** `TINT_DEF_00023_traceSigma` modela la `σ`-álgebra traza sobre el subtipo `E : Set X` para todo subconjunto `E` (empleando `choose` en el metanivel Lean para `iUnion_mem`, mientras `traceSigma_mem_iff` acredita la identificación determinista `{B ∈ M.sets | B ⊆ E}` cuando `E ∈ M.sets`), y `TINT_THM_00028_dyadicApprox` indexa desde `k = 0` (`k = 0` devuelve `0` y `k ≥ 1` coincide literalmente con la fórmula del Teorema 6.2.5).
2. **Invariancia `μ`-c.t.p. en Etapa 2 (`LebesgueIntegralNN.lean`):** `TINT_PRO_00032_ae_invariance` se demuestra sin exigir medibilidad previa de `f, g` (enunciado ligeramente más general que la versión del texto normativo).
3. **Regla de Leibniz y envolvente de picos triangulares (`DominatedConvergence.lean`):** `TINT_COR_00008_leibniz_diff_under_integral` formula el intervalo no degenerado mediante `Convex ℝ I` más `t₁ ≠ t₀` (preservando `choice-use: none`), y `TINT_CEX_00015_dominant_essential` añade como refuerzo la divergencia de la envolvente de los picos triangulares continuos (`triangleEnvelope`) de `TINT-CEX-00011`.
4. **Representación total por indicadoras e indexación desde `0` (`RiemannComparisonVolterra.lean`):** las funciones definidas sobre `[a, b]` o `[0, +∞)` se representan como funciones totales `ℝ → ℝ` multiplicadas por `indicator`, con indexación desde `0` en `dyadicPart` (`2^(k+1)`) y `altHarmonicStep` (`⌊x⌋`).

## 4. Notas de fidelidad y diseño técnico

- **Espacio de medida arbitrario no completo en §6.5 (`TINT-THM-00031`):** la prueba del Teorema de Convergencia Dominada (Lebesgue 1908) opera en un espacio de medida `(X, ℳ, μ)` arbitrario sin suponer completitud, acotando los conjuntos excepcionales con la envoltura medible nula canónica `N_total := N_conv ∪ N_g ∪ ⋃_k (N_dom k ∪ N_fin k)`.
- **Regla de Leibniz secuencial (`TINT-COR-00008`):** tanto la continuidad como la derivación paramétrica bajo el signo integral se demuestran directamente vía `TINT_THM_00031_dominated_convergence_real` para toda sucesión `t_k → t₀` (y `t_k ≠ t₀` en Leibniz), combinada con el teorema del valor medio real de Lagrange sobre `[t₀, t_k]` / `[t_k, t₀]`.
- **Envolventes diádicas y completitud de `λ₁` (`TINT-THM-00032`):** para `f ∈ ℛ([a, b])`, las escalonadas diádicas `u_k ≤ f ≤ v_k` producen envolventes Borel-medibles `u ≤ f ≤ v` con `∫_{[a, b]} u dλ₁ = L(f)` y `∫_{[a, b]} v dλ₁ = U(f)`; cuando `L(f) = U(f)`, la completitud de `λ₁` (`(TINT_THM_00024_caratheodory ...).2`) transfiere la `ℒ(ℝ)`-medibilidad de `u` a `f · 1_{[a, b]}` e identifica ambas integrales. La parte 3 resuelve de forma explícita la Crisis I completa (`D ∉ ℛ([a, b])` con integral `0`, `1_K ∉ ℛ([0, 1])` con integral `1/2`, y convergencia `L¹` de `TINT_CEX_00010_dirichletApprox` a `D`).
- **TFC de Lebesgue y rescate de Volterra (`TINT-THM-00033`, `TINT-COR-00009`):** `TINT_THM_00033_lebesgue_ftc_bounded_deriv` prolonga `F` continuamente a `[a, b + 1]` y aplica DCT a los cocientes incrementales `g_k(x) = (k + 1)(F_ext(x + 1/(k + 1)) - F_ext(x))`, cuya integral de Riemann se calcula exactamente por cambio de variable (`TINT_THM_00012_change_of_variables`) y aditividad por intervalos (`TINT_PRO_00011_interval_additivity`). `TINT_COR_00009_volterra_rescue` instancia dicho teorema sobre `TINT_DEF_00014_volterra` y `TINT_DEF_00014_volterraDeriv` de `Chapter4/Volterra.lean`, cerrando la Crisis III.

## 5. Evidencia de compilación, auditoría y escaneo estático (Fase 1 + Fase 2)

```text
✔ [2238/2242] Built TratadoIntegracion.Chapter6.DominatedConvergence (36s)
✔ [2239/2242] Built TratadoIntegracion.Chapter6.RiemannComparisonVolterra (40s)
ℹ [2240/2242] Built TratadoIntegracion.Audit (19s)
✔ [2241/2242] Built TratadoIntegracion (19s)
Build completed successfully (2242 jobs).
LAKE_BUILD_EXIT=0
AUDIT_EXIT=0
TOTAL=489 (WITH_AXIOMS=482, AXIOM_FREE=7)
BAD=0
SORRY_AX=0
STATIC_VIOLATIONS=0
PIN_DIFF_EXIT=0
```

- **Integración continua (`Lean CI`):**
  - Fase 1 (`TINT-LEAN-0007-A`, commit `92d2582069e880986ec72a824dd5cc1b75b9944e`): **PASS** — run [`47685158596`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47685158596).
  - Fase 2 (`TINT-LEAN-0007-B`, commit `4f8086aeba7acf10923aa2c55edfc963e9a3110c`, integración completa `23/23`): **PASS** — run [`47690504704`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47690504704).

## 6. Hashes SHA-256 de fuentes (inalteradas al cierre `v0.7.0`)

| Archivo | Líneas | SHA-256 |
|---|---:|---|
| `TratadoIntegracion.lean` | 30 | `bfc1225cfcf9748901a3318bf78dd42dce4226ddbff1a4646ac930d7beedb951` |
| `TratadoIntegracion/Audit.lean` | 591 | `a9dbbcd282069b68e868da46804d4f686e6133eb99d2ecf4188c7e122912b6d3` |
| `TratadoIntegracion/Chapter6/MeasurableFunctions.lean` | 1931 | `dcd83c114d73a6236002406ae63e4b09664af79944f494c2e66413d3ac196d58` |
| `TratadoIntegracion/Chapter6/LebesgueIntegralNN.lean` | 855 | `bfe5341a9516fe382296d74d49d562e27852400f1f35ba3b6e2055d469a4fa49` |
| `TratadoIntegracion/Chapter6/MonotoneFatou.lean` | 663 | `a578a3989eb80a461495eb8faf0ccba94933412b26101acc3b6b7ce5808908f7` |
| `TratadoIntegracion/Chapter6/DominatedConvergence.lean` | 2338 | `f1871fa343e97d76f0ae860d14419793d6204267d8329a1d1c82e18dd42c8fc3` |
| `TratadoIntegracion/Chapter6/RiemannComparisonVolterra.lean` | 1920 | `2f7afe8f5b85c1cf6879e2f09b55d572595dc030f0ca0fc322b392576de46f09` |
