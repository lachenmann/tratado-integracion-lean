---
title: "Checkpoint TINT-LEAN-0005 — Capítulo 4 completo (17/17 nodos, §§4.2–4.5 — Parte I completa 88/88)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0005"
version: "1.0.0"
status: "closed"
date: "2026-12-04"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C04 v1.0.0 (closed, completo §§4.2–4.5)"
---

# `TINT-LEAN-0005` — Capítulo 4 completo (`17/17` nodos — Parte I `88/88`)

## 1. Alcance y estado

- **Estado:** `closed` (`v1.0.0`, cotejo semántico línea a línea independiente **PASS — 0 bloqueantes**, autorización autoral de A. Peña; **Parte I completa 100 % certificada: `88/88` nodos, `289` declaraciones**; release pública: [`v0.5.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.5.0)).
- **Base previa cerrada:**
  - `TINT-LEAN-0001` (`v0.1.0`) + `TINT-LEAN-0002` (`closed v1.0.0`, release `v0.2.0`): Capítulo 1 completo (`23/23` nodos, `55` declaraciones).
  - `TINT-LEAN-0003` (`closed v1.0.0`, release `v0.3.0`, commit `6a3e9ac6e51286914181cbd8881d009edfe17208`, CI run `47248117972` PASS): Capítulo 2 completo (`24/24` nodos, `75` declaraciones).
  - `TINT-LEAN-0004` (`closed v1.0.0`, release `v0.4.0`, commit `19a1d4db12a98320080f3c0d330c67c4cbda3d63`, CI run `47264638851` PASS): Capítulo 3 completo (`24/24` nodos, `107` declaraciones).
- **Aporte completo de `TINT-LEAN-0005` (Capítulo 4 completo, §§4.2–4.5):** certificación de los **17/17 nodos** de `TINT-C04 v1.0.0` en cuatro módulos nuevos (`52` declaraciones en C04; **88/88 nodos de la Parte I completa / 289 declaraciones acumuladas** en el repositorio):
  1. `TratadoIntegracion/Chapter4/UniformLimits.lean` (§4.2, 3 nodos, 6 declaraciones)
  2. `TratadoIntegracion/Chapter4/SmithVolterraCantor.lean` (§4.3, 2 nodos, 14 declaraciones)
  3. `TratadoIntegracion/Chapter4/QuadraticIncompleteness.lean` (§4.4, 5 nodos, 15 declaraciones)
  4. `TratadoIntegracion/Chapter4/Volterra.lean` (§4.5, 7 nodos, 17 declaraciones)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral` o `MeasureTheory.Integral` (incluyendo la construcción completa desde cero de `sin`, `cos` y `π` por series de potencias en `Volterra.lean`, el conjunto de Smith–Volterra–Cantor sin medida de Lebesgue y la demostración de `V' ∉ ℛ([0, 1])` directamente por Darboux); `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`):** los **17/17 nodos** del Capítulo 4 tienen **`set-theoretic-choice: none`** (preservando en toda la Parte I `AC_omega` exclusivamente en los 3 nodos `TINT-LEM-00005`, `TINT-THM-00013` y `TINT-COR-00004` de C03, y `none` en los otros `85` nodos).

## 2. Mapa 1-a-1 de nodos certificados en `TINT-LEAN-0005` (`17/17` nodos de C04)

| `result-id` | Localizador `TINT-C04` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-THM-00019` | §4.2.1 | `Chapter4/UniformLimits.lean` | `TINT_THM_00019_uniform_limit` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00010` | §4.2.2 | `Chapter4/UniformLimits.lean` | `TINT_CEX_00010_ratPt`, `_dirichletApprox`, `_monotone_pointwise_escape` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00011` | §4.2.3 | `Chapter4/UniformLimits.lean` | `TINT_CEX_00011_trianglePeak`, `_pointwise_no_commute` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-EXA-00004` | §4.3.1 | `Chapter4/SmithVolterraCantor.lean` | `TINT_EXA_00004_svcLen`, `_svcLeft`, `_svcInterval`, `_svcGapLeft`, `_svcGapRight`, `_svcGap`, `_svcStage`, `_svcSet` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00019` | §4.3.2 | `Chapter4/SmithVolterraCantor.lean` | `TINT_PRO_00019_structure`, `_nowhere_dense`, `_finite_cover_gt_half`, `_not_measureZero`, `_svcIndicator`, `_indicator_not_integrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00012` | §4.4.1 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_DEF_00012_innerProd`, `_norm2`, `_dist2`, `_IsCauchyD2`, `_TendstoD2` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00020` | §4.4.2 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_PRO_00020_cauchy_schwarz`, `_minkowski_pseudometric`, `_non_separation` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00006` | §4.4.3 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_LEM_00006_dense_continuity`, `_zero_at_continuity`, `_zero_if_zero_at_continuity` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00020` | §4.4.4 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_THM_00020_svcStageIndicator`, `_bounded_incompleteness` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00012` | §4.4.5 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_CEX_00012_truncInvFourth`, `_unbounded_incompleteness` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00013` | §4.5.1 | `Chapter4/Volterra.lean` | `TINT_DEF_00013_sin`, `_cos` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00021` | §4.5.2 | `Chapter4/Volterra.lean` | `TINT_PRO_00021_deriv`, `_pythagorean`, `_pi`, `_pi_and_zeros` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00007` | §4.5.3 | `Chapter4/Volterra.lean` | `TINT_LEM_00007_kernel`, `_kernelDeriv`, `_maxCrit`, `_kernel_properties` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00014` | §4.5.4 | `Chapter4/Volterra.lean` | `TINT_DEF_00014_block`, `_blockDeriv`, `_volterra`, `_volterraDeriv` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00022` | §4.5.5 | `Chapter4/Volterra.lean` | `TINT_PRO_00022_block_properties` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00021` | §4.5.6 | `Chapter4/Volterra.lean` | `TINT_THM_00021_volterra` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00005` | §4.5.7 | `Chapter4/Volterra.lean` | `TINT_COR_00005_ftc2_integrability_essential` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Notas de diseño y fidelidad semántica

1. **Crisis I (`UniformLimits.lean`):** `TINT_THM_00019_uniform_limit` reproduce exactamente la demostración por Darboux + acotación `ε / (2(b - a))`; `TINT_CEX_00010` usa la codificación explícita `Encodable.decode (α := ℚ)` para construir `q_k ∈ [0, 1] ∩ ℚ` y las indicatrices finitas `f_n → D`; `TINT_CEX_00011` evalúa `∫_0^1 g_n = 1` en tres tramos mediante TFC II (`TINT_THM_00010_ftc2`) y aditividad (`TINT_PRO_00011`).
2. **Conjunto de Smith–Volterra–Cantor (`SmithVolterraCantor.lean`):** `TINT_EXA_00004_svcLeft` y `svcLen n = (2^{-n} + 4^{-n})/2` construyen exactamente los `2^n` intervalos cerrados disjuntos y los huecos abiertos `J_{n+1, j}` de anchura `4^{-(n+1)}`; la cota inferior `> 1/2` para toda cubierta abierta finita o numerable se prueba combinando Heine–Borel sobre `[0, 1]` con `TINT_PRO_00014_interval_cover_length_gt` y el agrupamiento por etapas (`svcGaps_partial_sum`), sin medida de Lebesgue ni `AC_omega`.
3. **Crisis II (`QuadraticIncompleteness.lean`):** `TINT_PRO_00020` demuestra Cauchy–Schwarz vía discriminante cuadrático, Minkowski, pseudométrica y no separación (tanto por `1_{a}` como por la función de Thomae `T`); `TINT_LEM_00006` obtiene un punto de continuidad en todo `(u, v)` por intervalos cerrados encajados de tercio central sin Lebesgue–Vitali; `TINT_THM_00020` evalúa `∫_0^1 1_{K_n} = 1/2 + 2^{-(n+1)}` descomponiendo `1_{K_n} = ∑_j 1_{I_{n,j}}` y prueba la inexistencia de límite cuadrático en `ℛ([0, 1])`; `TINT_CEX_00012` formaliza los truncamientos `u_n` de `x^{-1/4}` con prueba elemental de `(2√x)' = 1/√x`.
4. **Crisis III y función de Volterra (`Volterra.lean`):** `TINT_DEF_00013_sin` y `_cos` se definen directamente por sus series de potencias; `TINT_PRO_00021` demuestra convergencia absoluta global, derivación término a término mediante la cota cuadrática elemental `pow_taylor_bound` (sin usar `Real.sin`/`Real.cos` de Mathlib), `sin² + cos² = 1`, `cos(2) ≤ -1/3`, `π := 2 · inf {x > 0 | cos x = 0} ∈ (0, 4)` y `sin(kπ) = 0, cos(kπ) = (-1)^k`; `TINT_PRO_00022` demuestra la derivabilidad del bloque `g_{u, v}` en todo `[u, v]` (incluidos los empalmes `u + c`, `v - c` y el caso límite `u + c = v - c`); `TINT_THM_00021` y `TINT_COR_00005` certifican `V` derivable en todo `[0, 1]`, `|V'| ≤ 3`, `ω(V'; x₀) ≥ 2` sobre `K`, `S(V', P) - s(V', P) ≥ 1` y `V' ∉ ℛ([0, 1])` sin `AC_omega`.

## 4. Evidencia de compilación, auditoría y escaneo estático

### 4.1. `lake build`

```text
✔ [2215/2215] Built TratadoIntegracion.Chapter4.UniformLimits (23s)
✔ [2211/2212] Built TratadoIntegracion.Chapter4.SmithVolterraCantor (20s)
✔ [2217/2218] Built TratadoIntegracion.Chapter4.QuadraticIncompleteness (34s)
✔ [2229/2232] Built TratadoIntegracion.Chapter4.Volterra (33s)
ℹ [2230/2232] Built TratadoIntegracion.Audit (16s)
✔ [2231/2232] Built TratadoIntegracion (16s)
Build completed successfully (2232 jobs).
```

### 4.2. Auditoría de axiomas, escaneo estático y pines

```text
TOTAL=289 BAD=0 SORRY_AX=0
Static scan checked 20 files: 0 violations.
PIN_DIFF_EXIT=0
```

Todas las **289 declaraciones** (55 del Capítulo 1 + 75 del Capítulo 2 + 107 del Capítulo 3 + 52 del Capítulo 4) dependen exclusivamente de `[propext, Classical.choice, Quot.sound]`, con `0` apariciones de `sorryAx` ni axiomas locales.

## 5. Hashes SHA-256 de fuentes Lean

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `fbfc02653759c60c4fdc26a143ba30176163811a7ce86c546241f1ebf41f3c3e` |
| `TratadoIntegracion/Audit.lean` | `61b2321141dc478457062e2483fc492131452513c40ea1f6df8836726794c548` |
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
| `TratadoIntegracion/Chapter3/MultipleRiemann.lean` | `29eafd5452760c08e2d74395c7ec2f8b2ecc07f8142850426182c9e8c5463b2c` |
| `TratadoIntegracion/Chapter3/RiemannStieltjes.lean` | `aa67e036963ecffa8a6c4d42ecfc2de9390e61cd73f78f20bdb884a70084e72d` |
| `TratadoIntegracion/Chapter4/UniformLimits.lean` | `6f7e512266dccc98b392d44e838a4a0b948363fec2d1003b210b7e443ddecd65` |
| `TratadoIntegracion/Chapter4/SmithVolterraCantor.lean` | `0b2055390fefe5e96c121503b82116a062b4ab210e1699f623b17019433ae901` |
| `TratadoIntegracion/Chapter4/QuadraticIncompleteness.lean` | `df6a49c787d67afeb0cd6544b9d1d5cc7d34bae33eebce338e0dd68aa1af926b` |
| `TratadoIntegracion/Chapter4/Volterra.lean` | `e4e314419c6d300bd7dc737bcf15e904d00f5feb45bf4d0a946afbbde0861a3d` |

## 6. Commit y CI remoto

- **Commit certificado (`main`, Capítulo 4 completo `17/17` — Parte I `88/88`):** [`15b3486acaf68a5f5d9c944a10d4728e6ae2b165`](https://github.com/lachenmann/tratado-integracion-lean/commit/15b3486acaf68a5f5d9c944a10d4728e6ae2b165) (`TINT-LEAN-0005: certificacion completa del Capitulo 4 (17/17 nodos — Parte I 88/88)`, integrado vía `merge --ff-only` desde `wip/tint-lean-0005`).
- **Flujo `Lean CI`:** [Run `47268959587` — **PASS**](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47268959587) (`conclusion: success`, `0` errores, `0` warnings, `0` violaciones estáticas, `TOTAL=289 BAD=0 SORRY_AX=0`).
- **Release pública:** [`v0.5.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.5.0) (`status: closed`, `v1.0.0` — **Parte I completa `88/88` nodos / `289` declaraciones**).

## 7. Cotejo semántico línea a línea (PASS)

Completado el cotejo semántico línea a línea de los cuatro módulos del Capítulo 4 (`UniformLimits.lean`, `SmithVolterraCantor.lean`, `QuadraticIncompleteness.lean` y `Volterra.lean`) contra los **17 nodos cerrados** de `TINT-C04 v1.0.0` (`52` declaraciones auditadas) con dictamen **PASS (0 bloqueantes)**. Notas transparentes de alcance registradas:

1. **`TINT-LEM-00006` (densidad de puntos de continuidad sin elección en `ZF`):** la formalización en Lean emplea `Classical.choose` en el metanivel para extraer el subintervalo encajado en cada etapa recursiva sobre `ℕ`, mientras que la prueba canónica en `ZF` del tratado fija una recursión determinista por buen orden sobre particiones equidistantes (`set-theoretic-choice: none`).
2. **`TINT-LEM-00007` (núcleo `h(t) = t² sin(1/t)` y mayor punto crítico `c(δ)`):** la derivabilidad se demuestra en su forma más fuerte global `HasDerivAt` sobre todo `ℝ` (en particular sobre `[0, +∞)`), y la cláusula del índice `k₀` certifica explícitamente la existencia de `k₀ ≥ 1` tal que todo `k ≥ k₀ + 1` cumple `0 < 1/(kπ) < c(δ)` y `h'(1/(kπ)) = (-1)^{k+1}`.
3. **`TINT-PRO-00021` (derivación propia de las series de `sin` y `cos`):** la derivabilidad término a término (`sin' = cos`, `cos' = -sin`) se prueba íntegramente desde las series de potencias mediante la cota cuadrática elemental `pow_taylor_bound` (sin recurrir a `Real.sin`, `Real.cos` ni `Real.pi` de Mathlib), reforzando la autonomía formal del capítulo.
