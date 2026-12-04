---
title: "Checkpoint TINT-LEAN-0004 — Capítulo 3 completo (24/24 nodos, §§3.2–3.5)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0004"
version: "1.0.0"
status: "closed"
date: "2026-12-04"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C03 v1.0.0 (closed, completo §§3.2–3.5)"
---

# `TINT-LEAN-0004` — Capítulo 3 completo (`24/24` nodos)

## 1. Alcance y estado

- **Estado:** `closed` (`v1.0.0`, cotejo semántico línea a línea independiente **PASS — 0 bloqueantes**, autorización autoral de A. Peña; release pública: [`v0.4.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.4.0)).
- **Base previa cerrada:**
  - `TINT-LEAN-0001` (`v0.1.0`) + `TINT-LEAN-0002` (`closed v1.0.0`, release `v0.2.0`): Capítulo 1 completo (`23/23` nodos, `55` declaraciones).
  - `TINT-LEAN-0003` (`closed v1.0.0`, release `v0.3.0`, commit `6a3e9ac6e51286914181cbd8881d009edfe17208`, CI run `47248117972` PASS): Capítulo 2 completo (`24/24` nodos, `75` declaraciones).
- **Aporte completo de `TINT-LEAN-0004` (Capítulo 3 completo, §§3.2–3.5):** certificación de los **24/24 nodos** de `TINT-C03 v1.0.0` en cuatro módulos (`107` declaraciones en C03; **71 nodos / 237 declaraciones acumuladas** en el repositorio):
  1. `TratadoIntegracion/Chapter3/OscillationMeasureZero.lean` (§3.2, 6 nodos, 24 declaraciones)
  2. `TratadoIntegracion/Chapter3/LebesgueVitaliCantor.lean` (§3.3, 4 nodos, 11 declaraciones)
  3. `TratadoIntegracion/Chapter3/MultipleRiemann.lean` (§3.4, 6 nodos, 36 declaraciones)
  4. `TratadoIntegracion/Chapter3/RiemannStieltjes.lean` (§3.5, 8 nodos, 36 declaraciones)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral` o `MeasureTheory.Integral` (las series de longitudes para medida nula elemental, la integral múltiple sobre rectángulos de `ℝⁿ`, Fubini, el contenido de Peano–Jordan, Riemann–Stieltjes por refinamiento y la variación total en `BV([a, b])` se construyen íntegramente sobre `ℝ` y las particiones propias de `TINT`); `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pines inalterados (`PIN_DIFF_EXIT=0`).
- **Auditoría explícita de elección (`DQA-18`):** se preserva la separación estricta entre `set-theoretic-choice` (`choice-use` del tratado objeto) y `lean-meta-axioms`:
  - **`set-theoretic-choice: AC_omega` (exactamente 3 nodos):** `TINT-LEM-00005` (unión numerable de conjuntos de medida nula elemental), `TINT-THM-00013` (dirección `→` de Lebesgue–Vitali vía `TINT-LEM-00005`) y `TINT-COR-00004` (heredado de `TINT-THM-00013`).
  - **`set-theoretic-choice: none` (21 nodos):** `TINT-DEF-00006`, `TINT-PRO-00013`, `TINT-DEF-00007`, `TINT-PRO-00014`, `TINT-CEX-00007`, `TINT-EXA-00003`, `TINT-PRO-00015`, todos los 6 nodos de §3.4 (`TINT-DEF-00008`, `TINT-PRO-00016`, `TINT-THM-00014`, `TINT-DEF-00009`, `TINT-THM-00015`, `TINT-CEX-00008`) y todos los 8 nodos de §3.5 (`TINT-DEF-00010`, `TINT-PRO-00017`, `TINT-THM-00016`, `TINT-THM-00017`, `TINT-DEF-00011`, `TINT-PRO-00018`, `TINT-THM-00018`, `TINT-CEX-00009`).

## 2. Mapa 1-a-1 de nodos certificados en `TINT-LEAN-0004` (`24/24` nodos de C03)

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
| `TINT-DEF-00008` | §3.4.1 | `Chapter3/MultipleRiemann.lean` | `TINT_DEF_00008_Rect`, `_ballInf`, `_ProdPartition`, `_SubIdx`, `_subRect`, `_Refines`, `_subInf`, `_subSup`, `_lowerSum`, `_upperSum`, `_lowerIntegral`, `_upperIntegral`, `_RiemannSet`, `_integral` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00016` | §3.4.2 | `Chapter3/MultipleRiemann.lean` | `TINT_PRO_00016_vol_decomp`, `_darboux_bounds`, `_refinement_mono`, `_lower_le_upper`, `_darboux_criterion`, `_add`, `_smul`, `_mono` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00014` | §3.4.3 | `Chapter3/MultipleRiemann.lean` | `TINT_THM_00014_prodRect`, `_section`, `_fubini` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00009` | §3.4.4 | `Chapter3/MultipleRiemann.lean` | `TINT_DEF_00009_boundary`, `_HasContentZeroN`, `_extZero`, `_indicator`, `_JordanMeasurable`, `_jordanContent` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00015` | §3.4.5 | `Chapter3/MultipleRiemann.lean` | `TINT_THM_00015_enclosing_independent`, `_jordanMeasurable_iff_boundary_contentZero` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00008` | §3.4.6 | `Chapter3/MultipleRiemann.lean` | `TINT_CEX_00008_unitSquare`, `_ratSquare`, `_ratSquare_not_jordanMeasurable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00010` | §3.5.1 | `Chapter3/RiemannStieltjes.lean` | `TINT_DEF_00010_rsSum`, `_HasRSIntegral`, `_RSIntegrable`, `_rsIntegral`, `_dsLowerSum`, `_dsUpperSum` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00017` | §3.5.2 | `Chapter3/RiemannStieltjes.lean` | `TINT_PRO_00017_unique`, `_zero_fun`, `_const_integrator`, `_add_left`, `_smul_left`, `_add_right`, `_smul_right`, `_ds_criterion`, `_id_eq_riemann` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00016` | §3.5.3 | `Chapter3/RiemannStieltjes.lean` | `TINT_THM_00016_continuous_integrable`, `_reduction_C1`, `_stepIntegrator`, `_step_mass` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00017` | §3.5.4 | `Chapter3/RiemannStieltjes.lean` | `TINT_THM_00017_integration_by_parts` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00011` | §3.5.5 | `Chapter3/RiemannStieltjes.lean` | `TINT_DEF_00011_partitionVar`, `_IsBV`, `_totalVar`, `_totalVar_self` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00018` | §3.5.6 | `Chapter3/RiemannStieltjes.lean` | `TINT_PRO_00018_bounded`, `_monotone_bv`, `_antitone_bv`, `_lipschitz_bv`, `_add`, `_smul`, `_interval_additivity` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00018` | §3.5.7 | `Chapter3/RiemannStieltjes.lean` | `TINT_THM_00018_jordan_decomposition`, `_continuous_bv_integrable` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00009` | §3.5.8 | `Chapter3/RiemannStieltjes.lean` | `TINT_CEX_00009_stepRight`, `_stepLeft`, `_common_discontinuity_and_contrast` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Notas de diseño y fidelidad semántica

1. **Medida nula elemental pura sobre `ℝ` (`OscillationMeasureZero.lean`):** `TINT_DEF_00007_HasElementalMeasureZero` usa directamente familias `(a b : ℕ → ℝ)` con `a j < b j`, `Summable (fun j => b j - a j)` y `∑' j, (b j - a j) < ε`; en `TINT-LEM-00005` el reordenamiento diagonal emplea `Nat.pair` / `Nat.unpair` con cota finita por cajas `Finset.range (K + 1) ×ˢ Finset.range (J + 1)` y `summable_of_sum_range_le`.
2. **Suficiencia de Lebesgue–Vitali y Cantor sin `AC_omega` (`LebesgueVitaliCantor.lean`):** `TINT_THM_00013_lebesgue_vitali` construye explícitamente la partición en `TINT_DEF_00003_Partition hab`; en `TINT_PRO_00015` la no numerabilidad de Cantor se prueba por recursión determinista `cantorAvoidLeft` y la integrabilidad de `1_C` directamente por Darboux sin invocar `TINT-THM-00013`.
3. **Integral múltiple, Fubini y contenido de Peano–Jordan (`MultipleRiemann.lean`):** los rectángulos `TINT_DEF_00008_Rect n` operan sobre `Fin n → ℝ` con particiones producto `∀ i : Fin n, TINT_DEF_00003_Partition ...`; Fubini (`TINT_THM_00014_fubini`) prueba el encierro exacto de las sumas inferiores/superiores de la integral inferior/superior parcial sobre `Q₁ × Q₂`; `TINT_THM_00015` demuestra la independencia del rectángulo envolvente (mediante restricción de particiones por coordenadas) y la equivalencia exacta `JordanMeasurable E ↔ HasContentZeroN (boundary E)` (usando el recorte `Q_δ` para la frontera contenida en rectángulos abiertos); `TINT_CEX_00008` acredita que `([0,1] ∩ ℚ)²` es acotado, numerable y no Jordan-medible.
4. **Riemann–Stieltjes y variación acotada (`RiemannStieltjes.lean`):** `TINT_DEF_00010_HasRSIntegral` formaliza la definición por refinamiento (dirección de filtros sobre particiones); `TINT_PRO_00017` cubre unicidad, bilinealidad, reducción `α = id` y equivalencia de Darboux–Stieltjes para integradores monótonos; `TINT_THM_00016` prueba existencia para continuas (vía Heine–Cantor), reducción `C¹` (vía TVM) y masa puntual en `H_c`; `TINT_THM_00017` formaliza la integración por partes mediante la partición refinada `Q = P ∪ {ξ_k}` y la identidad exacta de suma por partes de Abel; `TINT_DEF_00011`, `TINT_PRO_00018` y `TINT_THM_00018` demuestran la aditividad de `V_a^b(α)`, la descomposición de Jordan `α = α₁ - α₂` con `α₁(x) = V_a^x(α)` y la integrabilidad de toda continua respecto de cualquier `α ∈ BV([a, b])`; `TINT_CEX_00009` prueba simultáneamente la no integrabilidad con discontinuidad común en `1/2`, la integrabilidad por refinamiento con salto unilateral (`∫ H̃ dH = 0`) y la falla del criterio de malla pequeña (`E_{2m+1}`).

## 4. Evidencia de compilación, auditoría y escaneo estático

### 4.1. `lake build`

```text
✔ [1891/1891] Built TratadoIntegracion.Chapter3.MultipleRiemann (35s)
✔ [2212/2212] Built TratadoIntegracion.Chapter3.RiemannStieltjes (23s)
ℹ [2225/2227] Built TratadoIntegracion.Audit (16s)
✔ [2226/2227] Built TratadoIntegracion (16s)
Build completed successfully (2227 jobs).
```

### 4.2. Auditoría de axiomas, escaneo estático y pines

```text
TOTAL=237 BAD=0 SORRY_AX=0
Static scan checked 16 files: 0 violations.
PIN_DIFF_EXIT=0
```

Todas las **237 declaraciones** (55 del Capítulo 1 + 75 del Capítulo 2 + 107 del Capítulo 3) dependen exclusivamente de `[propext, Classical.choice, Quot.sound]`, con `0` apariciones de `sorryAx` ni axiomas locales.

## 5. Hashes SHA-256 de fuentes Lean

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `b72cf70452159ecb2c851bf62a742d0d00e0f2d512c579be9db394a83b54a816` |
| `TratadoIntegracion/Audit.lean` | `de5c07da0f2dd8aff80a8aff61a8fa1f941510281d190377fd883d0d00fd3f37` |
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

## 6. Commit y CI remoto

- **Commit previo (§§3.2–3.3, `10/24`):** [`b9f327e22fea552188767dab484ce4740ae377dc`](https://github.com/lachenmann/tratado-integracion-lean/commit/b9f327e22fea552188767dab484ce4740ae377dc) ([Run `47250125491` — PASS](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47250125491)).
- **Commit certificado (`main`, Capítulo 3 completo `24/24`):** [`8a90aacd0b0266ab1dfc6f8d96cc0c4829c3162f`](https://github.com/lachenmann/tratado-integracion-lean/commit/8a90aacd0b0266ab1dfc6f8d96cc0c4829c3162f) (`TINT-LEAN-0004: certificacion completa del Capitulo 3 (24/24 nodos)`).
- **Flujo `Lean CI`:** [Run `47264638851` — **PASS**](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47264638851) (`conclusion: success`, `0` errores, `0` warnings, `0` violaciones estáticas, `TOTAL=237 BAD=0 SORRY_AX=0`).
- **Commit etiquetado (`v0.4.0`):** [`19a1d4db12a98320080f3c0d330c67c4cbda3d63`](https://github.com/lachenmann/tratado-integracion-lean/commit/19a1d4db12a98320080f3c0d330c67c4cbda3d63).
- **Release pública:** [`v0.4.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.4.0) (`status: closed`, `v1.0.0`).

## 7. Cotejo semántico línea a línea (PASS)

Completado el cotejo semántico línea a línea de los cuatro módulos del Capítulo 3 (`OscillationMeasureZero.lean`, `LebesgueVitaliCantor.lean`, `MultipleRiemann.lean` y `RiemannStieltjes.lean`) contra los **24 nodos cerrados** de `TINT-C03 v1.0.0` (`107` declaraciones auditadas) con dictamen **PASS (0 bloqueantes)**. Notas transparentes de alcance registradas:

1. **`TINT-THM-00013` `(←)` (suficiencia de Lebesgue–Vitali):** en el metanivel de Lean 4 se emplea `Classical.choose` para seleccionar radios y subcubiertas finitas a partir de hipótesis existenciales, mientras que en la teoría objeto `ZF` del tratado la construcción se formula mediante Separación sin axioma de elección (`set-theoretic-choice: AC_omega` se conserva exclusivamente por la dirección `(→)` vía `TINT-LEM-00005`).
2. **`MultipleRiemann.lean` (generalidad dimensional `n : ℕ`):** los rectángulos `TINT_DEF_00008_Rect n`, particiones producto y el teorema de Fubini operan en generalidad `n : ℕ` (incluyendo `n = 0`), imponiendo explícitamente la hipótesis `1 ≤ n` donde el enunciado topológico lo requiere (en particular `TINT_THM_00015_jordanMeasurable_iff_boundary_contentZero`).
3. **`TINT-CEX-00009` (comportamiento lateral implícito por tramos):** las funciones escalón `TINT_CEX_00009_stepRight` y `_stepLeft` codifican directamente el comportamiento lateral izquierdo/derecho en `1/2` mediante sus definiciones por tramos, reflejando con fidelidad el contraste entre la integral por refinamiento (`∫ H̃ dH = 0`) y la falla del criterio de malla pequeña (`E_{2m+1}`).
