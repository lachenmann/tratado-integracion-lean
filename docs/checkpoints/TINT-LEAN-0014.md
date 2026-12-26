# TINT-LEAN-0014 — Formalización Lean 4 del Capítulo 13 (Fase 1/2: `9/15` nodos, `proof-review`)

- **unit-id:** `TINT-LEAN-0014`
- **source-unit:** `TINT-C13 v1.0.0` (cerrado en bóveda: `15` nodos propios)
- **status:** `proof-review`
- **version:** `0.1.0`
- **date:** `2026-12-26`
- **scope:** Capítulo 13, **Fase 1/2** (§§13.2, 13.3 y 13.5: **`9/15` nodos**, `27` declaraciones auditadas — todos `choice-use: none`; **`271/277` nodos acumulados / `919` declaraciones** en el repositorio: `262` en `pass` + `9` en `proof-review`; pendiente Fase 2/2: §§13.4 y 13.6, `6/15` nodos)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **base-release:** [`v0.13.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.13.0) (sin tag ni release `v0.14.0` hasta completar Fase 2/2 y cotejo semántico independiente)

## 1. Módulos de Fase 1/2 (`9/15` nodos, `27` declaraciones auditadas, `100 % none`)

| Módulo | Sección | Nodos (`TINT-C13`) | Declaraciones auditadas | `choice-use` |
| --- | --- | --- | ---: | --- |
| `TratadoIntegracion/Chapter13/CousinGauge.lean` | §13.2 | `TINT-DEF-00053`, `TINT-PRO-00061`, `TINT-THM-00067` (`3`) | `14` | `none` (`3/3` nodos; Cousin por `sSup` en `ℝ`) |
| `TratadoIntegracion/Chapter13/HKIntegralBasic.lean` | §§13.3, 13.5 | `TINT-DEF-00054`, `TINT-PRO-00062`, `TINT-THM-00068`, `TINT-PRO-00063`, `TINT-LEM-00018`, `TINT-THM-00069` (`6`) | `13` | `none` (`6/6` nodos; Cauchy por `sSup {sInf Σ(δ)}`, Henstock–Saks por inducción finita en lista ordenada) |
| **Total Fase 1/2 (`TINT-LEAN-0014`)** | **§§13.2, 13.3, 13.5** | **`9/15` nodos** | **`27` declaraciones** | **`9 none + 0 AC_omega + 0 AC + 0 DC`** |

### Declaraciones públicas auditadas (`27`)

- **`CousinGauge.lean` (`14`):** `TINT_DEF_00053_IsGauge`, `_IsDeltaFine`, `_TaggedSubpartition`, `_IsDeltaFineSub`, `_subRiemannSum`, `_ofPartition`, `_cutAtTag`, `_cutAtTagSub`, `TINT_PRO_00061_gauge_min_and_mono`, `_const_vs_variable_mesh`, `_cut_and_multiplicity`, `_anchorGauge`, `_anchor_and_split`, `TINT_THM_00067_cousin_lemma`.
- **`HKIntegralBasic.lean` (`13`):** `TINT_DEF_00054_HasHKIntegral`, `_HKIntegrable`, `_hkIntegral`, `TINT_PRO_00062_unique`, `_linearity`, `_zero`, `_mono`, `_extends_riemann`, `TINT_THM_00068_cauchy_criterion`, `TINT_PRO_00063_interval_additivity`, `_subinterval`, `TINT_LEM_00018_henstock_saks`, `TINT_THM_00069_indef_continuous_and_ftc1_cont`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-17`, `DQA-18`)

1. **Aislamiento fundacional absoluto (`DQA-17`, `DQA-18`):** ambos módulos importan exclusivamente `Chapter2/Partitions.lean`, `Chapter2/Darboux.lean`, `Chapter2/RiemannEquiv.lean` y librerías elementales de Mathlib (`ℝ`/`Finset`/`Topology`/`Deriv.Slope`). Cero imports ni referencias a `Chapter5/`–`Chapter11/`, `RegularityVitali`, `TINT_THM_00027` ni `TINT_CEX_00019` (`AC_LEAKS_C13=0`).
2. **Cero atajos (incluso en docstrings y comentarios):** `0` `sorry`, `0` `admit`, `0` `axiom `, `0` `unsafe`, y `0` imports ni menciones literales de APIs prohibidas (`STATIC_ERRORS=0`).
3. **Fidelidad de prueba:**
   - **Lema de Cousin (`TINT-THM-00067`, `none`):** demostrado mediante `sSup` sobre `S := {s ∈ (a, b] | ∃ (P, tag) δ-fina de [a, s]}`.
   - **Criterio de Cauchy (`TINT-THM-00068`, `none`):** demostrado mediante `A := sSup {sInf Σ(δ) | δ ∈ 𝒢}`, sin sucesiones numerables de calibres.
   - **Lema de Henstock–Saks (`TINT-LEM-00018`, `none`):** ordenación finita de la subpartición mediante `Tuple.sort Q.u` y completación inductiva de los huecos sobre `[a, s]`, más partición en `e_j ≥ 0` y `e_j < 0` para la cota absoluta `≤ 2ε`.
   - **TFC I en puntos de continuidad (`TINT-THM-00069`(2), `none`):** demostrado por monotonía y linealidad de `ℋ𝒦` sobre una única ventana `η₁`.
4. **Axiomas metateóricos (`#print axioms`):** las `27` declaraciones dependen únicamente de `[propext, Classical.choice, Quot.sound]` (`Classical.choice` puramente metateórico por `ℝ` de Mathlib).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2275` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `WITH_AX=902`, `ZERO_AX=17`, `TOTAL=919`, `C13_COUNT=27`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `AC_LEAKS_C13=0`, `C13_BOM=0`, `C13_CRLF=0`, `C01_C12_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `28df6b336a2bc826fe7be97236d85d93c41fcac3`, run [`52005827458`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52005827458) (`2m08s`, `2026-12-26`).
