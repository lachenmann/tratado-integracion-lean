# TINT-LEAN-0014 — Formalización Lean 4 del Capítulo 13 (`15/15` nodos, `pass` / `closed v1.0.0` / `v0.14.0`)

- **unit-id:** `TINT-LEAN-0014`
- **source-unit:** `TINT-C13 v1.0.0` (cerrado en bóveda: `15` nodos propios)
- **status:** `pass`
- **version:** `1.0.0`
- **date:** `2026-12-26`
- **scope:** Capítulo 13 completo — **Fase 1/2 + Fase 2/2** (§§13.2–13.6: **`15/15` nodos**, `38` declaraciones auditadas — reparto exacto `11 none + 4 AC_omega + 0 AC + 0 DC`; **`277/277` nodos acumulados / `930` declaraciones** en el repositorio: **`277` en `pass`, `0` en `proof-review`**)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **release:** [`v0.14.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.14.0) (base previa: [`v0.13.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.13.0))
- **independent-semantic-review:** **`PASS`** — cotejo semántico línea a línea aprobado por A. Peña (`15/15` nodos, `38` declaraciones en `Chapter13/`, `0` notas de alcance pendientes, `11 none + 4 AC_omega + 0 AC + 0 DC`, `DQA-17` y `DQA-18` verificados, `AC_LEAKS_C13=0`, `STATIC_ERRORS=0`).

## 1. Módulos del Capítulo 13 (`15/15` nodos, `38` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C13`) | Declaraciones auditadas | `choice-use` |
| --- | --- | --- | ---: | --- |
| `TratadoIntegracion/Chapter13/CousinGauge.lean` | §13.2 | `TINT-DEF-00053`, `TINT-PRO-00061`, `TINT-THM-00067` (`3`) | `14` | `none` (`3/3` nodos; Cousin por `sSup` en `ℝ`) |
| `TratadoIntegracion/Chapter13/HKIntegralBasic.lean` | §§13.3, 13.5 | `TINT-DEF-00054`, `TINT-PRO-00062`, `TINT-THM-00068`, `TINT-PRO-00063`, `TINT-LEM-00018`, `TINT-THM-00069` (`6`) | `13` | `none` (`6/6` nodos; Cauchy por `sSup {sInf Σ(δ)}`, Henstock–Saks por inducción finita en lista ordenada) |
| `TratadoIntegracion/Chapter13/NullSetsAndExamples.lean` | §13.4 | `TINT-EXA-00007`, `TINT-PRO-00064` (`2`) | `4` | `1 none` (`TINT-EXA-00007`) + `1 AC_omega` (`TINT-PRO-00064`) |
| `TratadoIntegracion/Chapter13/UniversalFTC.lean` | §13.6 | `TINT-THM-00070`, `TINT-COR-00023`, `TINT-THM-00071`, `TINT-CEX-00036` (`4`) | `7` | `1 none` (`TINT-THM-00070`) + `3 AC_omega` (`TINT-COR-00023`, `TINT-THM-00071`, `TINT-CEX-00036`) |
| **Total Capítulo 13 (`TINT-LEAN-0014`)** | **§§13.2–13.6** | **`15/15` nodos** | **`38` declaraciones** | **`11 none + 4 AC_omega + 0 AC + 0 DC`** |

### Declaraciones públicas auditadas (`38`)

- **`CousinGauge.lean` (`14`, Fase 1/2):** `TINT_DEF_00053_IsGauge`, `_IsDeltaFine`, `_TaggedSubpartition`, `_IsDeltaFineSub`, `_subRiemannSum`, `_ofPartition`, `_cutAtTag`, `_cutAtTagSub`, `TINT_PRO_00061_gauge_min_and_mono`, `_const_vs_variable_mesh`, `_cut_and_multiplicity`, `_anchorGauge`, `_anchor_and_split`, `TINT_THM_00067_cousin_lemma`.
- **`HKIntegralBasic.lean` (`13`, Fase 1/2):** `TINT_DEF_00054_HasHKIntegral`, `_HKIntegrable`, `_hkIntegral`, `TINT_PRO_00062_unique`, `_linearity`, `_zero`, `_mono`, `_extends_riemann`, `TINT_THM_00068_cauchy_criterion`, `TINT_PRO_00063_interval_additivity`, `_subinterval`, `TINT_LEM_00018_henstock_saks`, `TINT_THM_00069_indef_continuous_and_ftc1_cont`.
- **`NullSetsAndExamples.lean` (`4`, Fase 2/2):** `TINT_EXA_00007_zero_outside_enumerated`, `_dirichlet_hk_and_strict_inclusion`, `TINT_PRO_00064_zero_outside_null`, `_ae_invariance`.
- **`UniversalFTC.lean` (`7`, Fase 2/2):** `TINT_THM_00070_hk_ftc2_countable_exceptional`, `_hk_ftc2`, `TINT_COR_00023_oscFamily_rescue`, `_cantorSingular_rescue`, `_harmonicStaircase_rescue`, `TINT_THM_00071_hk_ftc1_ae_and_measurable`, `TINT_CEX_00036_not_absolute_and_breaks_bv_ac`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-17`, `DQA-18`)

1. **Aislamiento fundacional absoluto (`DQA-17`, `DQA-18`):**
   - `CousinGauge.lean` y `HKIntegralBasic.lean` importan exclusivamente `Chapter2/` y Mathlib elemental (`ℝ`/`Finset`/`Topology`/`Deriv.Slope`).
   - Todo `Chapter13/` presenta `0` imports y `0` referencias a `Chapter5/RegularityVitali.lean`, `TINT_THM_00027_vitaliSet` ni `TINT_CEX_00019` (`AC_LEAKS_C13=0`). Cero `AC` pleno y cero `DC`.
2. **Cero atajos (incluso en docstrings y comentarios):** `0` `sorry`, `0` `admit`, `0` `axiom `, `0` `unsafe`, y `0` imports ni menciones literales de APIs prohibidas (`STATIC_ERRORS=0`).
3. **Fidelidad de prueba:**
   - **Lema de Cousin (`TINT-THM-00067`, `none`):** `sSup` sobre `S := {s ∈ (a, b] | ∃ (P, tag) δ-fina de [a, s]}`.
   - **Criterio de Cauchy (`TINT-THM-00068`, `none`):** `A := sSup {sInf Σ(δ) | δ ∈ 𝒢}`, sin sucesiones numerables de calibres.
   - **Lema de Henstock–Saks (`TINT-LEM-00018`, `none`):** ordenación finita de la subpartición mediante `Tuple.sort Q.u` y completación inductiva de los huecos sobre `[a, s]`, más partición en `e_j ≥ 0` y `e_j < 0`.
   - **Ejemplo 13.4.1 (`TINT-EXA-00007`, `none`):** calibre determinista mediante `Nat.find` / `Encodable.decode` para `ℚ`, sin elección simultánea; demuestra `ℛ([0, 1]) ⊂neq ℋ𝒦([0, 1])` vía Dirichlet.
   - **Proposición 13.4.2 (`TINT-PRO-00064`, `AC_omega`):** cubrimientos abiertos de conjuntos de medida nula con calibre determinista `(1/2) sSup {r ∈ (0, 1] | (t - r, t + r) ⊆ G(⌊|f(t)|⌋)}`.
   - **TFC II universal (`TINT-THM-00070`, `none`):** conjunto excepcional numerable con calibre determinista (`Nat.find` / `sSup`) y lema del tridente (`TINT-LEM-00017`), sin elección.
   - **Rescate de C12 (`TINT-COR-00023`, `AC_omega`):** rescata `F'_{α,β}` (`sin 1`, `1 < α ≤ β`), `G'` singular en Cantor (`0`) y `harmonicStaircase` (`1 - TINT_LEM_00011_ln 2`, mediante colas alternadas `altTail k` y `TINT_THM_00010_ftc2`, sin `Summable`/`tsum`), verificando que las tres quedan fuera de `L¹([0, 1], λ₁)`.
   - **TFC I c.t.p. y medibilidad (`TINT-THM-00071`, `AC_omega`):** vía `TINT-LEM-00018` (Henstock–Saks) y `TINT-COR-00015` (Vitali `5r` en dimensión `1`) más `extLimInf` de cocientes incrementales continuos.
   - **No absolutidad y ruptura de `BV`/`AC` (`TINT-CEX-00036`, `AC_omega`):** `|harmonicStaircase|` diverge vía suma diádica `n / 4 ≤ ∑_{k=0}^{2^n-1} 1/(k+2)`; `|F'_{2,2}|` falla por `TINT-THM-00029` (convergencia monótona) contra `TINT-CEX-00030`; la primitiva indefinida de `F'_{2,2}` coincide con `F_{2,2}` y queda fuera de `BV([0, 1])` y `AC([0, 1])`.
4. **Axiomas metateóricos (`#print axioms`):** las `38` declaraciones de `Chapter13/` dependen únicamente de `[propext, Classical.choice, Quot.sound]` (`Classical.choice` puramente metateórico por `ℝ` de Mathlib).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2275` trabajos), `Audit.lean` (`TOTAL=919`, `C13_COUNT=27`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `AC_LEAKS_C13=0`, `C01_C12_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `28df6b336a2bc826fe7be97236d85d93c41fcac3`, run [`52005827458`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52005827458) (`2m08s`, `2026-12-26`).
- **Fase 2/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2277` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `WITH_AX=913`, `ZERO_AX=17`, `TOTAL=930`, `C13_COUNT=38`, `C13_P2_COUNT=11`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `AC_LEAKS_C13=0`, `C13_BOM=0`, `C13_CRLF=0`, `C01_C12_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 2/2 (remoto, `Lean CI`):** **`PASS`** — commit `0bfa232c738f9de84b66371624075a9e4d55c0a6`, run [`52013331433`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52013331433) (`2m54s`, `2026-12-26`).
- **Cierre oficial (`v0.14.0`):** **`PASS` / `closed v1.0.0`** — cotejo semántico independiente línea a línea aprobado por A. Peña (`15/15` nodos, `38` declaraciones en `pass`, `0` notas de alcance pendientes, `11 none + 4 AC_omega + 0 AC + 0 DC`, `DQA-17` y `DQA-18` verificados); release [`v0.14.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.14.0) publicada sobre `main` sin modificar ningún archivo `.lean` ni los pines (`LEAN_AND_PIN_DIFF_EXIT=0`).
