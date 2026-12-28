# TINT-LEAN-0015 — Formalización Lean 4 del Capítulo 14 (Fase 1/2: `7/14` nodos, `proof-review`)

- **unit-id:** `TINT-LEAN-0015`
- **source-unit:** `TINT-C14` (`proof-review v0.1.0` en bóveda: `14` nodos propios; ver nota editorial abajo)
- **status:** `proof-review`
- **version:** `0.1.0`
- **date:** `2026-12-27`
- **scope:** Capítulo 14 — **Fase 1/2** (§§14.2–14.4: **`7/14` nodos**, `13` declaraciones auditadas — reparto exacto `2 none + 5 AC_omega + 0 AC + 0 DC`; **`284/291` nodos acumulados / `943` declaraciones** en el repositorio: **`277` en `pass`, `7` en `proof-review`**)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **base-release:** [`v0.14.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.14.0) (sin tag ni release `v0.15.0` hasta completar Fase 2/2 y cotejo semántico)

## 1. Módulos de Fase 1/2 (`7/14` nodos, `13` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C14`) | Declaraciones auditadas | `choice-use` |
| --- | --- | --- | ---: | --- |
| `TratadoIntegracion/Chapter14/AbsoluteHKLattice.lean` | §14.2 | `TINT-THM-00072`, `TINT-PRO-00065` (`2`) | `5` | `none` (`2/2` nodos; cero imports de medida de Lebesgue) |
| `TratadoIntegracion/Chapter14/HKConvergenceLebesgue.lean` | §§14.3–14.4 | `TINT-THM-00073`, `TINT-COR-00024`, `TINT-THM-00074`, `TINT-THM-00075`, `TINT-THM-00076` (`5`) | `8` | `AC_omega` (`5/5` nodos; `0` `AC` pleno, `0` `DC`) |
| **Subtotal Fase 1/2 (`TINT-LEAN-0015`)** | **§§14.2–14.4** | **`7/14` nodos** | **`13` declaraciones** | **`2 none + 5 AC_omega + 0 AC + 0 DC`** |

### Declaraciones públicas auditadas (`13`)

- **`AbsoluteHKLattice.lean` (`5`, `choice-use: none`):** `TINT_THM_00072_abs_hk_iff_bv`, `TINT_PRO_00065_HKAbs`, `TINT_PRO_00065_comparison`, `TINT_PRO_00065_lattice_max_min`, `TINT_PRO_00065_hkAbs_vector_lattice_seminorm`.
- **`HKConvergenceLebesgue.lean` (`8`, `choice-use: AC_omega`):** `TINT_THM_00073_hk_monotone_convergence_inc`, `TINT_THM_00073_hk_monotone_convergence_dec`, `TINT_COR_00024_hk_fatou_inf`, `TINT_COR_00024_hk_fatou_sup`, `TINT_THM_00074_hk_dominated_convergence`, `TINT_THM_00075_lebesgue_subset_hk`, `TINT_THM_00075_strict_chain`, `TINT_THM_00076_abs_hk_equiv_L1_bv_ac`.

## 2. Notas de diseño, fidelidad y alcance

1. **Aislamiento fundacional (`DQA-18`):**
   - `AbsoluteHKLattice.lean` importa exclusivamente `Chapter1`–`Chapter3` y `Chapter13` (`CousinGauge`, `HKIntegralBasic`): `0` imports de medida de Lebesgue (`100 % choice-use: none`).
   - `HKConvergenceLebesgue.lean` no importa directamente el módulo de Vitali del Cap. 5 ni referencia `TINT_THM_00027_vitaliSet` ni `TINT_CEX_00019` (`AC_LEAKS_C14=0`). La presencia transitiva del módulo del Cap. 5 en el grafo de imports proviene exclusivamente de la cadena preexistente `Chapter12.AbsoluteObstruction → Chapter10.LebesgueFTC → Chapter9.LebesgueDifferentiation → Chapter7.ProductMeasure`.
2. **Cero atajos (incluso en docstrings y comentarios):** `0` `sorry`, `0` `admit`, `0` `axiom `, `0` `unsafe`, y `0` imports ni menciones literales de APIs prohibidas (`STATIC_ERRORS=0`).
3. **Notas transparentes de alcance:**
   - **`TINT_THM_00072` / `TINT_THM_00076`:** usan `TINT_DEF_00011_totalVar a b F`, definicionalmente igual a `TINT_DEF_00044_varCum a F b` por `rfl`, evitando importar `Chapter10/BoundedVariationLebesgue.lean` en el módulo `none` de §14.2.
   - **`TINT_COR_00024`:** incluye la hipótesis explícita `hfin` de acotación superior/inferior puntual c.t.p. de los ínfimos/supremos de cola para representar finitud real en `ℝ` (en el teorema de convergencia dominada `TINT_THM_00074`, `hfin` se deduce automáticamente de las cotas `g, h`).
   - **`TINT_THM_00075`:** escalera completa de 5 pasos (`[u, v] → (u, v) → abierto U vía componentes conexas indexadas por Encodable.decode ℚ → G_δ → medible E vía lebesgue1D_open_cover_of_finite → simple nn → L¹ ≥ 0 → L¹`) más testigos explícitos de Dirichlet (`1_ℚ`) y reescalado afín de `F'_{2,2}`.
4. **Pendiente de Fase 2/2:** §§14.5–14.6 (`7` nodos restantes: `TINT-THM-00077`, `TINT-COR-00025`, `TINT-DEF-00055`, `TINT-LEM-00019`, `TINT-LEM-00020`, `TINT-THM-00078`, `TINT-THM-00079`).
5. **Nota editorial sobre bóveda:** en la bóveda, `TINT-C14` permanece actualmente en `versión: "0.1.0"`, `status: "proof-review"` (`PROJECT_STATUS.md` en `13 de 20 — 65,0 %`, `v13.1.1`). No se ha modificado el estado editorial del capítulo ni la barra de progreso.

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2279` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `WITH_AX=926`, `ZERO_AX=17`, `TOTAL=943`, `C14_COUNT=13`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0` (en `Chapter14/` y en código real de todo el repo), `AC_LEAKS_C14=0`, `BOM_BAD=0`, `CRLF_BAD=0` en `Chapter14/`, `C01_C13_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `28b8af89b8de1de466ea0d77ece52bfc986e7b56`, run [`52205968406`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52205968406) (`2m41s`, `2026-12-28`).
