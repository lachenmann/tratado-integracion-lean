# TINT-LEAN-0015 — Formalización Lean 4 del Capítulo 14 (`14/14` nodos, `closed v1.0.0` / `pass` / `v0.15.0`)

- **unit-id:** `TINT-LEAN-0015`
- **source-unit:** `TINT-C14 v1.0.0` (cerrado en bóveda — `14 de 20 — 70,0 %`; `14` nodos propios)
- **status:** `closed` (`14/14` nodos en `pass`)
- **version:** `1.0.0`
- **date:** `2026-12-28`
- **scope:** Capítulo 14 completo — **Fases 1/2 y 2/2** (§§14.2–14.6: **`14/14` nodos**, `33` declaraciones auditadas — reparto exacto **`4 none + 10 AC_omega + 0 AC + 0 DC`**; **Tomos I y II completos al 100 % — Capítulos 1–14: `291/291` nodos / `963` declaraciones en `pass`, `0` en `proof-review`**)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **release:** [`v0.15.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.15.0) (base previa: [`v0.14.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.14.0))
- **independent-semantic-review:** **`PASS`** — cotejo semántico y fundacional independiente de los 4 módulos de `TratadoIntegracion/Chapter14/` (`14/14` nodos, `33` declaraciones) **APROBADO SIN HALLAZGOS BLOQUEANTES** y cierre formal autorizado por A. Peña (`4 none + 10 AC_omega + 0 AC + 0 DC`, `DQA-18` verificado, `AC_LEAKS_C14=0`, `STATIC_ERRORS=0`).

## 1. Módulos de `Chapter14/` (`14/14` nodos, `33` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C14`) | Declaraciones auditadas | `choice-use` | SHA-256 |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter14/AbsoluteHKLattice.lean` | §14.2 | `TINT-THM-00072`, `TINT-PRO-00065` (`2`) | `5` | `none` (`2/2` nodos; cero imports de medida de Lebesgue) | `a8162f772db255cd51acd68a19534fc0ad5bdcfc58945b4adb01ff75eec3722d` |
| `TratadoIntegracion/Chapter14/HKConvergenceLebesgue.lean` | §§14.3–14.4 | `TINT-THM-00073`, `TINT-COR-00024`, `TINT-THM-00074`, `TINT-THM-00075`, `TINT-THM-00076` (`5`) | `8` | `AC_omega` (`5/5` nodos; `0` `AC` pleno, `0` `DC`) | `eee126372af584e4a25cb94b7a714dffed90e640940aebe6bbfdeee90abc1f7f` |
| `TratadoIntegracion/Chapter14/HakeImproper.lean` | §14.5 | `TINT-THM-00077`, `TINT-COR-00025` (`2`) | `5` | `AC_omega` (`2/2` nodos; `0` `AC` pleno, `0` `DC`) | `6a7a5a41b0f5f1bf251a58acb9743eee0bf5b17fd59339ac121e0c7d37dcdf18` |
| `TratadoIntegracion/Chapter14/GrandUnification.lean` | §14.6 | `TINT-DEF-00055`, `TINT-LEM-00019`, `TINT-LEM-00020`, `TINT-THM-00078`, `TINT-THM-00079` (`5`) | `15` | `2 none + 3 AC_omega` (`0` `AC` pleno, `0` `DC`) | `c34ea8dee4a81a05e925cf890f218180987cddedca5b50cec013bd4342e70eba` |
| **Total Capítulo 14 (`TINT-LEAN-0015`)** | **§§14.2–14.6** | **`14/14` nodos (`pass`)** | **`33` declaraciones** | **`4 none + 10 AC_omega + 0 AC + 0 DC`** | — |

### Declaraciones públicas auditadas (`33`)

- **`AbsoluteHKLattice.lean` (`5`, `choice-use: none`):** `TINT_THM_00072_abs_hk_iff_bv`, `TINT_PRO_00065_HKAbs`, `TINT_PRO_00065_comparison`, `TINT_PRO_00065_lattice_max_min`, `TINT_PRO_00065_hkAbs_vector_lattice_seminorm`.
- **`HKConvergenceLebesgue.lean` (`8`, `choice-use: AC_omega`):** `TINT_THM_00073_hk_monotone_convergence_inc`, `TINT_THM_00073_hk_monotone_convergence_dec`, `TINT_COR_00024_hk_fatou_inf`, `TINT_COR_00024_hk_fatou_sup`, `TINT_THM_00074_hk_dominated_convergence`, `TINT_THM_00075_lebesgue_subset_hk`, `TINT_THM_00075_strict_chain`, `TINT_THM_00076_abs_hk_equiv_L1_bv_ac`.
- **`HakeImproper.lean` (`5`, `choice-use: AC_omega`):** `TINT_THM_00077_hake_right`, `TINT_THM_00077_hake_left`, `TINT_COR_00025_improper_lebesgue_right`, `TINT_COR_00025_improper_lebesgue_left`, `TINT_COR_00025_improper_lebesgue_interior`.
- **`GrandUnification.lean` (`15`, `2 none + 3 AC_omega`):**
  - `TINT-DEF-00055` (`none`): `TINT_DEF_00055_osc`, `TINT_DEF_00055_VBStar`, `TINT_DEF_00055_ACStar`, `TINT_DEF_00055_ACStar1`, `TINT_DEF_00055_ACGStar`, `TINT_DEF_00055_DenjoyStarIntegrable`, `TINT_DEF_00055_denjoyStarIntegral`.
  - `TINT-LEM-00019` (`none`): `TINT_LEM_00019_acStar_closure`, `TINT_LEM_00019_acStar_iff_acStar1_closed`.
  - `TINT-LEM-00020` (`AC_omega`): `TINT_LEM_00020_banach_zarecki_restricted`, `TINT_LEM_00020_hk_primitive_lusin_N`.
  - `TINT-THM-00078` (`AC_omega`): `TINT_THM_00078_perron_subset_hk`, `TINT_THM_00078_hk_subset_denjoyStar`.
  - `TINT-THM-00079` (`AC_omega`): `TINT_THM_00079_denjoyStar_subset_perron`, `TINT_THM_00079_grand_unification`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-18`)

1. **Aislamiento fundacional (`DQA-18`):**
   - `AbsoluteHKLattice.lean` importa exclusivamente `Chapter1`–`Chapter3` y `Chapter13` (`CousinGauge`, `HKIntegralBasic`): `0` imports de medida de Lebesgue (`100 % choice-use: none`).
   - Ningún módulo de `Chapter14/` importa directamente `Chapter5/RegularityVitali.lean` ni referencia `TINT_THM_00027_vitaliSet` ni `TINT_CEX_00019` (`AC_LEAKS_C14=0`). La presencia transitiva del módulo del Cap. 5 en el grafo de imports proviene exclusivamente de la cadena preexistente `Chapter12.AbsoluteObstruction → Chapter10.LebesgueFTC → Chapter9.LebesgueDifferentiation → Chapter7.ProductMeasure`.
   - En `TINT-LEM-00020` (§14.6.3) se utiliza el radio determinista $d(t) := \frac{1}{2}\sup\{r \in (0, 1] : (t - r, t + r) \subseteq U\} > 0$ sin `AC` pleno junto con el Corolario 9.2.5 (`TINT-COR-00015`, Vitali $5r$ en $\mathrm{AC}_\omega$), fiel a `TINT-C14 v1.0.0`.
2. **Cero atajos (incluso en docstrings y comentarios):** `0` `sorry`, `0` `admit`, `0` `axiom `, `0` `unsafe`, y `0` imports ni menciones literales de APIs prohibidas (`STATIC_ERRORS=0`).
3. **Fidelidad de prueba y notas transparentes de alcance:**
   - **`TINT_THM_00072` / `TINT_THM_00076`:** usan `TINT_DEF_00011_totalVar a b F`, definicionalmente igual a `TINT_DEF_00044_varCum a F b` por `rfl`, evitando importar `Chapter10/BoundedVariationLebesgue.lean` en el módulo `none` de §14.2.
   - **`TINT_COR_00024`:** incluye la hipótesis explícita `hfin` de acotación superior/inferior puntual c.t.p. de los ínfimos/supremos de cola para representar finitud real en `ℝ` (en el teorema de convergencia dominada `TINT_THM_00074`, `hfin` se deduce automáticamente de las cotas `g, h`).
   - **`TINT_THM_00075`:** escalera completa de 5 pasos (`[u, v] → (u, v) → abierto U vía componentes conexas indexadas por Encodable.decode ℚ → G_δ → medible E vía lebesgue1D_open_cover_of_finite → simple nn → L¹ ≥ 0 → L¹`) más testigos explícitos de Dirichlet (`1_ℚ`) y reescalado afín de `F'_{2,2}`.
   - **`TINT_THM_00077` / `TINT_COR_00025`:** teorema de Hake en ambos extremos (`b⁻` y `a⁺`) y absorción de integrales impropias de Lebesgue en extremo derecho, izquierdo y punto interior `c ∈ (a, b)`.
   - **`TINT_DEF_00055` / `TINT_LEM_00019` / `TINT_LEM_00020` / `TINT_THM_00078` / `TINT_THM_00079`:** equivalencia `AC_*(K) ↔ AC_*^{(1)}(K)` en compactos `K ⊆ [a, b]` cubriendo explícitamente `K = ∅` y `K = {x₀}`; propiedad `(N)` de Lusin y derivabilidad c.t.p. para `ACG_*` y primitivas `HK`; ciclo completo `𝒫 ⊆ ℋ𝒦 ⊆ 𝒟_* ⊆ 𝒫` (sin ordinales transfinitos ni categoría de Baire) con unicidad de la primitiva `ACG_*` salvo constante y gran unificación `ℛ([a, b]) ⊂neq ℒ¹([a, b]) ⊂neq ℋ𝒦([a, b]) = 𝒫([a, b]) = 𝒟_*([a, b])`.
4. **Axiomas metateóricos (`#print axioms`):** las `33` declaraciones de `Chapter14/` dependen únicamente de `[propext, Classical.choice, Quot.sound]` (`Classical.choice` puramente metateórico por `ℝ` de Mathlib).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2279` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `WITH_AX=926`, `ZERO_AX=17`, `TOTAL=943`, `C14_COUNT=13`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `AC_LEAKS_C14=0`, `BOM_BAD=0`, `CRLF_BAD=0` en `Chapter14/`, `C01_C13_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `28b8af89b8de1de466ea0d77ece52bfc986e7b56`, run [`52205968406`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52205968406) (`2m41s`, `2026-12-28`).
- **Fase 2/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2282` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `WITH_AX=946`, `ZERO_AX=17`, `TOTAL=963`, `C14_COUNT=33`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `AC_LEAKS_C14=0`, `BOM_BAD=0`, `CRLF_BAD=0` en `Chapter14/`, `C01_C13_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 2/2 (remoto, `Lean CI`):** **`PASS`** — commit `8cd3b2da5272a61f2f8ca221cd04ea445d8f322d`, run [`52408082568`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52408082568) (`3m25s`, `2026-12-28`).
- **Cierre oficial (`v0.15.0`):** **`PASS` / `closed v1.0.0`** — cotejo semántico y fundacional independiente aprobado sin hallazgos bloqueantes por A. Peña (`14/14` nodos, `33` declaraciones en `pass`, `4 none + 10 AC_omega + 0 AC + 0 DC`, `DQA-18` verificado; **Tomos I y II completos al 100 %: `291/291` nodos / `963` declaraciones en `pass`**); release [`v0.15.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.15.0) publicada sobre `main` sin modificar ningún archivo `.lean` ni los pines (`LEAN_AND_PIN_DIFF_EXIT=0`).
