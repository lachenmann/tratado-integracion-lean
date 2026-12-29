# TINT-LEAN-0016 — Formalización Lean 4 del Capítulo 15 (Fase 1/2: `12/19` nodos, `proof-review v0.1.0`)

- **unit-id:** `TINT-LEAN-0016`
- **source-unit:** `TINT-C15 v1.0.0` (cerrado en bóveda — `15 de 20 — 75,0 %`; `19` nodos propios)
- **status:** `proof-review` (`12/19` nodos de C15 en `proof-review`; Fase 2/2 pendiente para §§15.5–15.6)
- **version:** `0.1.0`
- **date:** `2026-12-28`
- **scope:** Capítulo 15 — **Fase 1 de 2** (§§15.2–15.4: **`12/19` nodos**, `30` declaraciones auditadas — reparto exacto **`7 none + 5 AC_omega + 0 AC + 0 DC`**; acumulado Capítulos 1–15: **`303/310` nodos / `993` declaraciones**: `291` en `pass` + `12` en `proof-review`)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **base-release:** [`v0.15.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.15.0) (sin tag ni release `v0.16.0` todavía; pendiente Fase 2/2 y revisión autoral)

## 1. Módulos de `Chapter15/` en Fase 1/2 (`12/19` nodos, `30` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C15`) | Declaraciones auditadas | `choice-use` | SHA-256 |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter15/DaniellElementary.lean` | §15.2 | `TINT-DEF-00056`, `TINT-PRO-00066`, `TINT-EXA-00008`, `TINT-CEX-00037` (`4`) | `10` | `none` (`4/4` nodos; `0` `AC` pleno, `0` `DC`) | `b4c9583ed3070ca9a3c1dd2b79a8b140023009bcf8c97aeddf1611eb962d3abf` |
| `TratadoIntegracion/Chapter15/DaniellExtension.lean` | §§15.3–15.4 | `TINT-DEF-00057`, `TINT-PRO-00067`, `TINT-LEM-00021`, `TINT-DEF-00058`, `TINT-PRO-00068`, `TINT-THM-00080`, `TINT-THM-00081`, `TINT-COR-00026` (`8`) | `20` | `3 none + 5 AC_omega` (`0` `AC` pleno, `0` `DC`) | `d67a1c16d02cf565e5f0d6486aa657899a33a158faecf3cc9501f597a8504eb4` |
| **Total Fase 1/2 (`TINT-LEAN-0016 v0.1.0`)** | **§§15.2–15.4** | **`12/19` nodos (`proof-review`)** | **`30` declaraciones** | **`7 none + 5 AC_omega + 0 AC + 0 DC`** | — |

### Declaraciones públicas auditadas (`30`)

- **`DaniellElementary.lean` (`10`, `choice-use: none`):**
  - `TINT-DEF-00056` (`none`): `TINT_DEF_00056_ElementaryLattice`, `TINT_DEF_00056_DaniellSystem`.
  - `TINT-PRO-00066` (`none`): `TINT_PRO_00066_lattice_equiv`, `TINT_PRO_00066_mono_triangle_modular`, `TINT_PRO_00066_d3_equivalences`.
  - `TINT-EXA-00008` (`none`): `TINT_EXA_00008_ccRn_riemann`, `TINT_EXA_00008_stepHalfOpen`, `TINT_EXA_00008_dirac_and_weighted`, `TINT_EXA_00008_lebesgue_model`.
  - `TINT-CEX-00037` (`none`): `TINT_CEX_00037_d3_essential`.
- **`DaniellExtension.lean` (`20`, `3 none + 5 AC_omega`):**
  - `TINT-DEF-00057` (`none`): `TINT_DEF_00057_UpCone`, `TINT_DEF_00057_DownCone`, `TINT_DEF_00057_upIntegral`, `TINT_DEF_00057_downIntegral`.
  - `TINT-PRO-00067` (`none`): `TINT_PRO_00067_upCone_props`, `TINT_PRO_00067_downCone_props`.
  - `TINT-LEM-00021` (`AC_omega`): `TINT_LEM_00021_upCone_monotone_closed`.
  - `TINT-DEF-00058` (`none`): `TINT_DEF_00058_upperIntegral`, `TINT_DEF_00058_lowerIntegral`, `TINT_DEF_00058_DaniellL1`, `TINT_DEF_00058_daniellIntegral`, `TINT_DEF_00058_IsDaniellNull`, `TINT_DEF_00058_DaniellAE`.
  - `TINT-PRO-00068` (`AC_omega`): `TINT_PRO_00068_upper_lower_and_null_props`.
  - `TINT-THM-00080` (`AC_omega`): `TINT_THM_00080_sandwich_lattice_density`.
  - `TINT-THM-00081` (`AC_omega`): `TINT_THM_00081_daniell_mct`.
  - `TINT-COR-00026` (`AC_omega`): `TINT_COR_00026_DaniellL1Quot`, `TINT_COR_00026_daniell_fatou`, `TINT_COR_00026_daniell_dct`, `TINT_COR_00026_daniell_riesz_fischer`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-18`)

1. **Aislamiento fundacional absoluto (`DQA-18`):**
   - Cero imports directos y cero imports transitivos de `Chapter5/RegularityVitali.lean` en ambos módulos de `Chapter15/` (`AC_LEAKS_C15=0`).
   - En `TINT_EXA_00008_ccRn_riemann` se define `suppN` y `CcRn` de modo definicionalmente idéntico a `TINT_DEF_00036_supportN` y `TINT_DEF_00036_IsCcRn`, evitando importar la cadena del Cap. 7/8 que arrastra transitivamente el Cap. 5; la continuidad uniforme y el lema de Dini en cajas compactas de `ℝⁿ` se demuestran directamente mediante Heine–Borel (`TINT_THM_00023_heine_borel_box`, `none`) y el criterio de Darboux (`TINT_PRO_00016_darboux_criterion`, `none`).
   - En `TINT_EXA_00008_stepHalfOpen` se formaliza la demostración fiel a `TINT-C15 v1.0.0` con normalización disjunta de funciones escalonadas semiabiertas y el envolvente semiabierto `G_k` junto con la intersección decreciente de compactos `C_m = ⋂_{k ≤ m} F_k`.
   - En `TINT_THM_00080_sandwich_lattice_density` se respeta el orden exacto de `TINT-C15 v1.0.0`: primero sándwich funcional, invariancia `I`-c.t.p., estabilidad bajo `α f`, `f⁺`, `f⁻`, `|f|`, a continuación finitud `I`-c.t.p. vía `TINT-PRO-00068`(4)(c), y solo después la linealidad de `f +_I g`, el cierre reticular (`max`, `min`) y la densidad de `ℰ` en `ℒ¹(I)`.
   - En `TINT_COR_00026_daniell_riesz_fischer` se construye el espacio de Banach real `L¹(I) := ℒ¹(I) / ~_I` sobre nuestra estructura propia `TINT_DEF_00035_RealNormedSpace` (`Chapter8/RealPowersLp.lean`), certificando completitud de Banach, densidad de `[ℰ]` y extracción de subsucesión rápida convergente `I`-c.t.p.
2. **Cero atajos (incluso en docstrings y comentarios):** `0` marcadores incompletos, `0` axiomas nuevos, `0` APIs externas prohibidas (`STATIC_ERRORS=0`, `C15_RAW_ERRORS=0`).
3. **Axiomas metateóricos (`#print axioms`):** las `30` declaraciones de `Chapter15/` dependen únicamente de `[propext, Classical.choice, Quot.sound]` (`Classical.choice` puramente metateórico por `ℝ` de Mathlib).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2284` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `TOTAL=993`, `WITH_AX=976`, `ZERO_AX=17`, `C15_COUNT=30`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `C15_RAW_ERRORS=0`, `AC_LEAKS_C15=0`, `BOM_BAD=0`, `CRLF_BAD=0`, `C01_C14_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `5a1a776c76ec2a7780f1d13062dda67e169c4cdf`, run [`52448887706`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52448887706) (`2m28s`, `2026-12-28`).
