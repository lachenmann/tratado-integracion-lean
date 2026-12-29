# TINT-LEAN-0017 — Formalización Lean 4 del Capítulo 16 (Fase 1/2: `8/17` nodos, `proof-review`)

- **unit-id:** `TINT-LEAN-0017`
- **source-unit:** `TINT-C16 v1.0.0` (cerrado en bóveda — `16 de 20 — 80,0 %`; `17` nodos propios; Tomo III, Parte V)
- **status:** `proof-review` (Fase 1/2: `8/17` nodos en `proof-review`; Fase 2/2 pendiente: `9/17` nodos)
- **verdict:** `PENDING_REVIEW` (compilación local y auditoría metateórica `PASS`, pendiente de Fase 2/2 y cotejo semántico independiente)
- **version:** `0.1.0`
- **date:** `2026-12-29`
- **scope:** Capítulo 16, **Fase 1 de 2** (§§16.2–16.3: **`8/17` nodos**, **`34` declaraciones auditadas** — reparto exacto **`4 none + 2 AC_omega + 2 DC + 0 AC`**; acumulado Capítulos 1–16: **`310` `pass` + `8` `proof-review` = `318/327` nodos / `1049` declaraciones auditadas**)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **release:** pendiente (NO se crea tag ni release `v0.17.0` en Fase 1/2; base previa: [`v0.16.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.16.0))

## 1. Módulos de `Chapter16/` en Fase 1/2 (`8/17` nodos, `34` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C16`) | Declaraciones auditadas | `choice-use` | SHA-256 |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter16/LCHTopologyUrysohn.lean` | §16.2 | `TINT-DEF-00060`, `TINT-PRO-00070`, `TINT-LEM-00023`, `TINT-PRO-00071` (`4`) | `20` | `2 none + 2 DC` (`0` `AC` pleno) | `d971bf51ac42f730c30aadf8ebe7321cd9cf20eba8ca1ac84aad66e5b30c12c9` |
| `TratadoIntegracion/Chapter16/RadonMeasures.lean` | §16.3 | `TINT-DEF-00061`, `TINT-PRO-00072`, `TINT-THM-00085`, `TINT-CEX-00039` (`4`) | `14` | `2 none + 2 AC_omega` (`0` `AC` pleno, `0` `DC`) | `c5f37a50d3e981381d8d5bcce5eb348f6496aff9c080d499dab63ca9c802ae11` |
| **Subtotal Fase 1/2 (`TINT-LEAN-0017 v0.1.0`)** | **§§16.2–16.3** | **`8/17` nodos (`proof-review`)** | **`34` declaraciones** | **`4 none + 2 AC_omega + 2 DC + 0 AC`** | — |

### Declaraciones públicas auditadas (`34`)

- **`LCHTopologyUrysohn.lean` (`20`, `2 none + 2 DC`):**
  - `TINT-DEF-00060` (`none`): `TINT_DEF_00060_TopSpace`, `TINT_DEF_00060_IsClosed`, `TINT_DEF_00060_closure`, `TINT_DEF_00060_interior`, `TINT_DEF_00060_IsContinuousReal`, `TINT_DEF_00060_IsCompact`, `TINT_DEF_00060_IsHausdorff`, `TINT_DEF_00060_IsPrecompact`, `TINT_DEF_00060_IsLCH`, `TINT_DEF_00060_IsSigmaCompact`, `TINT_DEF_00060_IsSecondCountable`, `TINT_DEF_00060_supp`, `TINT_DEF_00060_IsCc`, `TINT_DEF_00060_CompactPrec`, `TINT_DEF_00060_PrecOpen`.
  - `TINT-PRO-00070` (`none`): `TINT_PRO_00070_compact_closed_and_extrema`, `TINT_PRO_00070_separate_compacts`, `TINT_PRO_00070_precompact_between`.
  - `TINT-LEM-00023` (`DC`): `TINT_LEM_00023_lch_urysohn`.
  - `TINT-PRO-00071` (`DC`): `TINT_PRO_00071_partition_of_unity`.
- **`RadonMeasures.lean` (`14`, `2 none + 2 AC_omega`):**
  - `TINT-DEF-00061` (`none`): `TINT_DEF_00061_borelSigmaTop`, `TINT_DEF_00061_IsOuterRegular`, `TINT_DEF_00061_IsInnerRegular`, `TINT_DEF_00061_IsRadonMeasure`, `TINT_DEF_00061_IsSignedRadon`.
  - `TINT-PRO-00072` (`none`): `TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite`, `TINT_PRO_00072_topological_dini`, `TINT_PRO_00072_cc_daniell_stone_bridge`.
  - `TINT-THM-00085` (`AC_omega`): `TINT_THM_00085_secondCountable_exhaustion`, `TINT_THM_00085_secondCountable_auto_radon`.
  - `TINT-CEX-00039` (`AC_omega`): `TINT_CEX_00039_prodDiscTop`, `TINT_CEX_00039_fiberMeasureVal`, `TINT_CEX_00039_fiberMeasure`, `TINT_CEX_00039_inner_regularity_fails_non_sigmaCompact`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-08` / `DQA-18`)

1. **Infraestructura topológica propia y autocontenida:** `LCHTopologyUrysohn.lean` define `TINT_DEF_00060_TopSpace` y toda la teoría LCH, el lema de separación continua por familia diádica sobre `Fin (2^n + 1)` (`TINT-LEM-00023`, `DC`) y las particiones continuas de la unidad (`TINT-PRO-00071`, `DC`) sin importar ningún módulo de topología de Mathlib (`Mathlib.Topology.*` alcanzables desde `LCHTopologyUrysohn.lean` = `[]`).
2. **Aislamiento fundacional absoluto (`DQA-18`):** cero imports directos y cero imports transitivos de `Chapter5/RegularityVitali.lean` ni de `Chapter7/ProductMeasure.lean` en ambos módulos de `Chapter16/` (`AC_LEAKS_C16=0`).
   - En `TINT-THM-00085` la automaticidad de Radon en espacios LCH segundo-numerables se demuestra enteramente en `AC_omega` mediante la exhaustación precompacta `cl(W_m) ⊆ W_{m+1}` y la `σ`-álgebra de conjuntos aproximables `F ⊆ E ⊆ U` sobre restricciones finitas `μ_m`, sin usar separación continua ni `DC`.
   - En `TINT-CEX-00039` la regularidad exterior e interior de `λ₁` sobre `ℝ` se demuestra directamente a partir de `TINT_DEF_00022_lebesgueOuterVal` (`Chapter5/LebesgueMeasure.lean`), Heine–Borel (`TINT_THM_00023_heine_borel_box`) y la no numerabilidad de Cantor (`TINT_COR_00006_cantor`), certificando que `X = ℝ × ℝ_disc` es LCH no `σ`-compacto ni segundo-numerable y que `μ` es medida de Radon cuya regularidad interior fracasa en `E = {0} × ℝ` (`μ(E) = +∞`, `μ(K) = 0` para todo compacto `K ⊆ E`).
3. **Cero atajos (incluso en docstrings y comentarios):** `STATIC_ERRORS=0`, `C16_RAW_ERRORS=0`, `AC_LEAKS_C16=0`, `C01_C15_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`, `V017_TAGS_COUNT=0`.
4. **Axiomas metateóricos (`#print axioms`):** las `34` declaraciones de `Chapter16/` (Fase 1/2) dependen únicamente de `[propext, Classical.choice, Quot.sound]` (`SORRY_AX=0`, `BAD=0`).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `3156` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `TOTAL=1049`, `WITH_AX=1026`, `ZERO_AX=23`, `C16_COUNT=34`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `C16_RAW_ERRORS=0`, `AC_LEAKS_C16=0`, `C16_BOM_BAD=0`, `C16_CRLF_BAD=0`, `C01_C15_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`, `V017_TAGS_COUNT=0`.
- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `fe2753f8f128744dc747a5d19ffa42feb246b98f`, run [`52638965028`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52638965028) (`2m12s`, `2026-12-29`).
