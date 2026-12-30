# TINT-LEAN-0017 — Formalización Lean 4 del Capítulo 16 (`17/17` nodos, `closed v1.0.0` / `v0.17.0`)

- **unit-id:** `TINT-LEAN-0017`
- **source-unit:** `TINT-C16 v1.0.0` (cerrado en bóveda — `16 de 20 — 80,0 %`; `17` nodos propios; Tomo III, Parte V)
- **status:** `closed` (`17/17` nodos de C16 en `pass`; `0` en `proof-review`)
- **verdict:** `PASS TOTAL` (cotejo semántico línea a línea aprobado por A. Peña; compilación local, auditoría metateórica, escaneos estáticos y `Lean CI` en `PASS`)
- **version:** `1.0.0`
- **date:** `2026-12-30`
- **scope:** Capítulo 16 completo (**Fase 1/2 + Fase 2/2**, §§16.2–16.6: **`17/17` nodos**, **`69` declaraciones auditadas** — reparto exacto **`7 none + 2 AC_omega + 8 DC + 0 AC`**; acumulado Capítulos 1–16 al **100 %**: **`327/327` nodos en `pass` / `1 084` declaraciones auditadas**, `0` en `proof-review`)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **release:** [`v0.17.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.17.0) (tag anotado apuntando exactamente al commit de código certificado `9e7671747b7283ee69de53142e71f3f684406e49`; release previa: [`v0.16.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.16.0))

## 1. Módulos de `Chapter16/` (`17/17` nodos, `69` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C16`) | Declaraciones auditadas | `choice-use` | SHA-256 |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter16/LCHTopologyUrysohn.lean` | §16.2 | `TINT-DEF-00060`, `TINT-PRO-00070`, `TINT-LEM-00023`, `TINT-PRO-00071` (`4`) | `20` | `2 none + 2 DC` (`0` `AC` pleno) | `d971bf51ac42f730c30aadf8ebe7321cd9cf20eba8ca1ac84aad66e5b30c12c9` |
| `TratadoIntegracion/Chapter16/RadonMeasures.lean` | §16.3 | `TINT-DEF-00061`, `TINT-PRO-00072`, `TINT-THM-00085`, `TINT-CEX-00039` (`4`) | `14` | `2 none + 2 AC_omega` (`0` `AC` pleno, `0` `DC`) | `c5f37a50d3e981381d8d5bcce5eb348f6496aff9c080d499dab63ca9c802ae11` |
| `TratadoIntegracion/Chapter16/RieszMarkovKakutani.lean` | §§16.4–16.5 | `TINT-THM-00086`, `TINT-PRO-00073`, `TINT-THM-00087`, `TINT-THM-00088` (`4`) | `15` | `4 DC` (`0` `AC` pleno) | `b9ca607b17cc46ca2dbf59bf54f0b0fb2a1fab1e874fa54c4fe881565a02c30d` |
| `TratadoIntegracion/Chapter16/C0DualityRiesz1909.lean` | §16.6 | `TINT-DEF-00062`, `TINT-PRO-00074`, `TINT-PRO-00075`, `TINT-THM-00089`, `TINT-COR-00027` (`5`) | `20` | `3 none + 2 DC` (`0` `AC` pleno) | `c1b26f3031ebaad7fd9a2bbced46aa85dbb37cae8ac7686c0719401e22174297` |
| **Total Capítulo 16 (`TINT-LEAN-0017 v1.0.0`)** | **§§16.2–16.6** | **`17/17` nodos (`pass`)** | **`69` declaraciones** | **`7 none + 2 AC_omega + 8 DC + 0 AC`** | — |

### Declaraciones públicas auditadas (`69`)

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
- **`RieszMarkovKakutani.lean` (`15`, `4 DC`):**
  - `TINT-THM-00086` (`DC`): `TINT_THM_00086_IsPositiveCcFunctional`, `TINT_THM_00086_rmkOpenVal`, `TINT_THM_00086_rmkOuter`, `TINT_THM_00086_rmkCompleteSigma`, `TINT_THM_00086_rmkCompleteMeasure`, `TINT_THM_00086_rmkBorelMeasure`, `TINT_THM_00086_rmk_positive_representation`.
  - `TINT-PRO-00073` (`DC`): `TINT_PRO_00073_ccLattice`, `TINT_PRO_00073_local_bound_and_daniell`, `TINT_PRO_00073_daniellSystemOfPosCc`, `TINT_PRO_00073_daniell_rmk_coupling`, `TINT_PRO_00073_secondCountable_identity`.
  - `TINT-THM-00087` (`DC`): `TINT_THM_00087_cc_dense_Lp`.
  - `TINT-THM-00088` (`DC`): `TINT_THM_00088_IsContinuousOnSubspace`, `TINT_THM_00088_lusin_lch`.
- **`C0DualityRiesz1909.lean` (`20`, `3 none + 2 DC`):**
  - `TINT-DEF-00062` (`none`): `TINT_DEF_00062_IsC0`, `TINT_DEF_00062_C0Space`, `TINT_DEF_00062_supNorm`, `TINT_DEF_00062_IsC0Pos`.
  - `TINT-PRO-00074` (`none`): `TINT_PRO_00074_c0_normedSpace`, `TINT_PRO_00074_c0_banach_lattice_and_cc_dense`.
  - `TINT-PRO-00075` (`none`): `TINT_PRO_00075_IsBoundedC0Functional`, `TINT_PRO_00075_opNorm`, `TINT_PRO_00075_posPartOnCone`, `TINT_PRO_00075_posPartFunc`, `TINT_PRO_00075_negPartFunc`, `TINT_PRO_00075_jordan_functional_decomp`.
  - `TINT-THM-00089` (`DC`): `TINT_THM_00089_MrSpace`, `TINT_THM_00089_rieszOp`, `TINT_THM_00089_Mr_banach_and_jordan_char`, `TINT_THM_00089_riesz_markov_kakutani_C0`.
  - `TINT-COR-00027` (`DC`): `TINT_COR_00027_IccTop`, `TINT_COR_00027_IsNBV`, `TINT_COR_00027_nbvOfMeasure`, `TINT_COR_00027_riesz_1909_Icc`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-08` / `DQA-18`)

1. **Infraestructura topológica propia y autocontenida:** `LCHTopologyUrysohn.lean` define `TINT_DEF_00060_TopSpace` y toda la teoría LCH, el lema de separación continua por familia diádica sobre `Fin (2^n + 1)` (`TINT-LEM-00023`, `DC`) y las particiones continuas de la unidad (`TINT-PRO-00071`, `DC`) sin importar ningún módulo de topología de Mathlib (`Mathlib.Topology.*` alcanzables desde `LCHTopologyUrysohn.lean` = `[]`).
2. **Aislamiento fundacional absoluto (`DQA-18`):** cero imports directos y cero imports transitivos de `Chapter5/RegularityVitali.lean` ni de `Chapter7/ProductMeasure.lean` en los cuatro módulos de `Chapter16/` (`AC_LEAKS_C16=0`).
   - En `RieszMarkovKakutani.lean`, tanto la aproximación por funciones simples en `ℒ^p(μ)` (`TINT-THM-00087`) como el lema de Egorov local y la serie telescópica truncada de extensión continua sobre `cl(V)` (`TINT-THM-00088`, sin teorema de extensión externo) se prueban directamente sin importar `Chapter8/DensitySeparability.lean` ni `Chapter8/ConvergenceModesLusin.lean`.
   - En `C0DualityRiesz1909.lean`, la descomposición de Jordan de funcionales en `C_0(X)^*` (`TINT-PRO-00075`), la completitud e isometría `M_r(X) ≅ C_0(X)^*` (`TINT-THM-00089`) y el teorema clásico de F. Riesz (1909) sobre `C([a, b])` con la integral de Riemann–Stieltjes (`TINT-COR-00027`) se demuestran directamente sobre `Chapter3/RiemannStieltjes.lean` y `Chapter11/JordanBanachComplex.lean`, sin importar `Chapter11/LebesgueStieltjesBridge.lean`.
3. **Cero atajos (incluso en docstrings y comentarios):** `STATIC_ERRORS=0`, `C16_RAW_ERRORS=0`, `AC_LEAKS_C16=0`, `C01_C15_AND_PHASE1_DIFF_EXIT=0`, `LEAN_SRC_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
4. **Axiomas metateóricos (`#print axioms`):** las `69` declaraciones de `Chapter16/` (`1 084` totales en `Audit.lean`) dependen únicamente de `[propext, Classical.choice, Quot.sound]` (`SORRY_AX=0`, `BAD=0`).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (remoto, `Lean CI`):** **`PASS`** — commit `fe2753f8f128744dc747a5d19ffa42feb246b98f`, run [`52638965028`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52638965028) (`2m12s`, `2026-12-29`).
- **Fase 2/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `3158` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `TOTAL=1084`, `WITH_AX=1061`, `ZERO_AX=23`, `C16_COUNT=69`, `SORRY_AX=0`, `BAD=0`), `STATIC_ERRORS=0`, `C16_RAW_ERRORS=0`, `AC_LEAKS_C16=0`, `C16_BOM_BAD=0`, `C16_CRLF_BAD=0`, `C01_C15_AND_PHASE1_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 2/2 (remoto, `Lean CI`):** **`PASS`** — commit certificado `9e7671747b7283ee69de53142e71f3f684406e49`, run [`52648412524`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/52648412524) (`2m43s`, `2026-12-30`).
- **Release pública:** [`v0.17.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.17.0) (tag anotado sobre `9e7671747b7283ee69de53142e71f3f684406e49`, `LEAN_SRC_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`).

## 7. Cotejo semántico línea a línea (`PASS TOTAL`, `17/17`)

El cotejo semántico línea a línea de los cuatro módulos de `TratadoIntegracion/Chapter16/` (`17/17` nodos de `TINT-C16 v1.0.0`, `69` declaraciones auditadas) ha sido aprobado en **`PASS TOTAL`** por A. Peña (`0` bloqueantes, `0` discrepancias semánticas, `0` atajos externos, `AC_LEAKS_C16=0`), dejando constancia de cuatro notas transparentes de alcance:

1. **Topología LCH autocontenida (`LCHTopologyUrysohn.lean`):** toda la topología de espacios localmente compactos de Hausdorff, el lema de separación continua por familia diádica (`TINT-LEM-00023`) y las particiones continuas de la unidad (`TINT-PRO-00071`) se formulan y prueban sobre nuestra estructura propia `TINT_DEF_00060_TopSpace` sin importar `Mathlib.Topology.*` (`0` módulos de topología de Mathlib alcanzables desde `LCHTopologyUrysohn.lean`).
2. **Hipótesis explícita `[Nonempty X]` en `TINT-THM-00085` y `TINT-PRO-00073(3)`:** la exhaustación precompacta numerable `W_m` de un espacio LCH segundo-numerable (`TINT_THM_00085_secondCountable_exhaustion`, `_secondCountable_auto_radon`) y la identificación completa segundo-numerable RMK–Daniell–Stone (`TINT_PRO_00073_secondCountable_identity`) fijan explícitamente `[Nonempty X]` para indexar la base precompacta no vacía sobre `ℕ`, en concordancia con la hipótesis implícita de espacio topológico no vacío del manuscrito (el caso vacío es trivial).
3. **Densidad de $C_c(X)$ en representantes $\mathcal{L}^p(\mu)$ (`TINT-THM-00087`):** `TINT_THM_00087_cc_dense_Lp` enuncia y certifica la densidad de $C_c(X)$ en el espacio de representantes `TINT_DEF_00034_InLp μ (.fin p hp)` con respecto a la seminorma `TINT_DEF_00034_lpNorm` (equivalente inmediatamente a la densidad en el cociente normado $L^p(\mu) = \mathcal{L}^p(\mu)/\sim_\mu$ vía la proyección canónica), evitando importar `Chapter8/DensitySeparability.lean` para preservar `AC_LEAKS_C16=0`.
4. **Unicidad y sobreyectividad en $[a, b]$ sin `LebesgueStieltjesBridge` (`TINT-COR-00027`):** `TINT_COR_00027_riesz_1909_Icc` demuestra la correspondencia isométrica $M([a, b], \mathcal{B}([a, b])) \cong NBV([a, b])$ y $C([a, b])^* \cong NBV([a, b])$ directamente sobre `Chapter3/RiemannStieltjes.lean` y `Chapter11/JordanBanachComplex.lean`, certificando la recuperación puntual $\alpha_\nu(x) = \alpha(x)$ en $(a, b)$ mediante aproximación continua por rampas $\varphi_n \downarrow \mathbf{1}_{[a, x]}$, convergencia dominada (`TINT_THM_00031_dominated_convergence_real`) e integración por partes de Riemann–Stieltjes (`TINT_THM_00017_integration_by_parts`), manteniendo `AC_LEAKS_C16=0`.
