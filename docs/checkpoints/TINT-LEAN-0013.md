# TINT-LEAN-0013 — Formalización Lean 4 del Capítulo 12 (`16/16` nodos, `pass` / `closed v1.0.0`)

- **unit-id:** `TINT-LEAN-0013`
- **source-unit:** `TINT-C12 v1.0.0` (cerrado en bóveda: `16` nodos propios)
- **status:** `pass`
- **version:** `1.0.0`
- **date:** `2026-12-26`
- **scope:** Capítulo 12 completo — Fase 1/2 (§12.2 y §§12.3.1–12.3.5: `8/16` nodos, `22` declaraciones) + Fase 2/2 (§12.3.6 y §§12.4–12.6: `+8/16` nodos, `+26` declaraciones) → **`16/16` nodos de `TINT-C12`**, `48` declaraciones auditadas (**`262/262` nodos / `892` declaraciones** en `pass`, paridad 100 % con `TINT-C01..C12`)
- **toolchain:** `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1` (`autoImplicit = false`, `warningAsError = true`)
- **release:** [`v0.13.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.13.0) (sucesora de [`v0.12.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.12.0))
- **semantic-review:** **`PASS`** — cotejo semántico línea a línea independiente aprobado por A. Peña (`16/16` nodos, `48` declaraciones, `0` notas de alcance pendientes, `7 none + 9 AC_omega + 0 AC + 0 DC`)

## 1. Módulos certificados (`16/16` nodos, `48` declaraciones auditadas)

| Módulo | Sección | Nodos (`TINT-C12`) | Declaraciones auditadas | `choice-use` |
| --- | --- | --- | ---: | --- |
| `TratadoIntegracion/Chapter12/AbsoluteObstruction.lean` | §12.2 | `TINT-THM-00065`, `TINT-EXA-00006`, `TINT-CEX-00033` (`3`) | `5` | `none` (`EXA-00006`); `AC_omega` sin `DC` (`THM-00065`, `CEX-00033`) |
| `TratadoIntegracion/Chapter12/ImproperLebesgue.lean` | §§12.3.1–12.3.5 | `TINT-DEF-00050`, `TINT-PRO-00056`, `TINT-CEX-00034`, `TINT-DEF-00051`, `TINT-PRO-00057` (`5`) | `17` | `AC_omega` sin `DC` (`0` `AC` pleno) |
| `TratadoIntegracion/Chapter12/CantorSingularDenjoy.lean` | §12.3.6, §12.4.1 | `TINT-CEX-00035`, `TINT-PRO-00058` (`2`) | `9` | `AC_omega` sin `DC` (`0` `AC` pleno) |
| `TratadoIntegracion/Chapter12/PerronIntegral.lean` | §12.4.2, §12.5 | `TINT-LEM-00016`, `TINT-DEF-00052`, `TINT-PRO-00059`, `TINT-THM-00066` (`4`) | `14` | `none` (`4/4` nodos; `TINT-THM-00066` certifica `ℛ([0, 1]) ⊂neq 𝒫([0, 1])` vía Volterra `TINT-THM-00021`) |
| `TratadoIntegracion/Chapter12/StraddleGauge.lean` | §12.6 | `TINT-LEM-00017`, `TINT-PRO-00060` (`2`) | `3` | `none` (sin `AC` pleno ni `DC`) |
| **Total (`TINT-LEAN-0013`)** | **§12.2–§12.6** | **`16/16` nodos** | **`48` declaraciones** | **`7 none + 9 AC_omega + 0 AC + 0 DC`** |

### Declaraciones públicas auditadas (`48`)

- **`AbsoluteObstruction.lean` (`5`):** `TINT_THM_00065_everywhere_deriv_equiv`, `TINT_THM_00065_absolute_integral_impossibility`, `TINT_EXA_00006_oscFamily`, `TINT_EXA_00006_oscFamilyDeriv`, `TINT_CEX_00033_oscFamily_classification`.
- **`ImproperLebesgue.lean` (`17`):** `TINT_DEF_00050_HasImproperLeft`, `_HasImproperRight`, `_HasImproperInf`, `_IsAbsConvLeft`, `_IsCondConvLeft`, `_IsAbsConvInf`, `_IsCondConvInf`, `TINT_PRO_00056_consistent_L1`, `_consistent_L1_inf`, `_nonneg_iff_L1`, `_linearity`, `_cauchy_criterion`, `TINT_CEX_00034_dirichlet_cond_conv`, `_harmonic_staircase_cond_conv`, `TINT_DEF_00051_IsLocallyL1At`, `_nonLocalL1Set`, `TINT_PRO_00057_nonLocalL1Set_props`.
- **`CantorSingularDenjoy.lean` (`9`):** `TINT_CEX_00035_kernel`, `_kernelDeriv`, `_cantorSingularFun`, `_cantorSingularDeriv`, `_uncountable_singularities`, `TINT_PRO_00058_cauchy_step`, `_linearInterp`, `_harnack_step`, `_finite_singular_set`.
- **`PerronIntegral.lean` (`14`):** `TINT_LEM_00016_dini_monotone_right`, `_dini_monotone`, `TINT_DEF_00052_IsMajorant`, `_IsMinorant`, `_upperPerron`, `_lowerPerron`, `_PerronIntegrable`, `_perronIntegral`, `TINT_PRO_00059_separation`, `_linearity_and_mono`, `_interval_additivity`, `_extends_riemann`, `TINT_THM_00066_perron_ftc`, `_strict_inclusion`.
- **`StraddleGauge.lean` (`3`):** `TINT_LEM_00017_straddle_lemma`, `TINT_PRO_00060_straddleGauge`, `_calibrated_riemann_sums`.

## 2. Notas de diseño, fidelidad y aislamiento (`DQA-18`)

1. **Aislamiento fundacional absoluto (`DQA-18`):** `0` imports ni menciones de `Chapter5/RegularityVitali.lean`, `TINT_THM_00027_vitaliSet` ni `TINT_CEX_00019` en todo `Chapter12/` (`AC_LEAKS_C12=0`). El lema local `vitali_caratheodory_upper_lsc` en `AbsoluteObstruction.lean` se construye sin `RegularityVitali`. Reparto exacto verificado: **`7 none + 9 AC_omega + 0 AC + 0 DC`**.
2. **Cero atajos (incluso en docstrings y comentarios):** `0` `sorry`, `0` `admit`, `0` `axiom `, `0` `unsafe`, y `0` imports ni menciones literales de módulos o APIs prohibidas (`STATIC_ERRORS=0`).
3. **Infraestructura propia reutilizada:** trigonometría (`TINT_DEF_00013_sin`, `TINT_DEF_00013_cos`, `TINT_PRO_00021_*` de `Chapter4/Volterra.lean`), potencias/logaritmo reales propios (`TINT_LEM_00011_exp`, `TINT_LEM_00011_ln`, `TINT_LEM_00011_rpow` de `Chapter8/RealPowersLp.lean`), medida e integral de Lebesgue propias (`Chapter5/`–`Chapter6/`), continuidad absoluta e integración por partes (`Chapter10/`), conjunto ternario de Cantor (`Chapter3/LebesgueVitaliCantor.lean`), y el testigo `TINT-THM-00021` (`TINT_DEF_00014_volterraDeriv`, `Chapter4/Volterra.lean`) para la inclusión estricta `ℛ([0, 1]) ⊂neq 𝒫([0, 1])` en `TINT-THM-00066`.
4. **Cotejo semántico independiente:** **`PASS`** (`16/16` nodos, `48` declaraciones, `0` notas de alcance pendientes, aprobado por A. Peña el `2026-12-26`).

## 3. Verificación local y remota (`CI`)

- **Fase 1/2 (`main`, `Lean CI`):** **`PASS`** — commit `07c1c6840d24120be297f9d85c517384d16f56ea`, run [`51916342422`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/51916342422) (`3m11s`, `2026-12-26`).
- **Fase 2/2 (local):** **`PASS`** — `lake build` (`BUILD_EXIT=0`, `2272` trabajos, `0` errores, `0` warnings con `warningAsError = true`), `lake env lean TratadoIntegracion/Audit.lean` (`AUDIT_EXIT=0`, `WITH_AX=875`, `ZERO_AX=17`, `TOTAL=892`, `C12_COUNT=48`, `BAD=0`, `SORRY_AX=0`), `STATIC_ERRORS=0`, `AC_LEAKS_C12=0`, `BOM=0`, `CRLF=0`, `C01_C11_DIFF_EXIT=0`, `PIN_DIFF_EXIT=0`.
- **Fase 2/2 (remoto, `Lean CI`):** **`PASS`** — commit `5cad0bc6c52c32918b9d53cf64252027e36316bd`, run [`51991049248`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/51991049248) (`2m41s`, `2026-12-26`).
- **Cierre oficial y release:** [`v0.13.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.13.0) (`0` cambios en `.lean` ni pines respecto a Fase 2/2; `LEAN_AND_PIN_DIFF_EXIT=0`).
