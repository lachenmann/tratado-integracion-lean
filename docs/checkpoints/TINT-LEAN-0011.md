---
checkpoint-id: "TINT-LEAN-0011"
project-id: "TINT"
treatise-unit: "TINT-C10"
treatise-version: "1.0.0"
phase: "Fase 1/2 (Secciones 10.2–10.3 — variación acotada BV, T_f' = |f'| vía Fubini 1915 y escalera de Cantor–Lebesgue)"
version: "0.1.0"
status: "proof-review"
date: "2026-12-21"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-chapter: 7
nodes-total-chapter: 20
nodes-accumulated: 217
nodes-target-total: 230
declarations-in-chapter: 19
declarations-accumulated: 774
---

# `TINT-LEAN-0011` — Capítulo 10, Fase 1/2 (§§10.2–10.3) — `proof-review v0.1.0`

Formalización en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes de Mathlib, y **100 % libre de `AC` pleno y de `DC`**) de los **7 primeros nodos** de los 20 del Capítulo 10 (`TINT-C10 v1.0.0 — CLOSED`): **`7/20` nodos C10**, **`217/230` nodos acumulados**, **`19` declaraciones nuevas / `774` acumuladas**.

> **Estado:** **`proof-review` (`v0.1.0`, Fase 1/2)** — Pendiente Fase 2/2 (§§10.4–10.6, `13` nodos restantes). Sin tag ni release `v0.11.0`.

## 1. Módulos y cobertura (`7/20` nodos C10 · `19` declaraciones nuevas · `774` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter10/BoundedVariationLebesgue.lean` | 1/2 (§10.2) | `TINT-DEF-00044`, `TINT-PRO-00049`, `TINT-THM-00054`, `TINT-CEX-00027` | 12 | `3` `none` + `1` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter10/CantorStaircase.lean` | 1/2 (§10.3) | `TINT-EXA-00005`, `TINT-PRO-00050`, `TINT-CEX-00028` | 7 | `2` `none` + `1` `AC_omega` | `proof-review` |
| **Subtotal Fase 1/2 (`TINT-LEAN-0011`)** | **1/2** | **7/20 nodos C10** | **19** | **`5` `none` + `2` `AC_omega` (`0` `AC` pleno, `0` `DC`)** | **`proof-review`** |

## 2. Declaraciones públicas y separación `set-theoretic-choice` vs. `lean-meta-axioms`

Todas las 19 declaraciones públicas reportan en `TratadoIntegracion/Audit.lean` únicamente la huella estándar de Mathlib `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` axiomas adicionales).

- **`TINT-DEF-00044` (`choice-use: none`):**
  - `TINT_DEF_00044_varCum`, `TINT_DEF_00044_posVar`, `TINT_DEF_00044_negVar`, `TINT_DEF_00044_bvNorm`, `TINT_DEF_00044_BVSpace`.
  - Normalización de `TINT_DEF_00044_BVSpace` a `0` fuera de `[a, b]` para garantizar la separación estricta `‖f‖_{BV} = 0 ↔ f = 0` en `TINT_DEF_00035_RealNormedSpace`.
- **`TINT-PRO-00049` (`choice-use: none`):**
  - `TINT_PRO_00049_jordan_minimal_decomp`: monotonía de `T_f`, `P_f`, `N_f`, anulación en `a`, identidades `f - f(a) = P_f - N_f` y `T_f = P_f + N_f`, y minimalidad respecto de toda descomposición monótona `f = g - h` sobre `[a, b]`.
  - `TINT_PRO_00049_varCum_continuity_and_lateral`: equivalencia de continuidad puntual de `f` y `T_f` en `[a, b]`, existencia de límites laterales finitos y numerabilidad de discontinuidades.
  - `TINT_PRO_00049_bvNormedSpace`: instancia `TINT_DEF_00035_RealNormedSpace (TINT_DEF_00044_BVSpace a b hab)`.
  - `TINT_PRO_00049_bv_algebra_and_banach`: desigualdad de álgebra `V_a^b(fg) ≤ M_f V_a^b(g) + M_g V_a^b(f)` y completitud de Banach `TINT_DEF_00035_IsBanachSpace`.
- **`TINT-THM-00054` (`choice-use: AC_omega`):**
  - `TINT_THM_00054_bv_diff_and_var_deriv`: diferenciabilidad `λ₁`-c.t.p. en `[a, b]`, medibilidad de `f'`, cota `∫_{[a, b]} |f'| dλ₁ ≤ V_a^b(f)` e identidad `T_f'(x) = |f'(x)|` para `λ₁`-c.t.p. `x ∈ [a, b]` demostrada vía sucesión de particiones y Fubini (1915) (`TINT_COR_00019_fubini_1915_monotone_series`).
- **`TINT-CEX-00027` (`choice-use: none`):**
  - `TINT_CEX_00027_xSinPiOverX`, `TINT_CEX_00027_xSinPiOverX_cont_not_bv`: continuidad en `[0, 1]` y no pertenencia a `BV([0, 1])` usando `TINT_DEF_00013_sin` y `TINT_PRO_00021_pi` propios del Capítulo 4, nodos `x_k = 1 / (k + 1/2)` y cota diádica elemental de la serie armónica (sin lemas externos de divergencia).
- **`TINT-EXA-00005` (`choice-use: none`):**
  - `TINT_EXA_00005_cantorStageFun`, `TINT_EXA_00005_cantorStageFun_step_bound`, `TINT_EXA_00005_cantorStageFun_eq_piecewise`, `TINT_EXA_00005_cantorStageFun_unif_cauchy`, `TINT_EXA_00005_cantorFun`.
  - Construcción recursiva autosimilar `c_{m+1}(x)` con cota `|c_{m+1}(x) - c_m(x)| ≤ 1 / (6 · 2^m)` y Cauchy uniforme `|c_k(x) - c_m(x)| ≤ 1 / (3 · 2^m)`, coincidencia exacta a trozos con las etapas del conjunto ternario de Cantor (`TINT_PRO_00015_cantorLeft`).
- **`TINT-PRO-00050` (`choice-use: none`):**
  - `TINT_PRO_00050_cantorFun_properties`: continuidad, monotonía, `c(0) = 0`, `c(1) = 1`, `c ∈ BV([0, 1])` con `V_0^1(c) = 1`, constancia local y derivada nula en `[0, 1] \ C`, y sobreyectividad `c '' [0, 1] = c '' C = [0, 1]`.
- **`TINT-CEX-00028` (`choice-use: AC_omega`):**
  - `TINT_CEX_00028_cantorFun_breaks_ftc_and_lusinN`: `c ∈ C([0, 1]) ∩ BV([0, 1])`, `c' = 0` `λ₁`-c.t.p. en `[0, 1]`, `∫_{[0, 1]} |c'| dλ₁ = 0 < 1 = c(1) - c(0)`, `λ₁(C) = 0` y `λ₁(c '' C) = 1`.

## 3. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Capítulos 1–9 intactos (`C01_C09_DIFF_EXIT=0`).**
- **`lake build`:** `PASS` (`2259 jobs`, `0` errores, `0` warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `AUDIT_TOTAL=758 ZERO_AX=16 AUDIT_BAD=0 SORRY_AX=0` (`774` declaraciones auditadas totales).
- **Escaneo estático y aislamiento fundacional (`DQA-18`):** `STATIC_ERRORS=0`, `AC_LEAKS_C10=0`.

## 4. CI en GitHub Actions

- **Fase 1/2 (`main`):** commit `6a89628c2e1b7a02c953ee54b3d82f9e05fc07b0`; `Lean CI` run `50951756040` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50951756040`).
