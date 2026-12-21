---
checkpoint-id: "TINT-LEAN-0010"
project-id: "TINT"
treatise-unit: "TINT-C09"
treatise-version: "1.0.0"
phase: "Completo — Fases 1/2 y 2/2 (Secciones 9.2–9.6 — cubrimientos de Vitali, Hardy–Littlewood, diferenciación de Lebesgue, densidad, Steinhaus, sol naciente, monótonas y Fubini 1915)"
version: "1.0.0"
status: "closed"
release-tag: "v0.10.0"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.10.0"
date: "2026-12-21"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-chapter: 26
nodes-total-chapter: 26
nodes-accumulated: 210
nodes-target-total: 210
declarations-in-chapter: 54
declarations-accumulated: 755
---

# `TINT-LEAN-0010` — Capítulo 9 completo (§§9.2–9.6) — `closed v1.0.0` (release [`v0.10.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.10.0))

Formalización en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes de Mathlib, y **100 % libre de `AC` pleno y de `DC`**) de los **26/26 nodos** del Capítulo 9 (`TINT-C09 v1.0.0 — CLOSED`), apertura certificada del Tomo II en Lean 4 (**`26/26` nodos C09**, **`210/210` nodos acumulados — paridad 100 %**, **`54` declaraciones nuevas / `755` acumuladas**).

> **Estado:** **`closed` (`v1.0.0`)** — Release estable publicada en [`v0.10.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.10.0).  
> **Dictamen de cotejo semántico línea a línea independiente:** **`PASS (26/26 nodos, 54 declaraciones, 0 bloqueantes, 0 atajos, 0 fugas de AC pleno ni DC)`**.

## 1. Módulos y cobertura (`26/26` nodos C09 · `54` declaraciones nuevas · `755` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter9/VitaliCovering.lean` | 1/2 (§9.2) | `TINT-DEF-00039`, `TINT-PRO-00043`, `TINT-LEM-00012`, `TINT-THM-00049`, `TINT-COR-00015`, `TINT-PRO-00048` | 15 | `4` `none` + `2` `AC_omega` | `closed` |
| `TratadoIntegracion/Chapter9/HardyLittlewoodMaximal.lean` | 1/2 (§9.3) | `TINT-DEF-00040`, `TINT-PRO-00044`, `TINT-THM-00050`, `TINT-PRO-00045`, `TINT-COR-00016`, `TINT-CEX-00024` | 15 | `1` `none` + `5` `AC_omega` | `closed` |
| `TratadoIntegracion/Chapter9/LebesgueDifferentiation.lean` | 2/2 (§9.4) | `TINT-DEF-00041`, `TINT-THM-00051`, `TINT-COR-00017`, `TINT-CEX-00025` | 7 | `1` `none` + `3` `AC_omega` | `closed` |
| `TratadoIntegracion/Chapter9/DensitySteinhaus.lean` | 2/2 (§9.5) | `TINT-DEF-00042`, `TINT-THM-00052`, `TINT-COR-00018` | 4 | `1` `none` + `2` `AC_omega` | `closed` |
| `TratadoIntegracion/Chapter9/MonotoneDifferentiation.lean` | 2/2 (§9.6) | `TINT-DEF-00043`, `TINT-PRO-00046`, `TINT-LEM-00013`, `TINT-PRO-00047`, `TINT-THM-00053`, `TINT-COR-00019`, `TINT-CEX-00026` | 13 | `4` `none` + `3` `AC_omega` | `closed` |
| **Total C09 (`TINT-LEAN-0010`)** | **1/2 + 2/2** | **26/26 nodos C09** | **54** | **`11` `none` + `15` `AC_omega` (`0` `AC` pleno, `0` `DC`)** | **`closed`** |

## 2. Notas transparentes de diseño, alcance y aislamiento fundacional (`DQA-18`)

1. **Aislamiento total respecto de Vitali (`AC_LEAKS_C09=0`):** ningún módulo de `Chapter9/` importa `Chapter5/RegularityVitali.lean` ni referencia `TINT_THM_00027_vitaliSet` o `TINT_CEX_00019`.
2. **Regularidad interior por compactos local (`inner_regular_compact_finite_local`, `inner_regular_compact_open`):** demostrada localmente en `HardyLittlewoodMaximal.lean` y reutilizada en `DensitySteinhaus.lean` sobre `lebesgueOuterMeasure` y continuidad desde abajo, evitando importar `RegularityVitali.lean`.
3. **Cinco notas transparentes de alcance verificadas en el cotejo independiente:**
   - **Medibilidad `lebesgueSigma1D` en `layer_cake` (`TINT-PRO-00045`):** la integral respecto de `t` se formula explícitamente sobre `TINT_DEF_00022_lebesgueSigma1D` / `TINT_DEF_00022_lebesgueMeasure1D`.
   - **Denominador explícito `omegaN n * r^n` en `ballAvg*` (`TINT-DEF-00040`):** los promedios esféricos `TINT_DEF_00040_ballAvgAbs` y `TINT_DEF_00040_ballAvg` dividen explícitamente por `TINT_PRO_00048_omegaN n * r ^ n` (equivalente a `λ_n(B(x, r))` por `TINT_PRO_00048_ball_volume_and_doubling`).
   - **Modelado 1D sobre `Fin 1 → ℝ` en `TINT-COR-00017` y `TINT-THM-00052`:** la integral indefinida en `TINT_COR_00017_indefinite_integral_deriv_ae` y la densidad `1/2` en frontera de intervalo en `TINT_THM_00052_boundary_density_half` operan mediante la inmersión canónica `TINT_DEF_00022_embed1D` y el puente local `lebesgue1D_mem_iff_n1`.
   - **Simetría de signo en `TINT-THM-00053`:** la parte principal se enuncia para `f` no decreciente (`MonotoneOn f (Set.Icc a b)`); el caso no creciente sigue por simetría aplicando el teorema a `-f`.
   - **Enumeración sobreyectiva de `ℚ ∩ (0, 1]` en `TINT-CEX-00026`:** la serie de saltos utiliza una enumeración sobreyectiva `q : ℕ → {q : ℚ // 0 < q ∧ q ≤ 1}` obtenida de la numerabilidad de `ℚ ∩ (0, 1]`, preservando `StrictMonoOn`, `f(0) = 0`, `f(1) = 1`, `f' = 0` `λ₁`-c.t.p. y `0 < 1 = f(1) - f(0)`.
4. **Volumen de bolas, duplicación y reflexiones/traslaciones en `ℝ` (`TINT-PRO-00048`, `TINT-THM-00053`):** utilizan `TINT_COR_00012_orthogonal_isometry_invariance` y `TINT_THM_00039_linear_measure` (`Chapter7/LinearLebesgue.lean`), libres de elección plena.
5. **Bisección determinista en el sol naciente (`TINT-PRO-00047`):** demuestra los límites unilaterales y la cota en cada componente sin seleccionar sucesiones maximizantes ni extraer subsucesiones por compacidad.
6. **Diferenciabilidad de monótonas y serie de Fubini (1915) (`TINT-THM-00053`, `TINT-COR-00019`):** demostración completa de `f'` medible/integrable con `∫_{[a, b]} f' dλ₁ ≤ f(b) - f(a)` vía Fatou en la cola `k ≥ k₀`, y diferenciación término a término de series monótonas de Fubini (1915).

## 3. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Archivos `.lean` congelados en el cierre (`LEAN_DIFF_EXIT=0`):** cero modificaciones respecto de Fase 2/2.
- **`lake build`:** `PASS` (`0` errores, `0` warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `AUDIT_EXIT=0 TOTAL=755 WITH_AX=739 ZERO_AX=16 C09_TOTAL=54 BAD=0 SORRY_AX=0`.
- **Escaneo estático y aislamiento fundacional:** `STATIC_ERRORS=0`, `AC_LEAKS_C09=0`.

## 4. CI en GitHub Actions y release

- **Fase 1/2 (`main`):** commit `e9c06bc8a3e5aed80a37869cce7f9c89202f5854`; `Lean CI` run `50857990960` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50857990960`).
- **Fase 2/2 (`main`):** commit `7cc9589467d0f1487dc84a0ab25f66de4eb20b2e`; `Lean CI` run `50911954386` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50911954386`).
- **Cierre oficial `v0.10.0`:** commit `9f03778cf07f28765c7ab5d2a5159be0a49e89a2`; `Lean CI` run `50917876378` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50917876378`); GitHub Release [`v0.10.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.10.0).
