---
checkpoint-id: "TINT-LEAN-0010"
project-id: "TINT"
treatise-unit: "TINT-C09"
treatise-version: "1.0.0"
phase: "Completo — Fases 1/2 y 2/2 (Secciones 9.2–9.6 — cubrimientos de Vitali, Hardy–Littlewood, diferenciación de Lebesgue, densidad, Steinhaus, sol naciente, monótonas y Fubini 1915)"
version: "0.2.0"
status: "proof-review"
release-tag: "none (ultima release cerrada: v0.9.0)"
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

# `TINT-LEAN-0010` — Capítulo 9 completo (§§9.2–9.6) — `proof-review v0.2.0`

Formalización en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes de Mathlib, y **100 % libre de `AC` pleno y de `DC`**) de los **26/26 nodos** del Capítulo 9 (`TINT-C09 v1.0.0 — CLOSED`), apertura del Tomo II en Lean 4 (**`26/26` nodos C09**, **`210/210` nodos acumulados**, **`54` declaraciones nuevas / `755` acumuladas**).

> **Estado:** **`proof-review` (`v0.2.0`)**. No se ha creado etiqueta ni release `v0.10.0` (la última release estable cerrada sigue siendo `v0.9.0`, correspondiente al Tomo I completo `184/184` nodos). Pendiente cotejo semántico línea a línea independiente antes de cerrar `TINT-LEAN-0010` y publicar `v0.10.0`.

## 1. Módulos y cobertura (`26/26` nodos C09 · `54` declaraciones nuevas · `755` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter9/VitaliCovering.lean` | 1/2 (§9.2) | `TINT-DEF-00039`, `TINT-PRO-00043`, `TINT-LEM-00012`, `TINT-THM-00049`, `TINT-COR-00015`, `TINT-PRO-00048` | 15 | `4` `none` + `2` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter9/HardyLittlewoodMaximal.lean` | 1/2 (§9.3) | `TINT-DEF-00040`, `TINT-PRO-00044`, `TINT-THM-00050`, `TINT-PRO-00045`, `TINT-COR-00016`, `TINT-CEX-00024` | 15 | `1` `none` + `5` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter9/LebesgueDifferentiation.lean` | 2/2 (§9.4) | `TINT-DEF-00041`, `TINT-THM-00051`, `TINT-COR-00017`, `TINT-CEX-00025` | 7 | `1` `none` + `3` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter9/DensitySteinhaus.lean` | 2/2 (§9.5) | `TINT-DEF-00042`, `TINT-THM-00052`, `TINT-COR-00018` | 4 | `1` `none` + `2` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter9/MonotoneDifferentiation.lean` | 2/2 (§9.6) | `TINT-DEF-00043`, `TINT-PRO-00046`, `TINT-LEM-00013`, `TINT-PRO-00047`, `TINT-THM-00053`, `TINT-COR-00019`, `TINT-CEX-00026` | 13 | `4` `none` + `3` `AC_omega` | `proof-review` |
| **Total C09 (`TINT-LEAN-0010`)** | **1/2 + 2/2** | **26/26 nodos C09** | **54** | **`11` `none` + `15` `AC_omega` (`0` `AC` pleno, `0` `DC`)** | **`proof-review`** |

## 2. Notas transparentes de diseño y aislamiento fundacional (`DQA-18`)

1. **Aislamiento total respecto de Vitali (`AC_LEAKS_C09=0`):** ningún módulo de `Chapter9/` importa `Chapter5/RegularityVitali.lean` ni referencia `TINT_THM_00027_vitaliSet` o `TINT_CEX_00019`.
2. **Regularidad interior por compactos local (`inner_regular_compact_finite_local`, `inner_regular_compact_open`):** demostrada localmente en `HardyLittlewoodMaximal.lean` y reutilizada en `DensitySteinhaus.lean` sobre `lebesgueOuterMeasure` y continuidad desde abajo, para evitar importar `RegularityVitali.lean`.
3. **Volumen de bolas, duplicación y reflexiones/traslaciones en `ℝ` (`TINT-PRO-00048`, `TINT-THM-00053`):** utilizan `TINT_COR_00012_orthogonal_isometry_invariance` y `TINT_THM_00039_linear_measure` (`Chapter7/LinearLebesgue.lean`), completamente libres de elección plena.
4. **Constantes explícitas preservadas:** cota débil `(1, 1)` con constante `3^n / α` (`TINT-THM-00050`), acotación fuerte `(p, p)` con constante `((2^p · 3^n · p) / (p - 1))^(1/p)` (`TINT-COR-00016`), cola inferior `c / ‖x‖₂^n` (`TINT-CEX-00024`), y necesidad de encogimiento regular con rectángulos excéntricos en `ℝ²` (`TINT-CEX-00025`).
5. **Bisección determinista en el sol naciente (`TINT-PRO-00047`):** demuestra los límites unilaterales y la cota en cada componente sin seleccionar sucesiones maximizantes ni extraer subsucesiones por compacidad.
6. **Diferenciabilidad de monótonas y serie de Fubini (1915) (`TINT-THM-00053`, `TINT-COR-00019`, `TINT-CEX-00026`):** demostración completa de `f'` medible/integrable con `∫_{[a, b]} f' dλ₁ ≤ f(b) - f(a)` vía Fatou en la cola `k ≥ k₀`, diferenciación término a término de series monótonas de Fubini (1915), y serie de saltos sobre `ℚ ∩ (0, 1]` con desigualdad estricta `0 < 1`.
7. **Puente local `lebesgue1D_mem_iff_n1`:** conecta `TINT_DEF_00022_lebesgueSigma1D` con `TINT_DEF_00022_lebesgueSigma 1` vía `TINT_DEF_00022_embed1D` para aplicar traslación y reflexión de `TINT-COR-00012` en `ℝ`.

## 3. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Capítulos 1–8 congelados (`C01_C08_DIFF_EXIT=0`):** sin modificaciones en `Chapter1`–`Chapter8`.
- **`lake build`:** `PASS` (`0` errores, `0` warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `AUDIT_EXIT=0 TOTAL=755 WITH_AX=739 ZERO_AX=16 C09_TOTAL=54 BAD=0 SORRY_AX=0`.
- **Escaneo estático y aislamiento fundacional:** `STATIC_ERRORS=0` (incluyendo comentarios y docstrings), `AC_LEAKS_C09=0`.

## 4. CI en GitHub Actions

- **Fase 1/2 (`main`):** commit `e9c06bc8a3e5aed80a37869cce7f9c89202f5854`; `Lean CI` run `50857990960` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50857990960`).
- **Fase 2/2 (`main`):** commit `7cc9589467d0f1487dc84a0ab25f66de4eb20b2e`; `Lean CI` run `50911954386` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50911954386`).
