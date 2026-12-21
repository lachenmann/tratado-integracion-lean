---
checkpoint-id: "TINT-LEAN-0010"
project-id: "TINT"
treatise-unit: "TINT-C09"
treatise-version: "1.0.0"
phase: "Fase 1/2 (Secciones 9.2–9.3 — cubrimientos de Vitali y función maximal de Hardy–Littlewood)"
version: "0.1.0"
status: "proof-review"
release-tag: "none (ultima release cerrada: v0.9.0)"
date: "2026-12-21"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-chapter: 12
nodes-total-chapter: 26
nodes-accumulated: 196
nodes-target-total: 210
declarations-in-phase: 30
declarations-accumulated: 731
---

# `TINT-LEAN-0010` — Capítulo 9, Fase 1/2 (§§9.2–9.3) — `proof-review v0.1.0`

Formalización en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes de Mathlib, y **100 % libre de `AC` pleno y de `DC`**) de los **12 nodos de §§9.2–9.3** del Capítulo 9 (`TINT-C09 v1.0.0 — CLOSED`), apertura del Tomo II en Lean 4 (**`12/26` nodos C09**, **`196/210` nodos acumulados**, **`30` declaraciones nuevas / `731` acumuladas**).

> **Estado:** **`proof-review` (`v0.1.0`)**. No se ha creado etiqueta ni release `v0.10.0` (la última release estable cerrada sigue siendo `v0.9.0`, correspondiente al Tomo I completo `184/184` nodos). Pendiente Fase 2/2 (§§9.4–9.6: `14/26` nodos restantes) y posterior cotejo semántico línea a línea independiente antes de cerrar `TINT-LEAN-0010`.

## 1. Módulos y cobertura (`12/26` nodos C09 · `30` declaraciones nuevas · `731` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter9/VitaliCovering.lean` | 1/2 (§9.2) | `TINT-DEF-00039`, `TINT-PRO-00043`, `TINT-LEM-00012`, `TINT-THM-00049`, `TINT-COR-00015`, `TINT-PRO-00048` | 15 | `4` `none` + `2` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter9/HardyLittlewoodMaximal.lean` | 1/2 (§9.3) | `TINT-DEF-00040`, `TINT-PRO-00044`, `TINT-THM-00050`, `TINT-PRO-00045`, `TINT-COR-00016`, `TINT-CEX-00024` | 15 | `1` `none` + `5` `AC_omega` | `proof-review` |
| **Total Fase 1/2 C09** | **1/2** | **12/26 nodos C09** | **30** | **`5` `none` + `7` `AC_omega` (`0` `AC` pleno, `0` `DC`)** | **`proof-review`** |

## 2. Notas transparentes de diseño y aislamiento fundacional (`DQA-18`)

1. **Aislamiento total respecto de Vitali (`AC_LEAKS_C09=0`):** ningún módulo de `Chapter9/` importa `Chapter5/RegularityVitali.lean` ni referencia `TINT_THM_00027_vitaliSet` o `TINT_CEX_00019`.
2. **Regularidad interior por compactos local (`inner_regular_compact_finite_local`, `inner_regular_compact_open`):** demostrada localmente en `HardyLittlewoodMaximal.lean` sobre `lebesgueOuterMeasure` y continuidad desde abajo, para sostener la aproximación compacta en `TINT-THM-00050` sin importar `RegularityVitali.lean`.
3. **Volumen de bolas y duplicación (`TINT-PRO-00048`):** utiliza `TINT_COR_00012_orthogonal_isometry_invariance` y `TINT_THM_00039_linear_measure` (`Chapter7/LinearLebesgue.lean`) sobre la matriz escalar `c • I_n`, completamente libres de elección plena.
4. **Constantes explícitas preservadas:** cota débil `(1, 1)` con constante `3^n / α` (`TINT-THM-00050`), acotación fuerte `(p, p)` con constante `((2^p · 3^n · p) / (p - 1))^(1/p)` (`TINT-COR-00016`), y cola inferior `c / ‖x‖₂^n` con divergencia en `L¹` por coronas diádicas (`TINT-CEX-00024`).

## 3. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Capítulos 1–8 congelados (`C01_C08_DIFF_EXIT=0`):** sin modificaciones en `Chapter1`–`Chapter8`.
- **`lake build`:** `PASS` (`2254 jobs`, `0` errores, `0` warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `AUDIT_EXIT=0 TOTAL=731 WITH_AX=715 ZERO_AX=16 C09_PHASE1=30 BAD=0 SORRY_AX=0`.
- **Escaneo estático y aislamiento fundacional:** `STATIC_FILES=42 STATIC_ERRORS=0`, `AC_LEAKS_C09=0`.

## 4. CI en GitHub Actions

- **Fase 1/2 (`main`):** commit `e9c06bc8a3e5aed80a37869cce7f9c89202f5854`; `Lean CI` run `50857990960` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50857990960`).
