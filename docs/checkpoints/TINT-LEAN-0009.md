---
checkpoint-id: "TINT-LEAN-0009"
project-id: "TINT"
treatise-unit: "TINT-C08"
treatise-version: "1.0.0"
phase: "Cierre oficial (Secciones 8.2–8.6 completas)"
version: "1.0.0"
status: "closed"
release-tag: "v0.9.0"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.9.0"
date: "2026-12-21"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-chapter: 25
nodes-total-chapter: 25
nodes-accumulated: 184
nodes-target-total: 184
declarations-in-chapter: 112
declarations-accumulated: 701
semantic-review: "PASS (25/25 nodos, 112 declaraciones, 0 discrepancias semánticas, 0 atajos, 0 fugas de AC)"
---

# `TINT-LEAN-0009` — Capítulo 8 completo (§§8.2–8.6) — `closed v1.0.0` / release `v0.9.0`

Certificación formal en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes/espacios preconstruidos de Mathlib, y **100 % libre de `AC` pleno**) de los **25 nodos de §§8.2–8.6** del Capítulo 8 (`TINT-C08 v1.0.0 — CLOSED`), completando al **100 % el Tomo I** (`TINT-C01..C08`: **`184/184` nodos en `pass`, `701` declaraciones auditadas**).

> **Dictamen de cierre:** **`CLOSED` (`v1.0.0`, release [`v0.9.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.9.0)).** Cotejo semántico línea a línea independiente de los 5 módulos de `Chapter8/`: **`PASS` (`25/25` nodos, `112` declaraciones, `0` discrepancias semánticas, `0` atajos, `0` fugas de `AC`)**. Autorizado por A. Peña el `2026-12-21`.

## 1. Módulos y cobertura (`25/25` nodos C08 · `112` declaraciones C08 · `701` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter8/RealPowersLp.lean` | 1/2 (§8.2) | `TINT-LEM-00011`, `TINT-DEF-00034`, `TINT-PRO-00037`, `TINT-THM-00041`, `TINT-THM-00042`, `TINT-DEF-00035`, `TINT-PRO-00038`, `TINT-PRO-00039`, `TINT-CEX-00020` | 56 | `8` `none` + `1` `AC_omega` | `closed` (`pass`) |
| `TratadoIntegracion/Chapter8/RieszFischer.lean` | 1/2 (§8.3) | `TINT-THM-00043`, `TINT-COR-00014` | 6 | `2` `AC_omega` | `closed` (`pass`) |
| `TratadoIntegracion/Chapter8/DensitySeparability.lean` | 2/2 (§8.4) | `TINT-PRO-00040`, `TINT-DEF-00036`, `TINT-THM-00044`, `TINT-CEX-00021` | 17 | `2` `none` + `2` `AC_omega` | `closed` (`pass`) |
| `TratadoIntegracion/Chapter8/ConvergenceModesLusin.lean` | 2/2 (§8.5) | `TINT-DEF-00037`, `TINT-PRO-00041`, `TINT-THM-00045`, `TINT-CEX-00022`, `TINT-THM-00046` | 16 | `3` `none` + `2` `AC_omega` | `closed` (`pass`) |
| `TratadoIntegracion/Chapter8/HilbertDuality.lean` | 2/2 (§8.6) | `TINT-DEF-00038`, `TINT-THM-00047`, `TINT-THM-00048`, `TINT-PRO-00042`, `TINT-CEX-00023` | 17 | `2` `none` + `3` `AC_omega` | `closed` (`pass`) |
| **Total Capítulo 8** | **1–2/2** | **25/25 nodos C08** | **112** | **`15` `none` + `10` `AC_omega` (`0` `AC` pleno)** | **`closed` (`pass`)** |

## 2. Notas transparentes de alcance registradas en el cotejo semántico

1. **Modelado de la medida restringida en `[0, 1]` (`lebesgueIcc01`):** los resultados sobre `[0, 1]` (`TINT-COR-00014`, `TINT-CEX-00022`, `TINT-CEX-00023`) se modelan sobre la medida restringida `lebesgueIcc01` (`S ↦ λ₁(S ∩ [0, 1])`) sobre `(ℝ, ℒ(ℝ))`, evitando construir un tipo subtipo separado y preservando exactamente el comportamiento sobre funciones y conjuntos soportados en `[0, 1]`.
2. **Norma de operador (`TINT_DEF_00038_opNorm`):** se formaliza equivalentemente como el ínfimo de las cotas no negativas `C ≥ 0` tales que `|Λ(x)| ≤ C ‖x‖` para todo `x ∈ V` (idéntico al supremo sobre la bola unitaria cerrada para espacios normados reales, y bien definido también en el caso degenerado `V = {0}`).
3. **Regularidad interior local (`inner_regular_compact_finite`):** en `ConvergenceModesLusin.lean` (`TINT-THM-00046`), la regularidad interior por compactos para `E ∈ ℒ(ℝⁿ)` con `λ_n(E) < +∞` se prueba localmente desde `λ_n*` y continuidad desde abajo, evitando importar `Chapter5/RegularityVitali.lean` y garantizando así aislamiento total de Vitali (`AC_LEAKS_C08=0`).
4. **Identidad de normas en `L²(μ)`:** se acredita explícitamente la coincidencia `innerInducedNorm = lpQuot_norm 2` (vía `√(⟨F, F⟩) = ‖F‖₂`), conectando la estructura de espacio de Hilbert de `TINT-THM-00043` / `TINT-THM-00047` / `TINT-THM-00048` con la norma cociente de `TINT-PRO-00038`.

## 3. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Archivos `.lean` congelados en el cierre (`LEAN_DIFF_EXIT=0`, `C01_C07_DIFF_EXIT=0`):** sin modificaciones respecto a la verificación `PASS` de Fase 2/2.
- **`lake build`:** `PASS` (`2252 jobs`, `0` errores, `0` warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `TOTAL=701 C08_TOTAL=112 BAD=0 SORRY_AX=0` (`TINT_DEF_00035_RealInnerProductSpace` sin axiomas; el resto solo `[propext, Classical.choice, Quot.sound]`).
- **Escaneo estático y aislamiento fundacional:** `STATIC_FILES=40 STATIC_ERRORS=0`, `AC_LEAKS_C08=0`, `C8_FORBIDDEN_EXTRA=0`.

## 4. CI en GitHub Actions y release `v0.9.0`

- **Fase 1/2 (`main`):** commits `fe00856cb3e0c72d754832efbeb8ec4168e41fa1` → `77afd70f9744eae01ec485c2aa35dc81902a15c7`; run `50709385090` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50709385090`).
- **Fase 2/2 (`main`):** commit `4f1ea937beda4a60c5d1b88dc22a388d789bdf87`; run `50716132542` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50716132542`).
- **Cierre oficial y tag anotado `v0.9.0`:** [`v0.9.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.9.0) (commit y run CI registrados en `LEAN_VERIFICATION_REGISTRY.md v2.9.0` tras su publicación).
