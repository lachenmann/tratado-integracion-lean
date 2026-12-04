---
title: "Checkpoint TINT-LEAN-0002 — Certificación completa del Capítulo 1 (23/23 nodos)"
project: "Tratado de integración"
project-id: "TINT"
checkpoint-id: "TINT-LEAN-0002"
version: "1.0.0"
status: "closed"
date: "2026-12-03"
lean-version: "leanprover/lean4:v4.32.1"
mathlib-version: "v4.32.1"
mathlib-revision: "520045ab14e26149ee970e2e617ca04b09bde5d6"
canonical-target: "TINT-C01 v1.0.0 (closed)"
release-url: "https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.2.0"
---

# `TINT-LEAN-0002` — Certificación completa del Capítulo 1 (`23/23` nodos)

## 1. Alcance y estado

- **Estado:** `closed` (`v1.0.0`, release pública [`v0.2.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.2.0), aprobada tras cotejo semántico línea a línea **PASS** sin bloqueantes).
- **Base previa cerrada:** `TINT-LEAN-0001` (`v1.0.0`, release `v0.1.0`, commit `5ef5bd70813db6cff468d4f0e1b3a059f134c773`): 9 nodos de `TINT-C01` (§§1.2–1.3) en `PowerSums.lean` y `Exhaustion.lean` (`15` declaraciones).
- **Aporte de `TINT-LEAN-0002`:** certificación de los **14 nodos restantes** de `TINT-C01 v1.0.0` (§§1.4–1.8) en tres nuevos módulos (`40` declaraciones adicionales; **55 declaraciones acumuladas** en el Capítulo 1):
  1. `TratadoIntegracion/Chapter1/Archimedes.lean` (§§1.4–1.5, 4 nodos, 12 declaraciones)
  2. `TratadoIntegracion/Chapter1/Fermat.lean` (§1.6, 4 nodos, 17 declaraciones)
  3. `TratadoIntegracion/Chapter1/BarrowDirichlet.lean` (§§1.7–1.8, 6 nodos, 11 declaraciones)
- **Política anti-atajos (`DQA-14`):** `0` imports de `Mathlib.MeasureTheory`, `intervalIntegral` o `MeasureTheory.Integral`; `autoImplicit = false`; `warningAsError = true`; `0` `sorry` / `admit` / `axiom` local / `unsafe`; pins de toolchain y Mathlib inalterados (`git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json` = `0`).

## 2. Mapa 1-a-1 de nodos certificados en `TINT-LEAN-0002`

| `result-id` | Localizador `TINT-C01` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` | `lean-meta-axioms` |
|---|---|---|---|---|---|
| `TINT-PRO-00005` | §1.4.1 | `Chapter1/Archimedes.lean` | `TINT_PRO_00005_parabolicHeight`, `_archTriangleRoof`, `_archTriangleArea`, `_triangle_area_formula`, `_quarter_ratio`, `_residual_heights` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00002` | §1.4.2 | `Chapter1/Archimedes.lean` | `TINT_THM_00002_quadrature_x_sq`, `_extZero`, `_quadrature_parabolic_segment` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00006` | §1.5.1 | `Chapter1/Archimedes.lean` | `TINT_PRO_00006_sphere_volume` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00002` | §1.5.2 | `Chapter1/Archimedes.lean` | `TINT_CEX_00002_segLength`, `_indivisibles_failure` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-DEF-00002` | §1.6.1 | `Chapter1/Fermat.lean` | `TINT_DEF_00002_nthRoot`, `_nthRoot_nonneg`, `_nthRoot_pow`, `_nthRoot_unique`, `_ratPowPair`, `_ratPow` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00007` | §1.6.2 | `Chapter1/Fermat.lean` | `TINT_PRO_00007_well_defined`, `_ratPow_eq_pair`, `_ratPow_nonneg`, `_ratPow_zero`, `_ratPow_one`, `_algebra`, `_strictMono`, `_unit_interval` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-LEM-00002` | §1.6.3 | `Chapter1/Fermat.lean` | `TINT_LEM_00002_fermat_quotient_bounds` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00003` | §1.6.4 | `Chapter1/Fermat.lean` | `TINT_THM_00003_powerFun`, `_fermat_quadrature` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-THM-00004` | §1.7.1 | `Chapter1/BarrowDirichlet.lean` | `TINT_THM_00004_barrow_deriv`, `_barrow_weierstrass_bounds` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-NOT-00001` | §1.7.2 | `Chapter1/BarrowDirichlet.lean` | `TINT_NOT_00001_evalBar` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-COR-00002` | §1.7.3 | `Chapter1/BarrowDirichlet.lean` | `TINT_COR_00002_newton_leibniz`, `_admissible_unique` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-CEX-00003` | §1.7.4 | `Chapter1/BarrowDirichlet.lean` | `TINT_CEX_00003_stepFun`, `_stepArea`, `_continuity_essential` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-EXA-00001` | §1.8.1 | `Chapter1/BarrowDirichlet.lean` | `TINT_EXA_00001_dirichlet` | `none` | `[propext, Classical.choice, Quot.sound]` |
| `TINT-PRO-00008` | §1.8.2 | `Chapter1/BarrowDirichlet.lean` | `TINT_PRO_00008_dirichlet_nowhere_continuous`, `_dirichlet_no_antiderivative` | `none` | `[propext, Classical.choice, Quot.sound]` |

## 3. Notas transparentes de fidelidad semántica

1. **`TINT-THM-00002` Parte (2) (`Archimedes.lean`):** opera sobre `TINT_DEF_00001_AdditiveAreaFamily a b hab F` con las extensiones por cero `TINT_THM_00002_extZero` (`\tilde{t}_{u,v}`, `\tilde{g}_{u,v}`) y emplea `TINT_PRO_00004_locality` sobre subintervalos disjuntos `[a, m]` y `[m, b]`, reproduciendo fielmente la construcción canónica de §1.4.2; la prueba únicamente necesita clausura de `F` bajo resta (`hF_sub`).
2. **`TINT-PRO-00006` (`Archimedes.lean`):** prueba explícitamente ambos hemisferios `[0, R]` y `[-R, 0]` (cada uno igual a `(2/3) * pi_c * R^3`), la suma esférica `(4/3) * pi_c * R^3`, el cilindro `2 * pi_c * R^3` y la razón exacta `2/3`, parametrizado por la constante `pi_c > 0` tal como en el enunciado del tratado.
3. **`TINT-CEX-00002` (`Archimedes.lean`):** certifica tanto la comparación cateto vs. hipotenusa (`1 < √2`) como los dos triángulos canónicos `T₁ = (0,0),(1,0),(0,1)` y `T₂ = (0,0),(1,0),(2,1)` con secciones horizontales iguales `1 - y`, área común `1/2` y perímetros `2 + √2 < 1 + √2 + √5`.
4. **`TINT-DEF-00002` y `TINT-PRO-00007` (`Fermat.lean`):** la raíz `q`-ésima no negativa se construye desde cero por el teorema del valor intermedio y monotonía estricta (sin `Real.rpow` ni `SpecialFunctions`), incluyendo el convenio `0^0 = 1` en el caso `k = 0`, `x = 0`.
5. **`TINT-THM-00004` (`BarrowDirichlet.lean`):** formaliza la derivabilidad en todo `x₀ ∈ [a, b]` (interior y derivadas laterales en `a` y `b`) mediante `HasDerivWithinAt` sobre `Set.Icc a b`, y certifica aparte el encierro de Weierstrass `m_h ≤ (F(x₀ + h) - F(x₀))/h ≤ M_h`.

## 4. Evidencia de compilación, auditoría y escaneo estático

### 4.1. `lake build`

```text
✔ [2203/2204] Built TratadoIntegracion.Chapter1.BarrowDirichlet (21s)
✔ [2204/2204] Built TratadoIntegracion.Chapter1.Fermat (32s)
✔ [2208/2208] Built TratadoIntegracion.Chapter1.Archimedes (39s)
ℹ [2209/2211] Built TratadoIntegracion.Audit (17s)
✔ [2210/2211] Built TratadoIntegracion (17s)
Build completed successfully (2211 jobs).
```

### 4.2. Escaneo estático y pines

```text
Static scan checked 6 files: 0 violations.
PIN_DIFF_EXIT=0
```

### 4.3. Auditoría de axiomas (`lake env lean TratadoIntegracion/Audit.lean`)

Todas las **55 declaraciones** (15 de `TINT-LEAN-0001` + 40 de `TINT-LEAN-0002`) dependen exclusivamente de `[propext, Classical.choice, Quot.sound]`, con `0` apariciones de `sorryAx` ni axiomas locales:

- `PowerSums.lean` (4 declaraciones): `[propext, Classical.choice, Quot.sound]`
- `Exhaustion.lean` (11 declaraciones): `[propext, Classical.choice, Quot.sound]`
- `Archimedes.lean` (12 declaraciones): `[propext, Classical.choice, Quot.sound]`
- `Fermat.lean` (17 declaraciones): `[propext, Classical.choice, Quot.sound]`
- `BarrowDirichlet.lean` (11 declaraciones): `[propext, Classical.choice, Quot.sound]`

## 5. Hashes SHA-256 de fuentes Lean

| Archivo | SHA-256 |
|---|---|
| `TratadoIntegracion.lean` | `3f2483a0af2140e32b6580a3b652e5950f53bb06a6e7a3527e22927c1e9ecefc` |
| `TratadoIntegracion/Audit.lean` | `1d858709dbbf386d02fc60267162a2f086b09fcb9a22fa51a8c1c7f7765557ac` |
| `TratadoIntegracion/Chapter1/PowerSums.lean` | `0c8663c40b7c59506a7c7b7d1263190e4301a8d311d77a31d2b8f88af91665e1` |
| `TratadoIntegracion/Chapter1/Exhaustion.lean` | `10c112b6c22dbf6fe552eacdc563ea9debd165922a8b5c5e94fdd0e933b676b5` |
| `TratadoIntegracion/Chapter1/Archimedes.lean` | `e768793ab8a8750c0ea012d87faa9da1c8c221c0e3d1dfc91ca34e19a395505f` |
| `TratadoIntegracion/Chapter1/Fermat.lean` | `47d1c7f6eabfe1d19352cbe45fd22388b9c8cf72d03949d0664147140e1bcb36` |
| `TratadoIntegracion/Chapter1/BarrowDirichlet.lean` | `826d3ce1c58c9fbf442501043f78bdbfca8d43116de8d84c400df251bf5cc517` |

## 6. Commit, release y CI remoto

- **Commit de código certificado (`main`):** [`079309a63a7e765823b15e30a46b613fd81a5984`](https://github.com/lachenmann/tratado-integracion-lean/commit/079309a63a7e765823b15e30a46b613fd81a5984) (`TINT-LEAN-0002: certificacion completa del Capitulo 1 (23/23 nodos)`).
- **Commit etiquetado (`v0.2.0`):** [`54f8a268324dee7ee0b2162ec4a99a36b299a203`](https://github.com/lachenmann/tratado-integracion-lean/commit/54f8a268324dee7ee0b2162ec4a99a36b299a203) (`Lean CI` run [`47034683330`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47034683330) — **`PASS`**).
- **GitHub Actions (`Lean CI`):** [`run 47034066965`](https://github.com/lachenmann/tratado-integracion-lean/actions/runs/47034066965) — **`PASS`** (`2m5s`, build + `Audit.lean` + escaneo estático `0` violaciones + `git diff --exit-code` en pines).
- **Release pública:** [`v0.2.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.2.0) (`status: closed`, `v1.0.0`).

## 7. Cotejo semántico línea a línea (`PASS`)

El revisor independiente completó el cotejo semántico 1-a-1 de `Archimedes.lean`, `Fermat.lean` y `BarrowDirichlet.lean` contra los 14 nodos cerrados de `TINT-C01 v1.0.0` (§§1.4–1.8) con dictamen **PASS (0 bloqueantes)**, dejando registradas cuatro notas transparentes de alcance:

1. **`TINT-THM-00002` Parte (2) (`Archimedes.lean`):** únicamente requiere clausura bajo resta (`hF_sub`) sobre `F`, estrictamente más fuerte que exigir además clausura bajo suma.
2. **`TINT-PRO-00006` (`Archimedes.lean`):** recibe explícitamente dos instancias `TINT_DEF_00001_AdmissibleArea` (para la sección circular `π_c (R² - x²)` y la sección constante `π_c R²` del cilindro) sobre `[-R, R]`.
3. **`TINT-CEX-00002` (`Archimedes.lean`):** calcula las longitudes y perímetros directamente a partir de los vértices canónicos de `T₁` y `T₂` mediante `TINT_CEX_00002_segLength`.
4. **`TINT-THM-00003` (`Fermat.lean`):** extiende `x ↦ x^α` por `0` fuera de `[0, ∞)` (`TINT_THM_00003_powerFun`) para tiparla como `ℝ → ℝ` manteniendo coincidencia exacta sobre `[0, a]`.
