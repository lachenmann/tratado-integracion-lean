---
checkpoint-id: "TINT-LEAN-0009"
project-id: "TINT"
treatise-unit: "TINT-C08"
treatise-version: "1.0.0"
phase: "2/2 completa (Secciones 8.2–8.6)"
version: "0.2.0"
status: "proof-review"
date: "2026-12-21"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-phase: 14
nodes-total-chapter: 25
nodes-accumulated: 184
nodes-target-total: 184
declarations-in-phase: 50
declarations-total-chapter: 112
declarations-accumulated: 701
---

# `TINT-LEAN-0009` — Capítulo 8 completo (§§8.2–8.6, Fases 1–2/2) — `status: proof-review`

Formalización en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes/espacios preconstruidos de Mathlib, y **100 % libre de `AC` pleno**) de los **25 nodos de §§8.2–8.6** del Capítulo 8 (`TINT-C08 v1.0.0 — CLOSED`), completando la cobertura del Tomo I (`184/184` nodos acumulados, `701` declaraciones auditadas):

> **Estado:** `proof-review` (sin tag ni release `v0.9.0`; pendiente cotejo semántico línea a línea independiente y autorización autoral de cierre).

## 1. Módulos y cobertura (`25/25` nodos C08 · `112` declaraciones C08 · `701` acumuladas)

| Módulo | Fase | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter8/RealPowersLp.lean` | 1/2 (§8.2) | `TINT-LEM-00011`, `TINT-DEF-00034`, `TINT-PRO-00037`, `TINT-THM-00041`, `TINT-THM-00042`, `TINT-DEF-00035`, `TINT-PRO-00038`, `TINT-PRO-00039`, `TINT-CEX-00020` | 56 | `8` `none` + `1` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter8/RieszFischer.lean` | 1/2 (§8.3) | `TINT-THM-00043`, `TINT-COR-00014` | 6 | `2` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter8/DensitySeparability.lean` | 2/2 (§8.4) | `TINT-PRO-00040`, `TINT-DEF-00036`, `TINT-THM-00044`, `TINT-CEX-00021` | 17 | `2` `none` + `2` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter8/ConvergenceModesLusin.lean` | 2/2 (§8.5) | `TINT-DEF-00037`, `TINT-PRO-00041`, `TINT-THM-00045`, `TINT-CEX-00022`, `TINT-THM-00046` | 16 | `3` `none` + `2` `AC_omega` | `proof-review` |
| `TratadoIntegracion/Chapter8/HilbertDuality.lean` | 2/2 (§8.6) | `TINT-DEF-00038`, `TINT-THM-00047`, `TINT-THM-00048`, `TINT-PRO-00042`, `TINT-CEX-00023` | 17 | `2` `none` + `3` `AC_omega` | `proof-review` |
| **Total Capítulo 8** | **1–2/2** | **25/25 nodos C08** | **112** | **`15` `none` + `10` `AC_omega` (`0` `AC` pleno)** | **`proof-review`** |

### Detalle de nodos — Fase 1/2 (§§8.2–8.3, `11` nodos, `62` declaraciones)

1. **`TINT-LEM-00011`** (`RealPowersLp.lean`, `none`): exponencial propia `TINT_LEM_00011_exp := ∑' m, t^m / m!` (autónoma, sin importar `ChangeOfVariables.lean`), derivada, ecuación funcional, positividad, biyectividad estrictamente creciente, logaritmo inverso `TINT_LEM_00011_ln`, potencias reales `TINT_LEM_00011_rpow`, desigualdad de Young con caso de igualdad `a^p = b^q`, y desigualdad elemental `(a + b)^p ≤ 2^(p - 1)(a^p + b^p)`.
2. **`TINT-DEF-00034`** (`RealPowersLp.lean`, `none`): exponente `TINT_DEF_00034_Exponent`, conjugado `TINT_DEF_00034_conjExponent`, identidad `1/p + 1/q = 1`, potencia extendida `TINT_DEF_00034_nnPow`, supremo esencial `TINT_DEF_00034_essSup` (con `‖f‖_∞ = 0` si `μ(X) = 0`), seminorma `TINT_DEF_00034_lpNorm` y clases `TINT_DEF_00034_InLp`, `TINT_DEF_00034_InLInf`.
3. **`TINT-PRO-00037`** (`RealPowersLp.lean`, `none`): finitud `μ`-c.t.p., representante real `TINT_PRO_00037_realRep`, cota esencial alcanzada `μ`-c.t.p., homogeneidad, invarianza `μ`-c.t.p. y caracterización `‖f‖_p = 0 ↔ f = 0` `μ`-c.t.p.
4. **`TINT-THM-00041`** (`RealPowersLp.lean`, `none`): desigualdad de Hölder para todos los pares conjugados `p, q ∈ [1, ∞]` y Cauchy–Schwarz (`p = q = 2`).
5. **`TINT-THM-00042`** (`RealPowersLp.lean`, `none`): suma sin `∞ - ∞` mediante representantes reales (`TINT_THM_00042_lpAdd`), desigualdad de Minkowski para todo `p ∈ [1, ∞]` y estructura vectorial/seminorma de `ℒ^p_ℝ(μ)`.
6. **`TINT-DEF-00035`** (`RealPowersLp.lean`, `none`): estructuras autocontenidas de espacio normado real, Cauchy, convergencia en norma, cerrado, denso, Banach, producto interno real, Hilbert, relación `μ`-c.t.p. y cociente `TINT_DEF_00035_LpQuotient`.
7. **`TINT-PRO-00038`** (`RealPowersLp.lean`, `none`): buena definición y estructura normada de `L^p(μ)`, caso degenerado `μ(X) = 0`, producto interno de `L²(μ)` y Cauchy–Schwarz.
8. **`TINT-PRO-00039`** (`RealPowersLp.lean`, `none`): para `μ(X) < +∞` y `1 ≤ p < r ≤ ∞`, cota `‖f‖_p ≤ μ(X)^(1/p - 1/r) ‖f‖_r` e inyección lineal continua `L^r(μ) ↪ L^p(μ)`.
9. **`TINT-CEX-00020`** (`RealPowersLp.lean`, `AC_omega`): inclusión estricta `L^r((0, 1)) ⊊ L^p((0, 1))` e incomparabilidad mutua de `L^p(ℝ)` y `L^r(ℝ)`.
10. **`TINT-THM-00043`** (`RieszFischer.lean`, `AC_omega`): completitud de `ℒ^p(μ)` (subsucesión convergente `μ`-c.t.p. y dominante `H ∈ ℒ^p(μ)` para `1 ≤ p < ∞`), completitud de `L^p(μ)` y espacio de Hilbert `L²(μ)`.
11. **`TINT-COR-00014`** (`RieszFischer.lean`, `AC_omega`): inmersión lineal isométrica de `(ℛ([0, 1])/∼_{λ₁}, d₂)` en `L²([0, 1], λ₁)`, convergencia exacta de las etapas `1_{K_m}` de SVC hacia `[1_K]` y convergencia de las truncaciones de `x^(-1/4)` hacia `[x^(-1/4)]`.

### Detalle de nodos — Fase 2/2 (§§8.4–8.6, `14` nodos, `50` declaraciones)

12. **`TINT-PRO-00040`** (`DensitySeparability.lean`, `none`): funciones simples reales de soporte de medida finita `𝒮_int(μ)`, inclusión `𝒮_int(μ) ⊆ ℒ^p(μ)`, aproximación puntual y en norma `L^p` (`1 ≤ p < ∞`) y densidad en `L^p(μ)`.
13. **`TINT-DEF-00036`** (`DensitySeparability.lean`, `none`): soporte `supportN`, espacio `C_c(ℝⁿ)`, escalonadas y escalonadas racionales sobre cajas racionales, operador de traslación `τ_h f(x) = f(x - h)` y separabilidad de espacios normados.
14. **`TINT-THM-00044`** (`DensitySeparability.lean`, `AC_omega`): para `n ≥ 1` y `1 ≤ p < ∞`, densidad de escalonadas racionales y de `C_c(ℝⁿ)` en `L^p(ℝⁿ, λ_n)`, continuidad fuerte de traslaciones `lim_{h→0} ‖τ_h f - f‖_p = 0`, y separabilidad de `L^p(ℝⁿ, λ_n)`.
15. **`TINT-CEX-00021`** (`DensitySeparability.lean`, `AC_omega`): fracaso en `L^∞(ℝ, λ₁)` de la continuidad de traslaciones (`‖τ_h H - H‖_∞ = 1`), de la densidad de continuas (`‖H - g‖_∞ ≥ 1/2`), y no separabilidad de `L^∞(ℝ, λ₁)` mediante la familia `{[1_{[0, t]}] : t ∈ (0, 1)}`.
16. **`TINT-DEF-00037`** (`ConvergenceModesLusin.lean`, `none`): convergencia en medida (`f_k →^μ f`) y convergencia casi uniforme (`f_k →^{c.u.} f`).
17. **`TINT-PRO-00041`** (`ConvergenceModesLusin.lean`, `none`): unicidad `μ`-c.t.p. del límite en medida, `L^p ⇒ en medida` (`1 ≤ p ≤ ∞`), `c.u. ⇒ μ-c.t.p. y en medida`, y extracción de F. Riesz (1909).
18. **`TINT-THM-00045`** (`ConvergenceModesLusin.lean`, `none`): teorema de Egorov (1911) en espacios de medida finita.
19. **`TINT-CEX-00022`** (`ConvergenceModesLusin.lean`, `AC_omega`): separación completa de los cuatro modos mediante máquina de escribir en `[0, 1]`, deriva al infinito en `ℝ` y pico creciente en `[0, 1]`.
20. **`TINT-THM-00046`** (`ConvergenceModesLusin.lean`, `AC_omega`): teorema de Lusin (1912) en `ℝⁿ` (regularidad interior por compactos propia sin importar Vitali) y extensión continua explícita en `[a, b]` por interpolación afín preservando cotas uniformes.
21. **`TINT-DEF-00038`** (`HilbertDuality.lean`, `none`): funcionales lineales acotados, norma de operador, espacio dual `V*`, ortogonalidad y complemento ortogonal `M^⊥`.
22. **`TINT-THM-00047`** (`HilbertDuality.lean`, `AC_omega`): identidad del paralelogramo, proyección ortogonal única sobre subespacios cerrados de `L²(μ)` y descomposición ortogonal `F = P_M F + (F - P_M F)` con Pitágoras.
23. **`TINT-THM-00048`** (`HilbertDuality.lean`, `AC_omega`): teorema de representación de Riesz–Fréchet en `L²(μ)` (isomorfismo lineal isométrico `L²(μ) ≃ (L²(μ))*` vía proyección sobre `ker Λ`, sin bases ortonormales ni `AC`).
24. **`TINT-PRO-00042`** (`HilbertDuality.lean`, `none`): emparejamiento de dualidad `Φ_G([f]) = ∫ f̃ g̃ dμ`, acotación `‖Φ_G‖ ≤ ‖G‖_q`, isometría `‖Φ_G‖ = ‖G‖_q` para todo `1 < p ≤ ∞`, e isometría para `p = 1, q = ∞` bajo `σ`-finitud de `μ`.
25. **`TINT-CEX-00023`** (`HilbertDuality.lean`, `AC_omega`): inmersión isométrica cerrada `C([0, 1]) ↪ L^∞([0, 1], λ₁)` y no representabilidad integral en `L¹([0, 1], λ₁)` del funcional de evaluación `δ₀` (sin Hahn–Banach ni `AC`).

## 2. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Capítulos 1–7 congelados (`C01_C07_DIFF_EXIT=0`):** sin modificaciones.
- **`lake build`:** `PASS` (`2252 jobs`, 0 errores, 0 warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `TOTAL=701 C08_TOTAL=112 C08_PHASE2=50 BAD=0 SORRY_AX=0` (`TINT_DEF_00035_RealInnerProductSpace` sin axiomas; el resto solo `[propext, Classical.choice, Quot.sound]`).
- **Escaneo estático y aislamiento fundacional:** `STATIC_FILES=40 STATIC_ERRORS=0`, `AC_LEAKS_C08=0`, `C8_FORBIDDEN_EXTRA=0`.

## 3. CI en GitHub Actions

- **Fase 1/2 (`main`, sin tag ni release):** commits `fe00856cb3e0c72d754832efbeb8ec4168e41fa1` → `77afd70f9744eae01ec485c2aa35dc81902a15c7`; run `50709385090` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50709385090`).
- **Fase 2/2 (`main`, sin tag ni release):** commit `4f1ea937beda4a60c5d1b88dc22a388d789bdf87`; run `50716132542` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50716132542`).
