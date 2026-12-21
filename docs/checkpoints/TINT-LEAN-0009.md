---
checkpoint-id: "TINT-LEAN-0009"
project-id: "TINT"
treatise-unit: "TINT-C08"
treatise-version: "1.0.0"
phase: "1/2 (Secciones 8.2–8.3)"
version: "0.1.0"
status: "proof-review"
date: "2026-12-20"
lean-toolchain: "leanprover/lean4:v4.32.1"
mathlib-rev: "520045ab14e26149ee970e2e617ca04b09bde5d6"
nodes-in-phase: 11
nodes-total-chapter: 25
nodes-accumulated: 170
nodes-target-total: 184
declarations-in-phase: 62
declarations-accumulated: 651
---

# `TINT-LEAN-0009` — Capítulo 8, Fase 1/2 (§§8.2–8.3) — `status: proof-review`

Formalización en nivel `lean-structural` sobre `ℝ` (sin atajos de teoría de la medida ni funciones trascendentes/espacios preconstruidos de Mathlib, y 100 % libre de `AC` pleno) de los **11 nodos de §§8.2–8.3** del Capítulo 8 (`TINT-C08 v1.0.0 — CLOSED`):

> **Estado:** `proof-review` (sin tag ni release `v0.9.0`; pendiente Fase 2/2 — §§8.4–8.6, 14 nodos — y cotejo semántico independiente).

## 1. Módulos y cobertura (`11/25` nodos C08 · `62` declaraciones auditadas)

| Módulo | Nodos `TINT-*` | Declaraciones | `choice-use` (tratado) | Estado |
| --- | --- | ---: | --- | --- |
| `TratadoIntegracion/Chapter8/RealPowersLp.lean` | `TINT-LEM-00011`, `TINT-DEF-00034`, `TINT-PRO-00037`, `TINT-THM-00041`, `TINT-THM-00042`, `TINT-DEF-00035`, `TINT-PRO-00038`, `TINT-PRO-00039`, `TINT-CEX-00020` | 56 | `8` `none` + `1` `AC_omega` (`TINT-CEX-00020`; 0 `AC` pleno) | `proof-review` |
| `TratadoIntegracion/Chapter8/RieszFischer.lean` | `TINT-THM-00043`, `TINT-COR-00014` | 6 | `AC_omega` (0 `AC` pleno) | `proof-review` |
| **Total Fase 1/2** | **11/25 nodos C08** | **62** | **100 % libre de `AC` pleno** | **`proof-review`** |

### Detalle de nodos formalizados

1. **`TINT-LEM-00011`** (`RealPowersLp.lean`): exponencial propia `TINT_LEM_00011_exp := ∑' m, t^m / m!` (autónoma, sin importar `Chapter7/ChangeOfVariables.lean`), derivada, ecuación funcional, positividad, biyectividad estrictamente creciente, logaritmo inverso `TINT_LEM_00011_ln`, potencias reales `TINT_LEM_00011_rpow`, desigualdad de Young con caso de igualdad `a^p = b^q`, y desigualdad elemental `(a + b)^p ≤ 2^(p - 1)(a^p + b^p)`.
2. **`TINT-DEF-00034`** (`RealPowersLp.lean`): exponente `TINT_DEF_00034_Exponent`, conjugado `TINT_DEF_00034_conjExponent`, identidad `1/p + 1/q = 1`, potencia extendida `TINT_DEF_00034_nnPow`, supremo esencial `TINT_DEF_00034_essSup` (con `‖f‖_∞ = 0` si `μ(X) = 0`), seminorma `TINT_DEF_00034_lpNorm` y clases `TINT_DEF_00034_InLp`, `TINT_DEF_00034_InLInf`.
3. **`TINT-PRO-00037`** (`RealPowersLp.lean`): finitud `μ`-c.t.p., representante real `TINT_PRO_00037_realRep`, cota esencial alcanzada `μ`-c.t.p., homogeneidad, invarianza `μ`-c.t.p. y caracterización `‖f‖_p = 0 ↔ f = 0` `μ`-c.t.p.
4. **`TINT-THM-00041`** (`RealPowersLp.lean`): desigualdad de Hölder para todos los pares conjugados `p, q ∈ [1, ∞]` (incluidos `(1, ∞)`, `(∞, 1)`, casos `0`/`+∞` y `1 < p < ∞` vía Young) y Cauchy–Schwarz (`p = q = 2`).
5. **`TINT-THM-00042`** (`RealPowersLp.lean`): suma sin `∞ - ∞` mediante representantes reales (`TINT_THM_00042_lpAdd`), desigualdad de Minkowski para todo `p ∈ [1, ∞]` y estructura vectorial/seminorma de `ℒ^p_ℝ(μ)`.
6. **`TINT-DEF-00035`** (`RealPowersLp.lean`): estructuras autocontenidas de espacio normado real, Cauchy, convergencia en norma, cerrado, denso, Banach, producto interno real, Hilbert, relación `μ`-c.t.p. y cociente `TINT_DEF_00035_LpQuotient`.
7. **`TINT-PRO-00038`** (`RealPowersLp.lean`): buena definición de suma, producto escalar, opuesto, norma `‖·‖_p`, estructura normada del cociente `L^p(μ)`, caso degenerado `μ(X) = 0`, producto interno de `L²(μ)` y Cauchy–Schwarz.
8. **`TINT-PRO-00039`** (`RealPowersLp.lean`): para `μ(X) < +∞` y `1 ≤ p < r ≤ ∞`, cota `‖f‖_p ≤ μ(X)^(1/p - 1/r) ‖f‖_r` e inyección lineal continua `L^r(μ) ↪ L^p(μ)`.
9. **`TINT-CEX-00020`** (`RealPowersLp.lean`): funciones `x^(-α)` en `(0, 1)` y `x^(-1/p)` en `[1, +∞)` integradas vía TFC II + Beppo Levi demostrando la inclusión estricta `L^r((0, 1)) ⊊ L^p((0, 1))` y la incomparabilidad mutua de `L^p(ℝ)` y `L^r(ℝ)`.
10. **`TINT-THM-00043`** (`RieszFischer.lean`): completitud de `ℒ^p(μ)` (con subsucesión convergente `μ`-c.t.p. y dominante no negativa `H ∈ ℒ^p(μ)` para `1 ≤ p < ∞`), completitud de `L^p(μ)` (`TINT_DEF_00035_IsBanachSpace`) y estructura de espacio de Hilbert de `L²(μ)` (`TINT_DEF_00035_IsHilbertSpace`).
11. **`TINT-COR-00014`** (`RieszFischer.lean`): medida restringida `lebesgueIcc01`, inmersión lineal isométrica de `(ℛ([0, 1])/∼_{λ₁}, d₂)` en `L²([0, 1], λ₁)`, convergencia exacta de las etapas `1_{K_m}` de Smith–Volterra–Cantor hacia `[1_K]` con `‖[1_{K_m}] - [1_K]‖₂² = 2^{-(m+1)}`, y convergencia de las truncaciones de `x^(-1/4)` hacia `[x^(-1/4)]` vía convergencia dominada (`TINT-THM-00031`).

## 2. Verificación local e invariantes

- **Pines congelados (`PIN_DIFF_EXIT=0`):** `lean-toolchain` (`leanprover/lean4:v4.32.1`), `lakefile.toml` (`autoImplicit = false`, `warningAsError = true`), `lake-manifest.json` (`Mathlib 520045ab14e26149ee970e2e617ca04b09bde5d6`).
- **Capítulos 1–7 congelados (`C01_C07_DIFF_EXIT=0`):** sin modificaciones.
- **`lake build`:** `PASS` (0 errores, 0 warnings).
- **`lake env lean TratadoIntegracion/Audit.lean`:** `TOTAL=651 C08_PHASE1=62 BAD=0 SORRY_AX=0` (solo `[propext, Classical.choice, Quot.sound]`).
- **Escaneo anti-atajos y anti-fugas de `AC`:** `AC_LEAKS_C08=0`, 0 `sorry`/`admit`/`axiom`/`unsafe`, 0 imports/usos de `MeasureTheory`, `intervalIntegral`, `Mathlib.Data.ENNReal`, `EReal`, `Real.exp`, `Real.log`, `Real.rpow`, `InnerProductSpace`, `CompleteSpace`, `NormedSpace` ni `ChangeOfVariables.lean` en `Chapter8/`.

## 3. CI en GitHub Actions

- **Commits (`main`, sin tag ni release):** `fe00856cb3e0c72d754832efbeb8ec4168e41fa1` (código Fase 1/2; run `50709014680`: compilación + 651 `#print axioms` PASS, 2 falsos positivos de docstring en `RieszFischer.lean:9`) → `77afd70f9744eae01ec485c2aa35dc81902a15c7` (docstring reescrito)
- **Run ID / URL (`Lean CI`):** `50709385090` — **PASS** (`https://github.com/lachenmann/tratado-integracion-lean/actions/runs/50709385090`)
