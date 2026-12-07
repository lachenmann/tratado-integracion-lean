# Registro de cambios (`tratado-integracion-lean`)

## [Unreleased] — `TINT-LEAN-0008` (`proof-review` — Capítulo 7)

### Añadido (`TINT-LEAN-0008-A`, Fase 1 §§7.2–7.4 — `16/24` nodos, `49` declaraciones)
- `TratadoIntegracion/Chapter7/ExtensionCompletion.lean` (§7.2, `6` nodos, `17` declaraciones: `4` `none` + `2` `AC_omega`): premedidas y sistemas `π`/`λ` (`TINT-DEF-00029`), teorema `π`-`λ` de Dynkin (`TINT-THM-00034`), unicidad de medidas `σ`-finitas (`TINT-COR-00010`), teorema de extensión de Carathéodory–Hahn (`TINT-THM-00035`), y completación de espacios de medida (`TINT-DEF-00030`, `TINT-PRO-00034`).
- `TratadoIntegracion/Chapter7/ProductMeasure.lean` (§7.3, `5` nodos, `20` declaraciones: `3` `none` + `1` `AC_omega` + `1` hoja aislada **`AC`**): `σ`-álgebra producto y secciones (`TINT-DEF-00031`, `TINT-PRO-00035`), existencia y unicidad de la medida producto `μ × ν` (`TINT-THM-00036`), factorización de Borel y completación de Lebesgue `λ_{m+n} = \overline{λ_m × λ_n}` (`TINT-PRO-00036`), y contraejemplo aislado de no completitud del producto `ℒ(ℝ) ⊗ ℒ(ℝ)` usando `TINT_THM_00027_vitaliSet` (`TINT-CEX-00019`, hoja aislada **`AC`**).
- `TratadoIntegracion/Chapter7/FubiniTonelli.lean` (§7.4, `5` nodos, `12` declaraciones: `3` `none` + `2` `AC_omega`, sin referencia a `TINT-CEX-00019`): Teorema de Tonelli (`TINT-THM-00037`), Teorema de Fubini (`TINT-THM-00038`), versión para la completación (`TINT-COR-00011`), contraejemplo de la diagonal bajo `λ₁ × #` (`TINT-CEX-00017`) y banda alternada en `ℕ × ℕ` (`TINT-CEX-00018`).
- `TratadoIntegracion/Audit.lean` actualizado a `538` declaraciones (`BAD=0`, `SORRY_AX=0`, `STATIC_VIOLATIONS=0`, `PIN_DIFF_EXIT=0`) y acta técnica `docs/checkpoints/TINT-LEAN-0008.md` en `status: proof-review`.

## [0.7.0] — 2026-12-06 (`TINT-LEAN-0007`, `closed v1.0.0` — Capítulos 1–6 completos `135/135` nodos)

### Añadido y cerrado (`TINT-LEAN-0007` — Certificación completa y cierre del Capítulo 6, §§6.2–6.7, `23/23` nodos)
- **Fase 1 (`TINT-LEAN-0007-A`, §§6.2–6.4 — `14/23` nodos, `47` declaraciones; commit `92d2582069e880986ec72a824dd5cc1b75b9944e`, `Lean CI` run `47685158596` PASS):**
  - `TratadoIntegracion/Chapter6/MeasurableFunctions.lean` (§6.2, `5` nodos, `23` declaraciones, `choice-use: none`): `σ`-álgebra traza, funciones medibles extendidas/no negativas/reales/Borel/Lebesgue, caracterización por los cuatro rayos y Borel, estabilidad algebraica y bajo extremos/límites numerables, funciones simples no negativas y aproximación simple diádica (`TINT-THM-00028`).
  - `TratadoIntegracion/Chapter6/LebesgueIntegralNN.lean` (§6.3, `5` nodos, `15` declaraciones, `choice-use: none`): integral en Etapa 1 (independencia de la representación por átomos medibles, linealidad, monotonía, medida inducida), integral en Etapa 2 por supremo de simples, relación `μ`-c.t.p. con envoltura medible nula y propiedades básicas (consistencia, homogeneidad, Markov, anulación e invariancia `μ`-c.t.p.).
  - `TratadoIntegracion/Chapter6/MonotoneFatou.lean` (§6.4, `4` nodos, `9` declaraciones: `3` `none` + `1` `AC_omega`): Teorema de Convergencia Monótona (Beppo Levi 1906), aditividad/linealidad/serie de Beppo Levi/medida inducida, Lema de Fatou (1906) y los tres contraejemplos de desigualdad estricta y fracaso decreciente (`TINT-CEX-00014` bajo `λ₁`).
- **Fase 2 (`TINT-LEAN-0007-B`, §§6.5–6.7 — `+9/23` → `23/23` nodos, `+30` → `77` declaraciones C06; commit `4f8086aeba7acf10923aa2c55edfc963e9a3110c`, `Lean CI` run `47690504704` PASS):**
  - `TratadoIntegracion/Chapter6/DominatedConvergence.lean` (§6.5, `5` nodos, `20` declaraciones: `4` `none` + `1` `AC_omega`): integral de Lebesgue en Etapa 3 (`ℒ¹(μ)`), linealidad/monotonía/desigualdad triangular/invariancia c.t.p./`σ`-aditividad (`TINT-PRO-00033`), Teorema de Convergencia Dominada de Lebesgue 1908 en espacios de medida arbitrarios (`TINT-THM-00031`), convergencia acotada, continuidad y derivación paramétrica de Leibniz bajo el signo integral (`TINT-COR-00008`), y los tres contraejemplos que prueban la esencialidad de la dominante `g ∈ ℒ¹` (`TINT-CEX-00015`).
  - `TratadoIntegracion/Chapter6/RiemannComparisonVolterra.lean` (§§6.6–6.7, `4` nodos, `10` declaraciones, `AC_omega` heredado de `λ₁`): envolventes diádicas Borel-medibles, inclusión `ℛ([a, b]) ⊂neq ℒ¹([a, b], λ₁)` con coincidencia de integrales y resolución completa de la Crisis I (`TINT-THM-00032`: Dirichlet, `1_K` de SVC y convergencia `L¹` de `TINT-CEX-00010`), escalera armónica alternada impropiamente Riemann-integrable fuera de `ℒ¹([0, +∞), λ₁)` (`TINT-CEX-00016`), TFC de Lebesgue para derivadas acotadas (`TINT-THM-00033`) y rescate completo de la función de Volterra de 1881 cerrando la Crisis III (`TINT-COR-00009`).
- **Cierre oficial `v0.7.0`:** completados y cerrados los **Capítulos 1–6 (`135/135` nodos, `489` declaraciones en `pass`, `0` en `proof-review`; en C06: `17` `none`, `6` `AC_omega`, `0` `AC`)** con `Build completed successfully (2242 jobs)`, `TOTAL=489 BAD=0 SORRY_AX=0`, `0` violaciones estáticas en 30 archivos, `PIN_DIFF_EXIT=0` y cotejo semántico línea a línea **PASS (0 bloqueantes)**; acta técnica cerrada en `docs/checkpoints/TINT-LEAN-0007.md` (`closed v1.0.0`) y release pública `v0.7.0`.

## [0.6.0] — 2026-12-04 (`TINT-LEAN-0006`, `closed v1.0.0` — Capítulos 1–5 completos `112/112` nodos)

### Añadido y cerrado (`TINT-LEAN-0006` — Certificación completa y cierre del Capítulo 5, §§5.2–5.7, `24/24` nodos)
- **Fase 1 (`TINT-LEAN-0006-A`, §§5.2–5.4 — `16/24` nodos, `92` declaraciones, `choice-use: none`; commit `190da8bc3bf9148e7b74ac99dfa14944faf1ed1c`, `Lean CI` run `47450890320` PASS):**
  - `TratadoIntegracion/Chapter5/ExtendedReals.lean` (5 nodos, 41 declaraciones): construcción propia de `ExtReal` y `NNExtReal`, convención local `TINT-CNV-00002`, completitud de orden, biyección triangular de Cantor vía `TINT_PRO_00001_sum_naturals` y teorema de Tonelli discreto.
  - `TratadoIntegracion/Chapter5/SigmaAlgebrasBorel.lean` (6 nodos, 32 declaraciones): `σ`-álgebras, topología `ℓ_∞` en `ℝⁿ`, Heine–Borel por bisección diádica determinista sin elección, `ℬ(ℝⁿ)`/`ℬ(ℝ)` y equivalencia de todos sus generadores.
  - `TratadoIntegracion/Chapter5/Caratheodory.lean` (5 nodos, 19 declaraciones): medidas abstractas, continuidad monótona, contraejemplo de la medida de conteo sobre `ℕ` (`TINT-CEX-00013`), medidas exteriores y Teorema de Carathéodory (1914) sin elección.
- **Fase 2 (`TINT-LEAN-0006-B`, §§5.5–5.7 — `+8/24` → `24/24` nodos, `+31` declaraciones; commit `bc5e4b6f6058cc7f1d2ef1362d0f88865a461d08`, `Lean CI` run `47454161537` PASS):**
  - `TratadoIntegracion/Chapter5/LebesgueMeasure.lean` (5 nodos, 20 declaraciones): `λ_n*`, `ℒ(ℝⁿ)`, `λ_n` y `λ₁` (`TINT-DEF-00022` `none`), `σ`-subaditividad bajo `AC_omega` y equivalencia con la medida nula elemental (`TINT-PRO-00027` `AC_omega`), subaditividad finita de cajas (`TINT-LEM-00008` `none`), volumen de cajas, `ℬ(ℝⁿ) ⊆ ℒ(ℝⁿ)`, completitud, `σ`-finitud y extensión exacta de Peano–Jordan (`TINT-THM-00025` `AC_omega`), y medidas de `ℚ` (`0`), Cantor `C` (`0`) y SVC `K` (`1/2`) (`TINT-COR-00006` `AC_omega`).
  - `TratadoIntegracion/Chapter5/RegularityVitali.lean` (3 nodos, 11 declaraciones): invariancia por traslaciones, escalado `|c|^n` y reflexiones (`TINT-PRO-00028` `AC_omega`), caracterización quíntuple y regularidad exterior por abiertos e interior por compactos (`TINT-THM-00026` `AC_omega`), y Teorema de Vitali (1905) bajo elección plena **`AC`** (`TINT-THM-00027` **`AC`**: conjunto no medible, rigidez interna e imposibilidad de medida universal invariante sobre `𝒫(ℝ)`).
- **Cierre oficial `v0.6.0`:** completados y cerrados los **Capítulos 1–5 (`112/112` nodos, `412` declaraciones en `pass`, `18` `none` + `5` `AC_omega` + `1` `AC` en C05)** con `Build completed successfully (2237 jobs)`, `TOTAL=412 BAD=0 SORRY_AX=0`, `0` violaciones estáticas en 25 archivos, `PIN_DIFF_EXIT=0` y cotejo semántico línea a línea **PASS (0 bloqueantes)**; acta técnica cerrada en `docs/checkpoints/TINT-LEAN-0006.md` (`closed v1.0.0`) y release pública `v0.6.0`.

## [0.5.0] — 2026-12-04 (`TINT-LEAN-0005`, `closed v1.0.0` — Parte I completa `88/88` nodos)

### Añadido y cerrado (`TINT-LEAN-0005` — Certificación completa y cierre del Capítulo 4, §§4.2–4.5, `17/17` nodos)
- Módulo `TratadoIntegracion/Chapter4/UniformLimits.lean` certificando 3 nodos de §4.2 (`TINT-THM-00019`, `TINT-CEX-00010`, `TINT-CEX-00011`; 6 declaraciones, `choice-use: none`).
- Módulo `TratadoIntegracion/Chapter4/SmithVolterraCantor.lean` certificando 2 nodos de §4.3 (`TINT-EXA-00004`, `TINT-PRO-00019`; 14 declaraciones, `choice-use: none`, sin `MeasureTheory`).
- Módulo `TratadoIntegracion/Chapter4/QuadraticIncompleteness.lean` certificando 5 nodos de §4.4 (`TINT-DEF-00012`, `TINT-PRO-00020`, `TINT-LEM-00006`, `TINT-THM-00020`, `TINT-CEX-00012`; 15 declaraciones, `choice-use: none`).
- Módulo `TratadoIntegracion/Chapter4/Volterra.lean` certificando 7 nodos de §4.5 (`TINT-DEF-00013`, `TINT-PRO-00021` [construcción propia de `sin`, `cos`, `π` desde series de potencias], `TINT-LEM-00007`, `TINT-DEF-00014`, `TINT-PRO-00022`, `TINT-THM-00021`, `TINT-COR-00005`; 17 declaraciones, `choice-use: none`).
- Completada y cerrada la **Parte I completa (Capítulos 1–4: `88/88` nodos, `289` declaraciones en `pass`)** con `TOTAL=289 BAD=0 SORRY_AX=0`, `0` violaciones estáticas, `0` warnings y cotejo semántico línea a línea **PASS (0 bloqueantes)**; código en `15b3486acaf68a5f5d9c944a10d4728e6ae2b165` (`Lean CI` run `47268959587` PASS), acta técnica `docs/checkpoints/TINT-LEAN-0005.md` (`closed v1.0.0`) y release pública `v0.5.0`.

## [0.4.0] — 2026-12-04 (`TINT-LEAN-0004`, `closed v1.0.0`)

### Añadido y cerrado (`TINT-LEAN-0004` — Certificación completa y cierre del Capítulo 3, §§3.2–3.5, `24/24` nodos)
- Módulo `TratadoIntegracion/Chapter3/OscillationMeasureZero.lean` certificando 6 nodos de §3.2 (`TINT-DEF-00006`, `TINT-PRO-00013`, `TINT-DEF-00007`, `TINT-PRO-00014`, `TINT-CEX-00007`, `TINT-LEM-00005` [`AC_omega`]; 24 declaraciones, sin importaciones de `MeasureTheory`).
- Módulo `TratadoIntegracion/Chapter3/LebesgueVitaliCantor.lean` certificando 4 nodos de §3.3 (`TINT-THM-00013` [`AC_omega`], `TINT-COR-00004` [`AC_omega`], `TINT-EXA-00003`, `TINT-PRO-00015`; 11 declaraciones, incluyendo la no numerabilidad de Cantor por recursión determinista y la integrabilidad directa de `1_C` por Darboux sin `AC_omega`).
- Módulo `TratadoIntegracion/Chapter3/MultipleRiemann.lean` certificando 6 nodos de §3.4 (`TINT-DEF-00008`, `TINT-PRO-00016`, `TINT-THM-00014` [Fubini], `TINT-DEF-00009`, `TINT-THM-00015` [caracterización de Peano–Jordan], `TINT-CEX-00008`; 36 declaraciones, `choice-use: none`).
- Módulo `TratadoIntegracion/Chapter3/RiemannStieltjes.lean` certificando 8 nodos de §3.5 (`TINT-DEF-00010`, `TINT-PRO-00017`, `TINT-THM-00016`, `TINT-THM-00017` [partes], `TINT-DEF-00011`, `TINT-PRO-00018`, `TINT-THM-00018` [Jordan + BV], `TINT-CEX-00009`; 36 declaraciones, `choice-use: none`).
- Completados y cerrados los **Capítulos 1–3 (`71/71` nodos, `237` declaraciones en `v0.4.0`)** con `TOTAL=237 BAD=0 SORRY_AX=0`, `0` violaciones estáticas, `0` warnings y cotejo semántico línea a línea **PASS (0 bloqueantes)**; commit etiquetado `19a1d4db12a98320080f3c0d330c67c4cbda3d63` (código `8a90aacd0b0266ab1dfc6f8d96cc0c4829c3162f`, `Lean CI` run `47264638851` PASS), acta técnica `docs/checkpoints/TINT-LEAN-0004.md` (`closed v1.0.0`) y release pública `v0.4.0`.

## [0.3.0] — 2026-12-04 (`TINT-LEAN-0003`, `closed v1.0.0`)

### Añadido (`TINT-LEAN-0003` — Certificación completa y cierre del Capítulo 2, `24/24` nodos)
- Módulo `TratadoIntegracion/Chapter2/Partitions.lean` certificando 3 nodos de §2.2 (`TINT-DEF-00003`, `TINT-LEM-00003`, `TINT-THM-00005`; 23 declaraciones, incluyendo particiones vía `Finset.orderEmbOfFin`, refinamiento común único, reagrupación `sum_regroup`, partición en un nodo interior `sum_split_at_node`, teorema de Cauchy vía Heine–Cantor y realización de `TINT_DEF_00001_AdditiveAreaFamily` sobre `C([a, b])`).
- Módulo `TratadoIntegracion/Chapter2/Darboux.lean` certificando 5 nodos de §§2.3.1–2.3.5 (`TINT-DEF-00004`, `TINT-PRO-00009`, `TINT-DEF-00005`, `TINT-NOT-00002`, `TINT-THM-00006`; 15 declaraciones).
- Módulo `TratadoIntegracion/Chapter2/RiemannEquiv.lean` certificando 2 nodos de §§2.3.6–2.3.7 (`TINT-LEM-00004`, `TINT-THM-00007`; 3 declaraciones).
- Módulo `TratadoIntegracion/Chapter2/AlgebraProperties.lean` certificando 5 nodos de §2.4 (`TINT-THM-00008`, `TINT-PRO-00010`, `TINT-PRO-00011`, `TINT-CNV-00001`, `TINT-COR-00003`; 18 declaraciones).
- Módulo `TratadoIntegracion/Chapter2/Pathologies.lean` certificando 5 nodos de §2.5 (`TINT-CEX-00004`, `TINT-CEX-00005`, `TINT-EXA-00002`, `TINT-PRO-00012`, `TINT-CEX-00006`; 11 declaraciones).
- Módulo `TratadoIntegracion/Chapter2/FTC.lean` certificando 4 nodos de §2.6 (`TINT-THM-00009`, `TINT-THM-00010`, `TINT-THM-00011`, `TINT-THM-00012`; 5 declaraciones).
- Completados y cerrados los **Capítulos 1 y 2 (`47/47` nodos: `23/23` C01 + `24/24` C02; `130` declaraciones en `v0.3.0`)** con `0` violaciones estáticas, `0` warnings y cotejo semántico línea a línea **PASS (0 bloqueantes)**; commit etiquetado `6a3e9ac6e51286914181cbd8881d009edfe17208`, release `v0.3.0`; acta técnica `docs/checkpoints/TINT-LEAN-0003.md` (`status: closed`, `v1.0.0`).

## [0.2.0] — 2026-12-03 (`TINT-LEAN-0002`, `closed v1.0.0`)

### Añadido
- Módulo `TratadoIntegracion/Chapter1/Archimedes.lean` certificando 4 nodos de §§1.4–1.5 (`TINT-PRO-00005`, `TINT-THM-00002`, `TINT-PRO-00006`, `TINT-CEX-00002`; 12 declaraciones).
- Módulo `TratadoIntegracion/Chapter1/Fermat.lean` certificando 4 nodos de §1.6 (`TINT-DEF-00002`, `TINT-PRO-00007`, `TINT-LEM-00002`, `TINT-THM-00003`; 17 declaraciones, construcción propia de raíces `q`-ésimas y potencias racionales sin `Real.rpow`).
- Módulo `TratadoIntegracion/Chapter1/BarrowDirichlet.lean` certificando 6 nodos de §§1.7–1.8 (`TINT-THM-00004`, `TINT-NOT-00001`, `TINT-COR-00002`, `TINT-CEX-00003`, `TINT-EXA-00001`, `TINT-PRO-00008`; 11 declaraciones).
- Completado y cerrado el **Capítulo 1 (`23/23` nodos, `55` declaraciones)** auditado en `TratadoIntegracion/Audit.lean` (`0` violaciones estáticas, `0` warnings, cotejo semántico línea a línea PASS; commit `54f8a268324dee7ee0b2162ec4a99a36b299a203`, release `v0.2.0`).
- Acta técnica de checkpoint `docs/checkpoints/TINT-LEAN-0002.md` (`status: closed`, `v1.0.0`).

## [0.1.0] — 2026-12-02 (`TINT-LEAN-0001`)

### Añadido
- Infraestructura base del repositorio público de verificación formal en Lean 4 para el *Tratado de integración* (`TINT`), fijada en Lean `v4.32.1` y Mathlib `v4.32.1` (`520045ab14e26149ee970e2e617ca04b09bde5d6`), con `autoImplicit = false` y `warningAsError = true`.
- Módulo `TratadoIntegracion/Chapter1/PowerSums.lean` certificando 4 nodos del Capítulo 1 (`TINT-PRO-00001`, `TINT-PRO-00002`, `TINT-COR-00001`, `TINT-PRO-00003`).
- Módulo `TratadoIntegracion/Chapter1/Exhaustion.lean` certificando 5 nodos del Capítulo 1 (`TINT-THM-00001`, `TINT-LEM-00001`, `TINT-CEX-00001`, `TINT-DEF-00001`, `TINT-PRO-00004`).
- Módulo central de auditoría `TratadoIntegracion/Audit.lean` con `#print axioms` sobre todas las declaraciones certificadas.
- Flujo de integración continua `.github/workflows/ci.yml` (`lake exe cache get`, `lake build`, `TratadoIntegracion/Audit.lean` y escaneo estático anti-`sorry` / anti-`MeasureTheory`).
