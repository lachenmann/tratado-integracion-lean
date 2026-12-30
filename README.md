# Tratado de integración — Verificación formal en Lean 4 (`tratado-integracion-lean`)

Capa de certificación formal en Lean 4 del ***Tratado de integración: teoría e historia de la integral*** (`TINT`), de **A. Peña** (extensión formal especializada del [*Tratado moderno de Análisis*](https://github.com/lachenmann/tratado-analisis-lean), `TA`).

## Relación normativa

El texto matemático en Markdown de la bóveda canónica (`Tratado de integración/`) sigue siendo la única fuente normativa del tratado. Este repositorio actúa como segundo sistema de control de calidad (`prueba humana completa + DAG deductivo + certificación en Lean 4`).

## Nivel de certificación y política anti-atajos (`DQA-14`)

- **Nivel:** `lean-structural` sobre el cuerpo ordenado completo arquimediano `ℝ` de Mathlib (que corresponde al suelo heredado de las unidades cerradas de `TA` Capítulos 0–20 conforme a `TINT-0001` §§1–3).
- **Construcción propia:** todas las definiciones y teoremas propios de `TINT` (funcional de área admisible, principio de exhaución, particiones, sumas de Cauchy–Riemann y Darboux, oscilación, contenido nulo, medida nula elemental, Peano–Jordan, Riemann–Stieltjes y variación acotada) se construyen y demuestran desde cero.
- **Prohibición estricta en Capítulos 1–17:** no se importan `Mathlib.MeasureTheory`, `intervalIntegral`, `MeasureTheory.Integral`, `Mathlib.Data.ENNReal`, `EReal`, `Real.sin`, `Real.cos`, `Real.pi`, `Real.exp`, `Real.log`, `Real.rpow`, `Matrix.det` ni equivalentes de teoría de la medida o integración de Mathlib (y en C16–C17 tampoco Urysohn/Tietze/Tychonoff/Haar de Mathlib ni `Mathlib.Topology.*` en `LCHTopologyUrysohn.lean`). El Capítulo 8 es **100 % libre de `AC` pleno**, los Capítulos 9–15 son **100 % libres de `AC` pleno y de `DC`** (`0` referencias a Vitali ni Hahn–Banach), el Capítulo 16 es **100 % libre de `AC` pleno** (`7 none + 2 AC_omega + 8 DC + 0 AC`, `AC_LEAKS_C16=0`), y el Capítulo 17 es **100 % libre de `AC` pleno** (`5 none + 1 AC_omega + 10 DC + 2 BPI + 0 AC`, `AC_LEAKS_C17=0`, con `BPI` quirúrgicamente confinado a `TINT-LEM-00026`/`TINT-THM-00091` y `BPI_LEAKS_PHASE2=0`). En el Capítulo 11, además, los cuatro módulos abstractos de §§11.2–11.5 no importan `Chapter9/` ni `Chapter10/` (`DQA-16`). En el Capítulo 13, `CousinGauge.lean` y `HKIntegralBasic.lean` importan exclusivamente `Chapter2/` y Mathlib elemental (`DQA-17`, `DQA-18`). En el Capítulo 14, `AbsoluteHKLattice.lean` es `100 % choice-use: none` con `0` imports de medida de Lebesgue (`DQA-18`). En los Capítulos 15–17, todos los módulos de `Chapter15/`, `Chapter16/` y `Chapter17/` tienen `0` imports directos y `0` imports transitivos de `Chapter5/RegularityVitali.lean` y de `Chapter7/ProductMeasure.lean` (`DQA-18`, `AC_LEAKS_C15=0`, `AC_LEAKS_C16=0`, `AC_LEAKS_C17=0`).
- **Integridad:** cero `sorry`, cero `admit`, cero `axiom` local, cero `unsafe`, `autoImplicit = false` y `warningAsError = true`.

## Versionado fijado

| Componente | Pin fijado |
|---|---|
| Lean 4 | `leanprover/lean4:v4.32.1` |
| Mathlib | `v4.32.1` (`520045ab14e26149ee970e2e617ca04b09bde5d6`) |
| Última release cerrada | [`v0.18.0`](https://github.com/lachenmann/tratado-integracion-lean/releases/tag/v0.18.0) (**Capítulos 1–17 completos al 100 % — Tomo I, Tomo II y Parte V del Tomo III cerrados — *Invariancia y simetría: la medida de Haar***: **345/345 nodos**, **1 149 declaraciones** en `pass`, `0` en `proof-review`, `0 sorry`, `0` atajos externos, `0` violaciones estáticas, `0` fugas de `AC` pleno en C08–C17, `BPI_LEAKS_PHASE2=0` en C17, `DQA-16` verificado en C11, `DQA-17`/`DQA-18` verificados en C13–C17; en C17: `5 none + 1 AC_omega + 10 DC + 2 BPI + 0 AC`, `0` imports directos ni transitivos de `RegularityVitali`/`ProductMeasure`/`LinearLebesgue`; releases `v0.1.0`–`v0.18.0`; actas [C01](docs/checkpoints/TINT-LEAN-0002.md), [C02](docs/checkpoints/TINT-LEAN-0003.md), [C03](docs/checkpoints/TINT-LEAN-0004.md), [C04](docs/checkpoints/TINT-LEAN-0005.md), [C05](docs/checkpoints/TINT-LEAN-0006.md), [C06](docs/checkpoints/TINT-LEAN-0007.md), [C07](docs/checkpoints/TINT-LEAN-0008.md), [C08](docs/checkpoints/TINT-LEAN-0009.md), [C09](docs/checkpoints/TINT-LEAN-0010.md), [C10](docs/checkpoints/TINT-LEAN-0011.md), [C11](docs/checkpoints/TINT-LEAN-0012.md), [C12](docs/checkpoints/TINT-LEAN-0013.md), [C13](docs/checkpoints/TINT-LEAN-0014.md), [C14](docs/checkpoints/TINT-LEAN-0015.md), [C15](docs/checkpoints/TINT-LEAN-0016.md), [C16](docs/checkpoints/TINT-LEAN-0017.md), [C17](docs/checkpoints/TINT-LEAN-0018.md)) |
| Checkpoints activos (`proof-review`) | Ninguno (`0` nodos en `proof-review`; **`345/345` nodos en `pass`**) |

## Nodos certificados — Capítulo 1 (`23/23` nodos)

### `TINT-LEAN-0001` (`closed`, `v0.1.0` — §§1.2–1.3)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-PRO-00001` | §1.2.1 | `Chapter1/PowerSums.lean` | `TINT_PRO_00001_sum_naturals` | `none` |
| `TINT-PRO-00002` | §1.2.2 | `Chapter1/PowerSums.lean` | `TINT_PRO_00002_sum_squares` | `none` |
| `TINT-COR-00001` | §1.2.3 | `Chapter1/PowerSums.lean` | `TINT_COR_00001_archimedean_squares_bounds` | `none` |
| `TINT-PRO-00003` | §1.2.4 | `Chapter1/PowerSums.lean` | `TINT_PRO_00003_sum_cubes` | `none` |
| `TINT-THM-00001` | §1.3.1 | `Chapter1/Exhaustion.lean` | `TINT_THM_00001_exhaustion_unique`, `_tendsto`, `_monotone` | `none` |
| `TINT-LEM-00001` | §1.3.2 | `Chapter1/Exhaustion.lean` | `TINT_LEM_00001_eudoxus_archimedes` | `none` |
| `TINT-CEX-00001` | §1.3.3 | `Chapter1/Exhaustion.lean` | `TINT_CEX_00001_exhaustion_necessity` | `none` |
| `TINT-DEF-00001` | §1.3.4 | `Chapter1/Exhaustion.lean` | `TINT_DEF_00001_AdmissibleArea`, `_AdditiveAreaFamily` | `none` |
| `TINT-PRO-00004` | §1.3.5 | `Chapter1/Exhaustion.lean` | `TINT_PRO_00004_finite_additivity`, `_abs_bound`, `_const`, `_locality` | `none` |

### `TINT-LEAN-0002` (`closed`, `v0.2.0` — §§1.4–1.8)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-PRO-00005` | §1.4.1 | `Chapter1/Archimedes.lean` | `TINT_PRO_00005_parabolicHeight`, `_archTriangleRoof`, `_archTriangleArea`, `_triangle_area_formula`, `_quarter_ratio`, `_residual_heights` | `none` |
| `TINT-THM-00002` | §1.4.2 | `Chapter1/Archimedes.lean` | `TINT_THM_00002_quadrature_x_sq`, `_extZero`, `_quadrature_parabolic_segment` | `none` |
| `TINT-PRO-00006` | §1.5.1 | `Chapter1/Archimedes.lean` | `TINT_PRO_00006_sphere_volume` | `none` |
| `TINT-CEX-00002` | §1.5.2 | `Chapter1/Archimedes.lean` | `TINT_CEX_00002_segLength`, `_indivisibles_failure` | `none` |
| `TINT-DEF-00002` | §1.6.1 | `Chapter1/Fermat.lean` | `TINT_DEF_00002_nthRoot`, `_nthRoot_nonneg`, `_nthRoot_pow`, `_nthRoot_unique`, `_ratPowPair`, `_ratPow` | `none` |
| `TINT-PRO-00007` | §1.6.2 | `Chapter1/Fermat.lean` | `TINT_PRO_00007_well_defined`, `_ratPow_eq_pair`, `_ratPow_nonneg`, `_ratPow_zero`, `_ratPow_one`, `_algebra`, `_strictMono`, `_unit_interval` | `none` |
| `TINT-LEM-00002` | §1.6.3 | `Chapter1/Fermat.lean` | `TINT_LEM_00002_fermat_quotient_bounds` | `none` |
| `TINT-THM-00003` | §1.6.4 | `Chapter1/Fermat.lean` | `TINT_THM_00003_powerFun`, `_fermat_quadrature` | `none` |
| `TINT-THM-00004` | §1.7.1 | `Chapter1/BarrowDirichlet.lean` | `TINT_THM_00004_barrow_deriv`, `_barrow_weierstrass_bounds` | `none` |
| `TINT-NOT-00001` | §1.7.2 | `Chapter1/BarrowDirichlet.lean` | `TINT_NOT_00001_evalBar` | `none` |
| `TINT-COR-00002` | §1.7.3 | `Chapter1/BarrowDirichlet.lean` | `TINT_COR_00002_newton_leibniz`, `_admissible_unique` | `none` |
| `TINT-CEX-00003` | §1.7.4 | `Chapter1/BarrowDirichlet.lean` | `TINT_CEX_00003_stepFun`, `_stepArea`, `_continuity_essential` | `none` |
| `TINT-EXA-00001` | §1.8.1 | `Chapter1/BarrowDirichlet.lean` | `TINT_EXA_00001_dirichlet` | `none` |
| `TINT-PRO-00008` | §1.8.2 | `Chapter1/BarrowDirichlet.lean` | `TINT_PRO_00008_dirichlet_nowhere_continuous`, `_dirichlet_no_antiderivative` | `none` |

## Nodos certificados — Capítulo 2 (`24/24` nodos, `TINT-LEAN-0003`, `closed v1.0.0` / `v0.3.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00003` | §2.2.1 | `Chapter2/Partitions.lean` | `TINT_DEF_00003_Partition`, `_Tag`, `_leftTag`, `_riemannSum` | `none` |
| `TINT-LEM-00003` | §2.2.2 | `Chapter2/Partitions.lean` | `TINT_LEM_00003_sum_widths`, `_equidistant`, `_equidistant_mesh`, `_exists_equidistant_mesh_lt`, `_commonRefinement`, `_coverIdx`, `_coverIdx_spec`, `_coverIdx_unique`, `_mesh_le_of_refines`, `_sum_regroup`, `_commonRefinement_unique`, `_insertNode`, `_restrictLeft`, `_restrictRight`, `_sum_split_at_node` | `none` |
| `TINT-THM-00005` | §2.2.3 | `Chapter2/Partitions.lean` | `TINT_THM_00005_cauchy_exists_unique`, `_cauchyIntegral`, `_cauchyIntegral_spec`, `_cauchyAreaFamily` | `none` |
| `TINT-DEF-00004` | §2.3.1 | `Chapter2/Darboux.lean` | `TINT_DEF_00004_subInf`, `_subSup`, `_lowerSum`, `_upperSum` | `none` |
| `TINT-PRO-00009` | §2.3.2 | `Chapter2/Darboux.lean` | `TINT_PRO_00009_darboux_bounds`, `_refinement_mono`, `_lower_le_upper` | `none` |
| `TINT-DEF-00005` | §2.3.3 | `Chapter2/Darboux.lean` | `TINT_DEF_00005_lowerIntegral`, `_upperIntegral`, `_lower_le_upper`, `_DarbouxIntegrable` | `none` |
| `TINT-NOT-00002` | §2.3.4 | `Chapter2/Darboux.lean` | `TINT_NOT_00002_RiemannSet`, `_integral`, `_integral_eq_upper` | `none` |
| `TINT-THM-00006` | §2.3.5 | `Chapter2/Darboux.lean` | `TINT_THM_00006_darboux_criterion` | `none` |
| `TINT-LEM-00004` | §2.3.6 | `Chapter2/RiemannEquiv.lean` | `TINT_LEM_00004_tag_approx`, `_small_mesh_stability` | `none` |
| `TINT-THM-00007` | §2.3.7 | `Chapter2/RiemannEquiv.lean` | `TINT_THM_00007_darboux_iff_riemann` | `none` |
| `TINT-THM-00008` | §2.4.1 | `Chapter2/AlgebraProperties.lean` | `TINT_THM_00008_continuous_integrable`, `_monotone_integrable`, `_antitone_integrable` | `none` |
| `TINT-PRO-00010` | §2.4.2 | `Chapter2/AlgebraProperties.lean` | `TINT_PRO_00010_add`, `_smul`, `_mono`, `_bounds`, `_abs`, `_mul`, `_finite_mod` | `none` |
| `TINT-PRO-00011` | §2.4.3 | `Chapter2/AlgebraProperties.lean` | `TINT_PRO_00011_interval_additivity`, `_subinterval` | `none` |
| `TINT-CNV-00001` | §2.4.4 | `Chapter2/AlgebraProperties.lean` | `TINT_CNV_00001_orientedIntegral`, `_self`, `_of_lt`, `_swap` | `none` |
| `TINT-COR-00003` | §2.4.5 | `Chapter2/AlgebraProperties.lean` | `TINT_COR_00003_oriented_add`, `_riemannAreaFamily` | `none` |
| `TINT-CEX-00004` | §2.5.1 | `Chapter2/Pathologies.lean` | `TINT_CEX_00004_dirichlet_not_integrable` | `none` |
| `TINT-CEX-00005` | §2.5.2 | `Chapter2/Pathologies.lean` | `TINT_CEX_00005_invSqrt`, `_unbounded_not_integrable` | `none` |
| `TINT-EXA-00002` | §2.5.3 | `Chapter2/Pathologies.lean` | `TINT_EXA_00002_thomae`, `_thomae_rat`, `_thomae_zero`, `_thomae_irr`, `_den_minimal` | `none` |
| `TINT-PRO-00012` | §2.5.4 | `Chapter2/Pathologies.lean` | `TINT_PRO_00012_thomae_properties` | `none` |
| `TINT-CEX-00006` | §2.5.5 | `Chapter2/Pathologies.lean` | `TINT_CEX_00006_stepFun`, `_comp_not_integrable` | `none` |
| `TINT-THM-00009` | §2.6.1 | `Chapter2/FTC.lean` | `TINT_THM_00009_ftc1`, `_ftc1_continuous` | `none` |
| `TINT-THM-00010` | §2.6.2 | `Chapter2/FTC.lean` | `TINT_THM_00010_ftc2` | `none` |
| `TINT-THM-00011` | §2.6.3 | `Chapter2/FTC.lean` | `TINT_THM_00011_integration_by_parts` | `none` |
| `TINT-THM-00012` | §2.6.4 | `Chapter2/FTC.lean` | `TINT_THM_00012_change_of_variables` | `none` |

## Nodos certificados — Capítulo 3 (`24/24` nodos, `TINT-LEAN-0004`, `closed v1.0.0` / `v0.4.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00006` | §3.2.1 | `Chapter3/OscillationMeasureZero.lean` | `TINT_DEF_00006_setOsc`, `_pointOsc`, `_discontSet`, `_oscGeSet` | `none` |
| `TINT-PRO-00013` | §3.2.2 | `Chapter3/OscillationMeasureZero.lean` | `TINT_PRO_00013_setOsc_eq_sSup_abs_diff`, `_setOsc_mono`, `_continuousWithinAt_iff_pointOsc_zero`, `_oscGeSet_isClosed_isCompact`, `_discontSet_eq_iUnion` | `none` |
| `TINT-DEF-00007` | §3.2.3 | `Chapter3/OscillationMeasureZero.lean` | `TINT_DEF_00007_HasContentZero`, `_HasElementalMeasureZero` | `none` |
| `TINT-PRO-00014` | §3.2.4 | `Chapter3/OscillationMeasureZero.lean` | `TINT_PRO_00014_subset_mono`, `_finite_contentZero`, `_contentZero_imp_measureZero`, `_countable_measureZero`, `_rat_measureZero`, `_union_contentZero`, `_finset_biUnion_contentZero`, `_compact_measureZero_iff_contentZero`, `_interval_cover_length_gt`, `_interval_not_measureZero` | `none` |
| `TINT-CEX-00007` | §3.2.5 | `Chapter3/OscillationMeasureZero.lean` | `TINT_CEX_00007_rat_unit_cover_length_ge`, `_rat_unit_measureZero_not_contentZero` | `none` |
| `TINT-LEM-00005` | §3.2.6 | `Chapter3/OscillationMeasureZero.lean` | `TINT_LEM_00005_countable_iUnion_measureZero` | **`AC_omega`** |
| `TINT-THM-00013` | §3.3.1 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_THM_00013_lebesgue_vitali` | **`AC_omega`** |
| `TINT-COR-00004` | §3.3.2 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_COR_00004_comp_continuous`, `_div` | **`AC_omega`** |
| `TINT-EXA-00003` | §3.3.3 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_EXA_00003_cantorStage`, `_cantorSet` | `none` |
| `TINT-PRO-00015` | §3.3.4 | `Chapter3/LebesgueVitaliCantor.lean` | `TINT_PRO_00015_cantorLeft`, `_cantor_structure`, `_cantor_contentZero`, `_cantor_uncountable`, `_cantorIndicator`, `_cantorIndicator_properties` | `none` |
| `TINT-DEF-00008` | §3.4.1 | `Chapter3/MultipleRiemann.lean` | `TINT_DEF_00008_Rect`, `_ballInf`, `_ProdPartition`, `_SubIdx`, `_subRect`, `_Refines`, `_subInf`, `_subSup`, `_lowerSum`, `_upperSum`, `_lowerIntegral`, `_upperIntegral`, `_RiemannSet`, `_integral` | `none` |
| `TINT-PRO-00016` | §3.4.2 | `Chapter3/MultipleRiemann.lean` | `TINT_PRO_00016_vol_decomp`, `_darboux_bounds`, `_refinement_mono`, `_lower_le_upper`, `_darboux_criterion`, `_add`, `_smul`, `_mono` | `none` |
| `TINT-THM-00014` | §3.4.3 | `Chapter3/MultipleRiemann.lean` | `TINT_THM_00014_prodRect`, `_section`, `_fubini` | `none` |
| `TINT-DEF-00009` | §3.4.4 | `Chapter3/MultipleRiemann.lean` | `TINT_DEF_00009_boundary`, `_HasContentZeroN`, `_extZero`, `_indicator`, `_JordanMeasurable`, `_jordanContent` | `none` |
| `TINT-THM-00015` | §3.4.5 | `Chapter3/MultipleRiemann.lean` | `TINT_THM_00015_enclosing_independent`, `_jordanMeasurable_iff_boundary_contentZero` | `none` |
| `TINT-CEX-00008` | §3.4.6 | `Chapter3/MultipleRiemann.lean` | `TINT_CEX_00008_unitSquare`, `_ratSquare`, `_ratSquare_not_jordanMeasurable` | `none` |
| `TINT-DEF-00010` | §3.5.1 | `Chapter3/RiemannStieltjes.lean` | `TINT_DEF_00010_rsSum`, `_HasRSIntegral`, `_RSIntegrable`, `_rsIntegral`, `_dsLowerSum`, `_dsUpperSum` | `none` |
| `TINT-PRO-00017` | §3.5.2 | `Chapter3/RiemannStieltjes.lean` | `TINT_PRO_00017_unique`, `_zero_fun`, `_const_integrator`, `_add_left`, `_smul_left`, `_add_right`, `_smul_right`, `_ds_criterion`, `_id_eq_riemann` | `none` |
| `TINT-THM-00016` | §3.5.3 | `Chapter3/RiemannStieltjes.lean` | `TINT_THM_00016_continuous_integrable`, `_reduction_C1`, `_stepIntegrator`, `_step_mass` | `none` |
| `TINT-THM-00017` | §3.5.4 | `Chapter3/RiemannStieltjes.lean` | `TINT_THM_00017_integration_by_parts` | `none` |
| `TINT-DEF-00011` | §3.5.5 | `Chapter3/RiemannStieltjes.lean` | `TINT_DEF_00011_partitionVar`, `_IsBV`, `_totalVar`, `_totalVar_self` | `none` |
| `TINT-PRO-00018` | §3.5.6 | `Chapter3/RiemannStieltjes.lean` | `TINT_PRO_00018_bounded`, `_monotone_bv`, `_antitone_bv`, `_lipschitz_bv`, `_add`, `_smul`, `_interval_additivity` | `none` |
| `TINT-THM-00018` | §3.5.7 | `Chapter3/RiemannStieltjes.lean` | `TINT_THM_00018_jordan_decomposition`, `_continuous_bv_integrable` | `none` |
| `TINT-CEX-00009` | §3.5.8 | `Chapter3/RiemannStieltjes.lean` | `TINT_CEX_00009_stepRight`, `_stepLeft`, `_common_discontinuity_and_contrast` | `none` |

## Nodos certificados — Capítulo 4 (`17/17` nodos, `TINT-LEAN-0005`, `closed v1.0.0` / `v0.5.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-THM-00019` | §4.2.1 | `Chapter4/UniformLimits.lean` | `TINT_THM_00019_uniform_limit` | `none` |
| `TINT-CEX-00010` | §4.2.2 | `Chapter4/UniformLimits.lean` | `TINT_CEX_00010_ratPt`, `_dirichletApprox`, `_monotone_pointwise_escape` | `none` |
| `TINT-CEX-00011` | §4.2.3 | `Chapter4/UniformLimits.lean` | `TINT_CEX_00011_trianglePeak`, `_pointwise_no_commute` | `none` |
| `TINT-EXA-00004` | §4.3.1 | `Chapter4/SmithVolterraCantor.lean` | `TINT_EXA_00004_svcLen`, `_svcLeft`, `_svcInterval`, `_svcGapLeft`, `_svcGapRight`, `_svcGap`, `_svcStage`, `_svcSet` | `none` |
| `TINT-PRO-00019` | §4.3.2 | `Chapter4/SmithVolterraCantor.lean` | `TINT_PRO_00019_structure`, `_nowhere_dense`, `_finite_cover_gt_half`, `_not_measureZero`, `_svcIndicator`, `_indicator_not_integrable` | `none` |
| `TINT-DEF-00012` | §4.4.1 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_DEF_00012_innerProd`, `_norm2`, `_dist2`, `_IsCauchyD2`, `_TendstoD2` | `none` |
| `TINT-PRO-00020` | §4.4.2 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_PRO_00020_cauchy_schwarz`, `_minkowski_pseudometric`, `_non_separation` | `none` |
| `TINT-LEM-00006` | §4.4.3 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_LEM_00006_dense_continuity`, `_zero_at_continuity`, `_zero_if_zero_at_continuity` | `none` |
| `TINT-THM-00020` | §4.4.4 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_THM_00020_svcStageIndicator`, `_bounded_incompleteness` | `none` |
| `TINT-CEX-00012` | §4.4.5 | `Chapter4/QuadraticIncompleteness.lean` | `TINT_CEX_00012_truncInvFourth`, `_unbounded_incompleteness` | `none` |
| `TINT-DEF-00013` | §4.5.1 | `Chapter4/Volterra.lean` | `TINT_DEF_00013_sin`, `_cos` | `none` |
| `TINT-PRO-00021` | §4.5.2 | `Chapter4/Volterra.lean` | `TINT_PRO_00021_deriv`, `_pythagorean`, `_pi`, `_pi_and_zeros` | `none` |
| `TINT-LEM-00007` | §4.5.3 | `Chapter4/Volterra.lean` | `TINT_LEM_00007_kernel`, `_kernelDeriv`, `_maxCrit`, `_kernel_properties` | `none` |
| `TINT-DEF-00014` | §4.5.4 | `Chapter4/Volterra.lean` | `TINT_DEF_00014_block`, `_blockDeriv`, `_volterra`, `_volterraDeriv` | `none` |
| `TINT-PRO-00022` | §4.5.5 | `Chapter4/Volterra.lean` | `TINT_PRO_00022_block_properties` | `none` |
| `TINT-THM-00021` | §4.5.6 | `Chapter4/Volterra.lean` | `TINT_THM_00021_volterra` | `none` |
| `TINT-COR-00005` | §4.5.7 | `Chapter4/Volterra.lean` | `TINT_COR_00005_ftc2_integrability_essential` | `none` |

## Nodos certificados — Capítulo 5 (`24/24` nodos, `TINT-LEAN-0006`, `closed v1.0.0` / `v0.6.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00015` | §5.2.1 | `Chapter5/ExtendedReals.lean` | `TINT_DEF_00015_ExtReal`, `_AddDefined`, `_addPartial`, `_addPartial_isSome_iff`, `_MulPartialDefined`, `_mulPartial`, `_NNExtReal` | `none` |
| `TINT-CNV-00002` | §5.2.2 | `Chapter5/ExtendedReals.lean` | `TINT_CNV_00002_mulMeasure`, `_zero_mul_posInf`, `_posInf_mul_zero`, `_zero_mul_negInf`, `_negInf_mul_zero` | `none` |
| `TINT-PRO-00023` | §5.2.3 | `Chapter5/ExtendedReals.lean` | `TINT_PRO_00023_extSup`, `_extInf`, `_isLUB_extSup`, `_isGLB_extInf`, `_extSup_empty`, `_extInf_empty`, `_nnSup`, `_nnInf`, `_nnSup_add_const`, `_arithmetic_laws`, `_monotone_limit` | `none` |
| `TINT-DEF-00016` | §5.2.4 | `Chapter5/ExtendedReals.lean` | `TINT_DEF_00016_partialSum`, `_extSeries`, `_partialSum_mono`, `_partialSum_le_extSeries`, `_term_le_extSeries`, `_extSeries_zero` | `none` |
| `TINT-THM-00022` | §5.2.5 | `Chapter5/ExtendedReals.lean` | `TINT_THM_00022_extSeries_eq_sSup_finset`, `_mono`, `_add`, `_mul_const`, `_rearrangement`, `_triNum`, `_triNum_eq_sum_naturals`, `_cantorPair`, `_cantorPair_bijective`, `_cantorEquiv`, `_finset_sum_extSeries`, `_discrete_tonelli` | `none` |
| `TINT-DEF-00017` | §5.3.1 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_DEF_00017_SetAlgebra`, `_SigmaAlgebra`, `_MeasurableSpace`, `_generateSigmaAlgebra` | `none` |
| `TINT-PRO-00024` | §5.3.2 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_PRO_00024_stability`, `_generate_minimal` | `none` |
| `TINT-DEF-00018` | §5.3.3 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_DEF_00018_IsOpenN`, `_IsClosedN`, `_IsBoundedN`, `_IsCompactN`, `_openBox`, `_closedBox`, `_halfOpenBox`, `_openBoxes`, `_closedBoxes`, `_halfOpenBoxes` | `none` |
| `TINT-THM-00023` | §5.3.4 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_THM_00023_open_basic`, `_compact_basic`, `_heine_borel_box`, `_heine_borel` | `none` |
| `TINT-DEF-00019` | §5.3.5 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_DEF_00019_borelSigma`, `_borelSigmaR`, `_IsGDelta`, `_IsFSigma`, `_open_mem_borel`, `_closed_mem_borel`, `_gDelta_mem_borel`, `_fSigma_mem_borel` | `none` |
| `TINT-PRO-00025` | §5.3.6 | `Chapter5/SigmaAlgebrasBorel.lean` | `TINT_PRO_00025_ratOpenBoxes`, `_open_eq_countable_union_ratBoxes`, `_borel_generators_Rn`, `_borel_generators_R` | `none` |
| `TINT-DEF-00020` | §5.4.1 | `Chapter5/Caratheodory.lean` | `TINT_DEF_00020_powersetSigma`, `_Measure`, `_IsFinite`, `_IsSigmaFinite`, `_IsComplete` | `none` |
| `TINT-PRO-00026` | §5.4.2 | `Chapter5/Caratheodory.lean` | `TINT_PRO_00026_fin_additivity`, `_union_disjoint`, `_mono_and_sdiff`, `_countable_subadditivity`, `_continuity_from_below`, `_continuity_from_above` | `none` |
| `TINT-CEX-00013` | §5.4.3 | `Chapter5/Caratheodory.lean` | `TINT_CEX_00013_countingVal`, `_countingMeasure`, `_continuity_from_above_fails` | `none` |
| `TINT-DEF-00021` | §5.4.4 | `Chapter5/Caratheodory.lean` | `TINT_DEF_00021_OuterMeasure`, `_CaratheodoryMeasurable` | `none` |
| `TINT-THM-00024` | §5.4.5 | `Chapter5/Caratheodory.lean` | `TINT_THM_00024_caratheodorySigma`, `_caratheodoryMeasure`, `_caratheodory` | `none` |
| `TINT-DEF-00022` | §5.5.1 | `Chapter5/LebesgueMeasure.lean` | `TINT_DEF_00022_boxSet`, `_boxVol`, `_lebesgueOuterVal`, `_embed1D`, `_lebesgueSigma`, `_lebesgueMeasure`, `_lebesgueOuter1D`, `_lebesgueSigma1D`, `_lebesgueMeasure1D` | `none` |
| `TINT-PRO-00027` | §5.5.2 | `Chapter5/LebesgueMeasure.lean` | `TINT_PRO_00027_lebesgueOuter`, `_null_iff_elementalMeasureZero`, `_countable_null` | **`AC_omega`** |
| `TINT-LEM-00008` | §5.5.3 | `Chapter5/LebesgueMeasure.lean` | `TINT_LEM_00008_finite_box_subadd` | `none` |
| `TINT-THM-00025` | §5.5.4 | `Chapter5/LebesgueMeasure.lean` | `TINT_THM_00025_box_vol`, `_borel_subset_lebesgue`, `_complete_and_sigmaFinite`, `_extends_peano_jordan` | **`AC_omega`** |
| `TINT-COR-00006` | §5.5.5 | `Chapter5/LebesgueMeasure.lean` | `TINT_COR_00006_rationals`, `_cantor`, `_smith_volterra_cantor` | **`AC_omega`** |
| `TINT-PRO-00028` | §5.6.1 | `Chapter5/RegularityVitali.lean` | `TINT_PRO_00028_translateSet`, `_scaleSet`, `_translation_invariance`, `_scaling_and_reflection`, `_translation_invariance_1D` | **`AC_omega`** |
| `TINT-THM-00026` | §5.6.2 | `Chapter5/RegularityVitali.lean` | `TINT_THM_00026_regularity_characterization`, `_outer_inner_regularity` | **`AC_omega`** |
| `TINT-THM-00027` | §5.7.1 | `Chapter5/RegularityVitali.lean` | `TINT_THM_00027_vitaliSet`, `_vitali_nonmeasurable`, `_vitali_rigidity`, `_impossibility_universal_measure` | **`AC`** |

## Nodos certificados — Capítulo 6 (`23/23` nodos, `TINT-LEAN-0007`, `closed v1.0.0` / `v0.7.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00023` | §6.2.1 | `Chapter6/MeasurableFunctions.lean` | `TINT_DEF_00023_traceSigma`, `_ExtMeasurable`, `_NNMeasurable`, `_RealMeasurable`, `_BorelMeasurable`, `_BorelMeasurableR`, `_LebesgueMeasurable`, `_LebesgueMeasurableR` | `none` |
| `TINT-PRO-00029` | §6.2.2 | `Chapter6/MeasurableFunctions.lean` | `TINT_PRO_00029_ray_equivalences`, `_borel_characterization`, `_continuous_borel_measurable`, `_comp_borel_measurable` | `none` |
| `TINT-PRO-00030` | §6.2.3 | `Chapter6/MeasurableFunctions.lean` | `TINT_PRO_00030_algebra`, `_countable_limits` | `none` |
| `TINT-DEF-00024` | §6.2.4 | `Chapter6/MeasurableFunctions.lean` | `TINT_DEF_00024_indicator`, `_nnIndicator`, `_SimpleNNFun`, `_SimpleNNFun.canonical_repr`, `_SimpleNNFun.ofFinsetSum` | `none` |
| `TINT-THM-00028` | §6.2.5 | `Chapter6/MeasurableFunctions.lean` | `TINT_THM_00028_dyadicLevel`, `_dyadicTop`, `_dyadicApprox`, `_simple_approximation` | `none` |
| `TINT-DEF-00025` | §6.3.1 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_DEF_00025_simpleIntegral`, `_simpleIntegralOn` | `none` |
| `TINT-PRO-00031` | §6.3.2 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_PRO_00031_repr_independent`, `_simpleIntegralOn_eq`, `_linearity_and_mono`, `_inducedMeasure`, `_inducedMeasure_spec` | `none` |
| `TINT-DEF-00026` | §6.3.3 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_DEF_00026_nnIntegral`, `_nnIntegralOn` | `none` |
| `TINT-DEF-00027` | §6.3.4 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_DEF_00027_AlmostEverywhere` | `none` |
| `TINT-PRO-00032` | §6.3.5 | `Chapter6/LebesgueIntegralNN.lean` | `TINT_PRO_00032_consistent_simple`, `_mono_homog_null`, `_markov`, `_zero_and_finite_ae`, `_ae_invariance` | `none` |
| `TINT-THM-00029` | §6.4.1 | `Chapter6/MonotoneFatou.lean` | `TINT_THM_00029_monotone_convergence` | `none` |
| `TINT-COR-00007` | §6.4.2 | `Chapter6/MonotoneFatou.lean` | `TINT_COR_00007_add_and_linear`, `_beppo_levi_series`, `_inducedMeasure` | `none` |
| `TINT-THM-00030` | §6.4.3 | `Chapter6/MonotoneFatou.lean` | `TINT_THM_00030_fatou` | `none` |
| `TINT-CEX-00014` | §6.4.4 | `Chapter6/MonotoneFatou.lean` | `TINT_CEX_00014_spike`, `_sliding`, `_tail`, `_strict_fatou_and_decreasing_failure` | **`AC_omega`** |
| `TINT-DEF-00028` | §6.5.1 | `Chapter6/DominatedConvergence.lean` | `TINT_DEF_00028_L1Integrable`, `_l1Integrable_iff_abs`, `_l1Integral`, `_l1IntegralOn`, `_l1Add`, `_l1Sub` | `none` |
| `TINT-PRO-00033` | §6.5.2 | `Chapter6/DominatedConvergence.lean` | `TINT_PRO_00033_linearity`, `_mono_and_triangle`, `_ae_invariance`, `_countable_additivity` | `none` |
| `TINT-THM-00031` | §6.5.3 | `Chapter6/DominatedConvergence.lean` | `TINT_THM_00031_dominated_convergence`, `_dominated_convergence_real` | `none` |
| `TINT-COR-00008` | §6.5.4 | `Chapter6/DominatedConvergence.lean` | `TINT_COR_00008_bounded_convergence`, `_continuity_under_integral`, `_leibniz_diff_under_integral` | `none` |
| `TINT-CEX-00015` | §6.5.5 | `Chapter6/DominatedConvergence.lean` | `TINT_CEX_00015_flatBlock`, `_flatEnvelope`, `_spikeEnvelope`, `_triangleEnvelope`, `_dominant_essential` | **`AC_omega`** |
| `TINT-THM-00032` | §6.6.1 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_THM_00032_dyadicPart`, `_dyadicLower`, `_dyadicUpper`, `_darboux_envelopes`, `_riemann_subset_lebesgue`, `_strict_inclusion_and_crisis1` | **`AC_omega`** |
| `TINT-CEX-00016` | §6.6.2 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_CEX_00016_altHarmonicStep`, `_improper_riemann_not_L1` | **`AC_omega`** |
| `TINT-THM-00033` | §6.7.1 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_THM_00033_lebesgue_ftc_bounded_deriv` | **`AC_omega`** |
| `TINT-COR-00009` | §6.7.2 | `Chapter6/RiemannComparisonVolterra.lean` | `TINT_COR_00009_volterra_rescue` | **`AC_omega`** |

## Nodos certificados — Capítulo 7 (`24/24` nodos, `TINT-LEAN-0008`, `closed v1.0.0` / `v0.8.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00029` | §7.2.1 | `Chapter7/ExtensionCompletion.lean` | `TINT_DEF_00029_PreMeasure`, `_IsSigmaFinitePreMeasure`, `_IsPiSystem`, `_IsLambdaSystem` | `none` |
| `TINT-THM-00034` | §7.2.2 | `Chapter7/ExtensionCompletion.lean` | `TINT_THM_00034_lambdaGenerated`, `_pi_lambda` | `none` |
| `TINT-COR-00010` | §7.2.3 | `Chapter7/ExtensionCompletion.lean` | `TINT_COR_00010_uniqueness_pi_system` | `none` |
| `TINT-THM-00035` | §7.2.4 | `Chapter7/ExtensionCompletion.lean` | `TINT_THM_00035_inducedOuterVal`, `_inducedOuter`, `_extendedMeasure`, `_caratheodory_hahn` | **`AC_omega`** |
| `TINT-DEF-00030` | §7.2.5 | `Chapter7/ExtensionCompletion.lean` | `TINT_DEF_00030_completedSets`, `_completedVal` | `none` |
| `TINT-PRO-00034` | §7.2.6 | `Chapter7/ExtensionCompletion.lean` | `TINT_PRO_00034_well_defined`, `_completedSigma`, `_completedMeasure`, `_completion_properties` | **`AC_omega`** |
| `TINT-DEF-00031` | §7.3.1 | `Chapter7/ProductMeasure.lean` | `TINT_DEF_00031_measurableRectangles`, `_productSigma`, `_sectionX`, `_sectionY`, `_funSectionX`, `_funSectionY` | `none` |
| `TINT-PRO-00035` | §7.3.2 | `Chapter7/ProductMeasure.lean` | `TINT_PRO_00035_section_set_measurable`, `_section_fun_measurable` | `none` |
| `TINT-THM-00036` | §7.3.3 | `Chapter7/ProductMeasure.lean` | `TINT_THM_00036_section_measures_and_iterated`, `_productMeasure`, `_productMeasure_spec` | `none` |
| `TINT-PRO-00036` | §7.3.4 | `Chapter7/ProductMeasure.lean` | `TINT_PRO_00036_prodEquiv`, `_borelLebesgueMeasure`, `_borel_product`, `_lebesgue_eq_borel_completion`, `_borel_product_measure`, `_lebesgueProdTargetSigma`, `_lebesgueProdTargetMeasure`, `_lebesgue_product_and_completion` | **`AC_omega`** |
| `TINT-CEX-00019` | §7.3.5 | `Chapter7/ProductMeasure.lean` | `TINT_CEX_00019_product_lebesgue_not_complete` | **`AC`** |
| `TINT-THM-00037` | §7.4.1 | `Chapter7/FubiniTonelli.lean` | `TINT_THM_00037_tonelli` | `none` |
| `TINT-THM-00038` | §7.4.2 | `Chapter7/FubiniTonelli.lean` | `TINT_THM_00038_fubini` | `none` |
| `TINT-COR-00011` | §7.4.3 | `Chapter7/FubiniTonelli.lean` | `TINT_COR_00011_completed_approx`, `_completed_tonelli`, `_completed_fubini` | **`AC_omega`** |
| `TINT-CEX-00017` | §7.4.4 | `Chapter7/FubiniTonelli.lean` | `TINT_CEX_00017_borelUnit`, `_lebesgueUnit`, `_countingUnit`, `_diagonal`, `_diagonal_non_sigma_finite` | **`AC_omega`** |
| `TINT-CEX-00018` | §7.4.5 | `Chapter7/FubiniTonelli.lean` | `TINT_CEX_00018_band`, `_alternating_band_no_fubini` | `none` |
| `TINT-DEF-00032` | §7.5.1 | `Chapter7/LinearLebesgue.lean` | `TINT_DEF_00032_IsLinearMapRn`, `_MatrixRn`, `_stdBasis`, `_matApply`, `_matOfLinear`, `_matMul`, `_matId`, `_matTranspose`, `_IsInvertibleMat`, `_vecInfNorm`, `_matInfNorm`, `_permInversions`, `_permSign`, `_leibnizDet`, `_permMat`, `_scaleMat`, `_shearMat`, `_IsOrthogonalMat` | `none` |
| `TINT-LEM-00009` | §7.5.2 | `Chapter7/LinearLebesgue.lean` | `TINT_LEM_00009_ElemMat`, `_ElemMat.toMat`, `_ElemMat.inv`, `_elemListProd`, `_IsRREF`, `_gauss_reduction`, `_row_and_elem_ops`, `_det_mul_transpose_orth`, `_norm_and_continuity` | `none` |
| `TINT-THM-00039` | §7.5.3 | `Chapter7/LinearLebesgue.lean` | `TINT_THM_00039_linear_measure`, `_linear_nnIntegral`, `_linear_l1Integral` | **`AC_omega`** |
| `TINT-COR-00012` | §7.5.4 | `Chapter7/LinearLebesgue.lean` | `TINT_COR_00012_orthogonal_isometry_invariance` | **`AC_omega`** |
| `TINT-DEF-00033` | §7.6.1 | `Chapter7/ChangeOfVariables.lean` | `TINT_DEF_00033_HasFrechetDerivAtN`, `_HasPartialDerivAt`, `_partialDeriv`, `_jacobianMat`, `_IsContinuousOnN`, `_IsC1On`, `_IsC1Diffeo` | `none` |
| `TINT-LEM-00010` | §7.6.2 | `Chapter7/ChangeOfVariables.lean` | `TINT_LEM_00010_frechet_and_chain`, `_lipschitz_on_box`, `_lusin_N`, `_cubic_distortion` | **`AC_omega`** |
| `TINT-THM-00040` | §7.6.3 | `Chapter7/ChangeOfVariables.lean` | `TINT_THM_00040_change_of_variables` | **`AC_omega`** |
| `TINT-COR-00013` | §7.6.4 | `Chapter7/ChangeOfVariables.lean` | `TINT_COR_00013_polarU`, `_polarSlit`, `_polarV`, `_polarPhi`, `_exp`, `_polarPsi`, `_polar_coordinates`, `_gaussian_integral` | **`AC_omega`** |

## Nodos certificados — Capítulo 8 (`25/25` nodos, `TINT-LEAN-0009`, `closed v1.0.0` / `v0.9.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-LEM-00011` | §8.2.1 | `Chapter8/RealPowersLp.lean` | `TINT_LEM_00011_exp`, `_exp_deriv`, `_exp_add`, `_exp_pos`, `_exp_strictMono_bijective`, `_ln`, `_ln_properties`, `_rpow`, `_rpow_properties`, `_young_inequality`, `_add_rpow_le` | `none` |
| `TINT-DEF-00034` | §8.2.2 | `Chapter8/RealPowersLp.lean` | `TINT_DEF_00034_Exponent`, `_conjExponent`, `_conj_identity`, `_nnPow`, `_essSup`, `_lpNorm`, `_InLp`, `_InLInf` | `none` |
| `TINT-PRO-00037` | §8.2.3 | `Chapter8/RealPowersLp.lean` | `TINT_PRO_00037_realRep`, `_essSup_ae_bound`, `_essSup_le_of_ae_bound`, `_homog_ae_zero`, `_finite_ae_and_realRep` | `none` |
| `TINT-THM-00041` | §8.2.4 | `Chapter8/RealPowersLp.lean` | `TINT_THM_00041_holder`, `_holder_l1`, `_cauchy_schwarz` | `none` |
| `TINT-THM-00042` | §8.2.5 | `Chapter8/RealPowersLp.lean` | `TINT_THM_00042_lpAdd`, `_minkowski`, `_lpReal_vector_seminorm` | `none` |
| `TINT-DEF-00035` | §8.2.6 | `Chapter8/RealPowersLp.lean` | `TINT_DEF_00035_RealNormedSpace`, `_IsCauchy`, `_TendstoNorm`, `_IsClosedSet`, `_IsDenseSet`, `_IsBanachSpace`, `_RealInnerProductSpace`, `_IsHilbertSpace`, `_aeRel`, `_LpQuotient` | `none` |
| `TINT-PRO-00038` | §8.2.7 | `Chapter8/RealPowersLp.lean` | `TINT_PRO_00038_aeRel_equiv`, `_lpQuot_zero`, `_lpQuot_add`, `_lpQuot_smul`, `_lpQuot_neg`, `_lpQuot_norm`, `_lpQuot_normedSpace`, `_lpQuot_trivial_of_zero_measure`, `_l2Quot_inner`, `_l2Quot_innerProductSpace`, `_l2Quot_norm_and_cs` | `none` |
| `TINT-PRO-00039` | §8.2.8 | `Chapter8/RealPowersLp.lean` | `TINT_PRO_00039_finite_measure_norm_mono`, `_finite_measure_inclusion` | `none` |
| `TINT-CEX-00020` | §8.2.9 | `Chapter8/RealPowersLp.lean` | `TINT_CEX_00020_powSingularity`, `_powTail`, `_strict_inclusion_unit_and_incomparable_R` | **`AC_omega`** |
| `TINT-THM-00043` | §8.3.1 | `Chapter8/RieszFischer.lean` | `TINT_THM_00043_riesz_fischer_pre`, `_riesz_fischer_banach`, `_l2_hilbert` | **`AC_omega`** |
| `TINT-COR-00014` | §8.3.2 | `Chapter8/RieszFischer.lean` | `TINT_COR_00014_riemann_l2_isometry`, `_crisis2_svc_converges`, `_crisis2_invFourth_converges` | **`AC_omega`** |
| `TINT-PRO-00040` | §8.4.1 | `Chapter8/DensitySeparability.lean` | `TINT_PRO_00040_IsIntegrableSimple`, `_integrableSimple_subset_Lp`, `_simple_approx_Lp`, `_simple_dense_Lp` | `none` |
| `TINT-DEF-00036` | §8.4.2 | `Chapter8/DensitySeparability.lean` | `TINT_DEF_00036_supportN`, `_IsCcRn`, `_IsStepFunRn`, `_IsRatStepFunRn`, `_translateFun`, `_IsSeparableNormedSpace` | `none` |
| `TINT-THM-00044` | §8.4.3 | `Chapter8/DensitySeparability.lean` | `TINT_THM_00044_ratStep_dense_Lp`, `_Cc_subset_and_dense_Lp`, `_translation_continuous_Lp`, `_Lp_separable` | **`AC_omega`** |
| `TINT-CEX-00021` | §8.4.4 | `Chapter8/DensitySeparability.lean` | `TINT_CEX_00021_heavisideStep`, `_LInf_translation_and_continuous_failure`, `_LInf_not_separable` | **`AC_omega`** |
| `TINT-DEF-00037` | §8.5.1 | `Chapter8/ConvergenceModesLusin.lean` | `TINT_DEF_00037_TendstoInMeasure`, `_TendstoAlmostUniform` | `none` |
| `TINT-PRO-00041` | §8.5.2 | `Chapter8/ConvergenceModesLusin.lean` | `TINT_PRO_00041_limit_in_measure_ae_unique`, `_lp_imp_in_measure`, `_almost_uniform_imp_ae_and_measure`, `_riesz_1909_subseq` | `none` |
| `TINT-THM-00045` | §8.5.3 | `Chapter8/ConvergenceModesLusin.lean` | `TINT_THM_00045_egorov` | `none` |
| `TINT-CEX-00022` | §8.5.4 | `Chapter8/ConvergenceModesLusin.lean` | `TINT_CEX_00022_typewriterInterval`, `_typewriterFun`, `_typewriter_separation`, `_slidingBlock`, `_sliding_separation`, `_growingPeak`, `_peak_separation` | **`AC_omega`** |
| `TINT-THM-00046` | §8.5.5 | `Chapter8/ConvergenceModesLusin.lean` | `TINT_THM_00046_lusin_Rn`, `_lusin_extension_Icc` | **`AC_omega`** |
| `TINT-DEF-00038` | §8.6.1 | `Chapter8/HilbertDuality.lean` | `TINT_DEF_00038_BoundedLinearFunctional`, `_opNorm`, `_dualSpace`, `_IsOrthogonal`, `_orthComplement` | `none` |
| `TINT-THM-00047` | §8.6.2 | `Chapter8/HilbertDuality.lean` | `TINT_THM_00047_parallelogram_L2`, `_orthogonal_projection_L2`, `_orthogonal_decomposition_L2` | **`AC_omega`** |
| `TINT-THM-00048` | §8.6.3 | `Chapter8/HilbertDuality.lean` | `TINT_THM_00048_rieszMap`, `_riesz_frechet_L2` | **`AC_omega`** |
| `TINT-PRO-00042` | §8.6.4 | `Chapter8/HilbertDuality.lean` | `TINT_PRO_00042_dualPairing`, `_pairing_bounded_linear`, `_pairing_isometry_gt_one`, `_pairing_isometry_p_one_sigmaFinite` | `none` |
| `TINT-CEX-00023` | §8.6.5 | `Chapter8/HilbertDuality.lean` | `TINT_CEX_00023_contEmbedIcc01`, `_cont_isometric_closed_subspace`, `_evalZero_not_L1_representable` | **`AC_omega`** |

## Nodos certificados — Capítulo 9 (`26/26` nodos, `TINT-LEAN-0010`, `closed v1.0.0` / `v0.10.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00039` | §9.2.1 | `Chapter9/VitaliCovering.lean` | `TINT_DEF_00039_euclidNorm`, `_euclidDist`, `_euclidBall`, `_closedEuclidBall`, `_dilateBall` | `none` |
| `TINT-PRO-00043` | §9.2.2 | `Chapter9/VitaliCovering.lean` | `TINT_PRO_00043_euclidNorm_axioms_and_equiv`, `_euclidBall_open_and_borel`, `_ratBalls`, `_ratBall_countable_basis` | `none` |
| `TINT-LEM-00012` | §9.2.3 | `Chapter9/VitaliCovering.lean` | `TINT_LEM_00012_vitali_finite_3r` | `none` |
| `TINT-THM-00049` | §9.2.4 | `Chapter9/VitaliCovering.lean` | `TINT_THM_00049_vitali_countable_5r` | `none` |
| `TINT-COR-00015` | §9.2.5 | `Chapter9/VitaliCovering.lean` | `TINT_COR_00015_vitali_arbitrary_5r` | **`AC_omega`** |
| `TINT-PRO-00048` | §9.2.6 | `Chapter9/VitaliCovering.lean` | `TINT_PRO_00048_omegaN`, `_ball_volume_and_doubling`, `_vitali_finite_measure_bound` | **`AC_omega`** |
| `TINT-DEF-00040` | §9.3.1 | `Chapter9/HardyLittlewoodMaximal.lean` | `TINT_DEF_00040_InL1Loc`, `_ballAvgAbs`, `_ballAvg`, `_hlMaximal`, `_hlMaximalUncentered`, `_hlMaximalTrunc` | `none` |
| `TINT-PRO-00044` | §9.3.2 | `Chapter9/HardyLittlewoodMaximal.lean` | `TINT_PRO_00044_maximal_centered_uncentered_equiv`, `_maximal_open_superlevel_and_borel`, `_maximal_sublinear_homog_ae`, `_maximal_LInf_bound` | **`AC_omega`** |
| `TINT-THM-00050` | §9.3.3 | `Chapter9/HardyLittlewoodMaximal.lean` | `TINT_THM_00050_weak_1_1_maximal`, `_maximal_finite_ae_L1Loc` | **`AC_omega`** |
| `TINT-PRO-00045` | §9.3.4 | `Chapter9/HardyLittlewoodMaximal.lean` | `TINT_PRO_00045_layer_cake` | **`AC_omega`** |
| `TINT-COR-00016` | §9.3.5 | `Chapter9/HardyLittlewoodMaximal.lean` | `TINT_COR_00016_strong_pp_maximal` | **`AC_omega`** |
| `TINT-CEX-00024` | §9.3.6 | `Chapter9/HardyLittlewoodMaximal.lean` | `TINT_CEX_00024_maximal_lower_tail_and_not_L1` | **`AC_omega`** |
| `TINT-DEF-00041` | §9.4.1 | `Chapter9/LebesgueDifferentiation.lean` | `TINT_DEF_00041_IsLebesguePoint`, `_ShrinksNicely`, `_ShrinksNicelySeq` | `none` |
| `TINT-THM-00051` | §9.4.2 | `Chapter9/LebesgueDifferentiation.lean` | `TINT_THM_00051_lebesgue_differentiation` | **`AC_omega`** |
| `TINT-COR-00017` | §9.4.3 | `Chapter9/LebesgueDifferentiation.lean` | `TINT_COR_00017_shrinking_nicely_diff`, `_indefinite_integral_deriv_ae` | **`AC_omega`** |
| `TINT-CEX-00025` | §9.4.4 | `Chapter9/LebesgueDifferentiation.lean` | `TINT_CEX_00025_eccentric_rectangles_failure` | **`AC_omega`** |
| `TINT-DEF-00042` | §9.5.1 | `Chapter9/DensitySteinhaus.lean` | `TINT_DEF_00042_HasLebesgueDensity` | `none` |
| `TINT-THM-00052` | §9.5.2 | `Chapter9/DensitySteinhaus.lean` | `TINT_THM_00052_lebesgue_density`, `_boundary_density_half` | **`AC_omega`** |
| `TINT-COR-00018` | §9.5.3 | `Chapter9/DensitySteinhaus.lean` | `TINT_COR_00018_steinhaus` | **`AC_omega`** |
| `TINT-DEF-00043` | §9.6.1 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_DEF_00043_diniUpperRight`, `_diniLowerRight`, `_diniUpperLeft`, `_diniLowerLeft`, `_dini_deriv_iff` | `none` |
| `TINT-PRO-00046` | §9.6.2 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_PRO_00046_leftLim`, `_rightLim`, `_monotone_lateral_limits_and_countable_discont` | `none` |
| `TINT-LEM-00013` | §9.6.3 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_LEM_00013_rising_sun_continuous` | `none` |
| `TINT-PRO-00047` | §9.6.4 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_PRO_00047_rising_sun_monotone_bilateral` | `none` |
| `TINT-THM-00053` | §9.6.5 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_THM_00053_lebesgue_monotone_diff` | **`AC_omega`** |
| `TINT-COR-00019` | §9.6.6 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_COR_00019_fubini_1915_monotone_series` | **`AC_omega`** |
| `TINT-CEX-00026` | §9.6.7 | `Chapter9/MonotoneDifferentiation.lean` | `TINT_CEX_00026_strict_lebesgue_ineq_jump_series` | **`AC_omega`** |

## Nodos certificados — Capítulo 10 (`20/20` nodos, `TINT-LEAN-0011`, `closed v1.0.0` / `v0.11.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00044` | §10.2.1 | `Chapter10/BoundedVariationLebesgue.lean` | `TINT_DEF_00044_varCum`, `_posVar`, `_negVar`, `_bvNorm`, `_BVSpace` | `none` |
| `TINT-PRO-00049` | §10.2.2 | `Chapter10/BoundedVariationLebesgue.lean` | `TINT_PRO_00049_jordan_minimal_decomp`, `_varCum_continuity_and_lateral`, `_bvNormedSpace`, `_bv_algebra_and_banach` | `none` |
| `TINT-THM-00054` | §10.2.3 | `Chapter10/BoundedVariationLebesgue.lean` | `TINT_THM_00054_bv_diff_and_var_deriv` | **`AC_omega`** |
| `TINT-CEX-00027` | §10.2.4 | `Chapter10/BoundedVariationLebesgue.lean` | `TINT_CEX_00027_xSinPiOverX`, `_xSinPiOverX_cont_not_bv` | `none` |
| `TINT-EXA-00005` | §10.3.1 | `Chapter10/CantorStaircase.lean` | `TINT_EXA_00005_cantorStageFun`, `_step_bound`, `_eq_piecewise`, `_unif_cauchy`, `_cantorFun` | `none` |
| `TINT-PRO-00050` | §10.3.2 | `Chapter10/CantorStaircase.lean` | `TINT_PRO_00050_cantorFun_properties` | `none` |
| `TINT-CEX-00028` | §10.3.3 | `Chapter10/CantorStaircase.lean` | `TINT_CEX_00028_cantorFun_breaks_ftc_and_lusinN` | **`AC_omega`** |
| `TINT-DEF-00045` | §10.4.1 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_DEF_00045_IsLipOnIcc`, `_IsACOnIcc`, `_HasLusinN` | `none` |
| `TINT-PRO-00051` | §10.4.2 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_PRO_00051_lip_subset_ac_subset_cont_bv`, `_ACSpace`, `_ac_algebra_and_closed_banach`, `_ac_iff_varCum_and_jordan` | `none` |
| `TINT-CEX-00029` | §10.4.3 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_CEX_00029_sqrt_ac_not_lip` | `none` |
| `TINT-PRO-00052` | §10.4.4 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_PRO_00052_lebesgue_integral_ac` | **`AC_omega`** |
| `TINT-LEM-00014` | §10.4.5 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_LEM_00014_image_outer_measure_bound` | **`AC_omega`** |
| `TINT-THM-00055` | §10.4.6 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_THM_00055_banach_zarecki` | **`AC_omega`** |
| `TINT-COR-00020` | §10.4.7 | `Chapter10/AbsoluteContinuityBanachZarecki.lean` | `TINT_COR_00020_const_of_lusinN_and_deriv_zero_ae` | **`AC_omega`** |
| `TINT-THM-00056` | §10.5.1 | `Chapter10/LebesgueFTC.lean` | `TINT_THM_00056_lebesgue_ftc` | **`AC_omega`** |
| `TINT-COR-00021` | §10.5.2 | `Chapter10/LebesgueFTC.lean` | `TINT_COR_00021_integration_by_parts_ac` | **`AC_omega`** |
| `TINT-THM-00057` | §10.5.3 | `Chapter10/LebesgueFTC.lean` | `TINT_THM_00057_monotone_ac_change_of_variables` | **`AC_omega`** |
| `TINT-CEX-00030` | §10.5.4 | `Chapter10/LebesgueFTC.lean` | `TINT_CEX_00030_x2SinInvX2`, `_lebesgue_irreducible_gap` | **`AC_omega`** |
| `TINT-DEF-00046` | §10.6.1 | `Chapter10/LebesgueDecompositionBV.lean` | `TINT_DEF_00046_IsSingularBV`, `_bvLeftLim`, `_bvRightLim`, `_jumpPart`, `_IsPureJumpBV` | `none` |
| `TINT-THM-00058` | §10.6.2 | `Chapter10/LebesgueDecompositionBV.lean` | `TINT_THM_00058_lebesgue_decomposition_bv` | **`AC_omega`** |

## Nodos certificados — Capítulo 11 (`16/16` nodos, `TINT-LEAN-0012`, `pass` / `closed v1.0.0` / `v0.12.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00047` | §11.2.1 | `Chapter11/SignedMeasuresHahn.lean` | `TINT_DEF_00047_SignedMeasure`, `_IsFiniteSigned`, `_IsSigmaFiniteSigned`, `_IsPositiveSet`, `_IsNegativeSet`, `_IsSignedNullSet`, `_IsHahnDecomp` | `none` |
| `TINT-PRO-00053` | §11.2.2 | `Chapter11/SignedMeasuresHahn.lean` | `TINT_PRO_00053_fin_additivity_and_finite_heredity`, `_continuity_below_and_above`, `_pos_neg_null_stability` | `none` |
| `TINT-LEM-00015` | §11.2.3 | `Chapter11/SignedMeasuresHahn.lean` | `TINT_LEM_00015_signedMeasure_bddBelow` | **`AC_omega`** |
| `TINT-THM-00059` | §11.2.4 | `Chapter11/SignedMeasuresHahn.lean` | `TINT_THM_00059_hahn_decomposition` | **`AC_omega`** |
| `TINT-DEF-00048` | §11.3.1 | `Chapter11/JordanBanachComplex.lean` | `TINT_DEF_00048_MutuallySingular`, `_posVarMeasure`, `_negVarMeasure`, `_totalVarMeasure`, `_MutuallySingularSigned`, `_MutuallySingularSignedPos`, `_FiniteSignedSpace`, `_tvNorm`, `_signedIntegral` | **`AC_omega`** |
| `TINT-THM-00060` | §11.3.2 | `Chapter11/JordanBanachComplex.lean` | `TINT_THM_00060_jordan_decomposition` | **`AC_omega`** |
| `TINT-PRO-00054` | §11.3.3 | `Chapter11/JordanBanachComplex.lean` | `TINT_PRO_00054_finiteSigned_normedSpace`, `_finiteSigned_banach`, `_signedIntegral_props`, `_ComplexMeasure`, `_complexTotalVar`, `_complexTotalVar_measure` | **`AC_omega`** |
| `TINT-DEF-00049` | §11.4.1 | `Chapter11/RadonNikodym.lean` | `TINT_DEF_00049_AbsCont`, `_AbsContSigned`, `_IsRNDerivPos`, `_IsRNDerivSigned` | `none` |
| `TINT-PRO-00055` | §11.4.2 | `Chapter11/RadonNikodym.lean` | `TINT_PRO_00055_absCont_eps_delta` | **`AC_omega`** |
| `TINT-THM-00061` | §11.4.3 | `Chapter11/RadonNikodym.lean` | `TINT_THM_00061_lebesgue_radon_nikodym_unique`, `_vonNeumann`, `_variational` | **`AC_omega`** |
| `TINT-THM-00062` | §11.4.4 | `Chapter11/RadonNikodym.lean` | `TINT_THM_00062_radon_nikodym_signed_and_complex` | **`AC_omega`** |
| `TINT-COR-00022` | §11.4.5 | `Chapter11/RadonNikodym.lean` | `TINT_COR_00022_change_of_measure`, `_change_of_measure_L1`, `_rn_calculus` | **`AC_omega`** |
| `TINT-CEX-00031` | §11.4.6 | `Chapter11/RadonNikodym.lean` | `TINT_CEX_00031_no_rn_without_sigma_finite` | **`AC_omega`** |
| `TINT-THM-00063` | §11.5.1 | `Chapter11/LpDualityComplete.lean` | `TINT_THM_00063_lp_dual_isometry_sigmaFinite`, `_lp_dual_isometry_arbitrary` | **`AC_omega`** |
| `TINT-CEX-00032` | §11.5.2 | `Chapter11/LpDualityComplete.lean` | `TINT_CEX_00032_l1_dual_fails_non_sigma_finite` | **`AC_omega`** |
| `TINT-THM-00064` | §11.6.1 | `Chapter11/LebesgueStieltjesBridge.lean` | `TINT_THM_00064_bv_lebesgue_stieltjes_bridge`, `_jordan_variations_and_ac`, `_singular_iff_and_rn_bridge` | **`AC_omega`** |

## Nodos certificados — Capítulo 12 (`16/16` nodos, `TINT-LEAN-0013`, `closed v1.0.0` / `v0.13.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-THM-00065` | §12.2.1 | `Chapter12/AbsoluteObstruction.lean` | `TINT_THM_00065_everywhere_deriv_equiv`, `_absolute_integral_impossibility` | **`AC_omega`** |
| `TINT-EXA-00006` | §12.2.2 | `Chapter12/AbsoluteObstruction.lean` | `TINT_EXA_00006_oscFamily`, `_oscFamilyDeriv` | `none` |
| `TINT-CEX-00033` | §12.2.3 | `Chapter12/AbsoluteObstruction.lean` | `TINT_CEX_00033_oscFamily_classification` | **`AC_omega`** |
| `TINT-DEF-00050` | §12.3.1 | `Chapter12/ImproperLebesgue.lean` | `TINT_DEF_00050_HasImproperLeft`, `_HasImproperRight`, `_HasImproperInf`, `_IsAbsConvLeft`, `_IsCondConvLeft`, `_IsAbsConvInf`, `_IsCondConvInf` | **`AC_omega`** |
| `TINT-PRO-00056` | §12.3.2 | `Chapter12/ImproperLebesgue.lean` | `TINT_PRO_00056_consistent_L1`, `_consistent_L1_inf`, `_nonneg_iff_L1`, `_linearity`, `_cauchy_criterion` | **`AC_omega`** |
| `TINT-CEX-00034` | §12.3.3 | `Chapter12/ImproperLebesgue.lean` | `TINT_CEX_00034_dirichlet_cond_conv`, `_harmonic_staircase_cond_conv` | **`AC_omega`** |
| `TINT-DEF-00051` | §12.3.4 | `Chapter12/ImproperLebesgue.lean` | `TINT_DEF_00051_IsLocallyL1At`, `_nonLocalL1Set` | **`AC_omega`** |
| `TINT-PRO-00057` | §12.3.5 | `Chapter12/ImproperLebesgue.lean` | `TINT_PRO_00057_nonLocalL1Set_props` | **`AC_omega`** |
| `TINT-CEX-00035` | §12.3.6 | `Chapter12/CantorSingularDenjoy.lean` | `TINT_CEX_00035_kernel`, `_kernelDeriv`, `_cantorSingularFun`, `_cantorSingularDeriv`, `_uncountable_singularities` | **`AC_omega`** |
| `TINT-PRO-00058` | §12.4.1 | `Chapter12/CantorSingularDenjoy.lean` | `TINT_PRO_00058_cauchy_step`, `_linearInterp`, `_harnack_step`, `_finite_singular_set` | **`AC_omega`** |
| `TINT-LEM-00016` | §12.4.2 | `Chapter12/PerronIntegral.lean` | `TINT_LEM_00016_dini_monotone_right`, `_dini_monotone` | `none` |
| `TINT-DEF-00052` | §12.5.1 | `Chapter12/PerronIntegral.lean` | `TINT_DEF_00052_IsMajorant`, `_IsMinorant`, `_upperPerron`, `_lowerPerron`, `_PerronIntegrable`, `_perronIntegral` | `none` |
| `TINT-PRO-00059` | §12.5.2 | `Chapter12/PerronIntegral.lean` | `TINT_PRO_00059_separation`, `_linearity_and_mono`, `_interval_additivity`, `_extends_riemann` | `none` |
| `TINT-THM-00066` | §12.5.3 | `Chapter12/PerronIntegral.lean` | `TINT_THM_00066_perron_ftc`, `_strict_inclusion` (`ℛ([0, 1]) ⊂neq 𝒫([0, 1])` vía Volterra `TINT-THM-00021`) | `none` |
| `TINT-LEM-00017` | §12.6.1 | `Chapter12/StraddleGauge.lean` | `TINT_LEM_00017_straddle_lemma` | `none` |
| `TINT-PRO-00060` | §12.6.2 | `Chapter12/StraddleGauge.lean` | `TINT_PRO_00060_straddleGauge`, `_calibrated_riemann_sums` | `none` |

## Nodos certificados — Capítulo 13 (`15/15` nodos, `TINT-LEAN-0014`, `closed v1.0.0` / `v0.14.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00053` | §13.2.1 | `Chapter13/CousinGauge.lean` | `TINT_DEF_00053_IsGauge`, `_IsDeltaFine`, `_TaggedSubpartition`, `_IsDeltaFineSub`, `_subRiemannSum`, `_ofPartition`, `_cutAtTag`, `_cutAtTagSub` | `none` |
| `TINT-PRO-00061` | §13.2.2 | `Chapter13/CousinGauge.lean` | `TINT_PRO_00061_gauge_min_and_mono`, `_const_vs_variable_mesh`, `_cut_and_multiplicity`, `_anchorGauge`, `_anchor_and_split` | `none` |
| `TINT-THM-00067` | §13.2.3 | `Chapter13/CousinGauge.lean` | `TINT_THM_00067_cousin_lemma` | `none` |
| `TINT-DEF-00054` | §13.3.1 | `Chapter13/HKIntegralBasic.lean` | `TINT_DEF_00054_HasHKIntegral`, `_HKIntegrable`, `_hkIntegral` | `none` |
| `TINT-PRO-00062` | §13.3.2 | `Chapter13/HKIntegralBasic.lean` | `TINT_PRO_00062_unique`, `_linearity`, `_zero`, `_mono`, `_extends_riemann` | `none` |
| `TINT-THM-00068` | §13.3.3 | `Chapter13/HKIntegralBasic.lean` | `TINT_THM_00068_cauchy_criterion` | `none` |
| `TINT-PRO-00063` | §13.3.4 | `Chapter13/HKIntegralBasic.lean` | `TINT_PRO_00063_interval_additivity`, `_subinterval` | `none` |
| `TINT-EXA-00007` | §13.4.1 | `Chapter13/NullSetsAndExamples.lean` | `TINT_EXA_00007_zero_outside_enumerated`, `_dirichlet_hk_and_strict_inclusion` | `none` |
| `TINT-PRO-00064` | §13.4.2 | `Chapter13/NullSetsAndExamples.lean` | `TINT_PRO_00064_zero_outside_null`, `_ae_invariance` | **`AC_omega`** |
| `TINT-LEM-00018` | §13.5.1 | `Chapter13/HKIntegralBasic.lean` | `TINT_LEM_00018_henstock_saks` | `none` |
| `TINT-THM-00069` | §13.5.2 | `Chapter13/HKIntegralBasic.lean` | `TINT_THM_00069_indef_continuous_and_ftc1_cont` | `none` |
| `TINT-THM-00070` | §13.6.1 | `Chapter13/UniversalFTC.lean` | `TINT_THM_00070_hk_ftc2_countable_exceptional`, `_hk_ftc2` | `none` |
| `TINT-COR-00023` | §13.6.2 | `Chapter13/UniversalFTC.lean` | `TINT_COR_00023_oscFamily_rescue`, `_cantorSingular_rescue`, `_harmonicStaircase_rescue` | **`AC_omega`** |
| `TINT-THM-00071` | §13.6.3 | `Chapter13/UniversalFTC.lean` | `TINT_THM_00071_hk_ftc1_ae_and_measurable` | **`AC_omega`** |
| `TINT-CEX-00036` | §13.6.4 | `Chapter13/UniversalFTC.lean` | `TINT_CEX_00036_not_absolute_and_breaks_bv_ac` | **`AC_omega`** |

## Nodos certificados — Capítulo 14 (`14/14` nodos, `TINT-LEAN-0015`, `closed v1.0.0` / `v0.15.0`)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-THM-00072` | §14.2.1 | `Chapter14/AbsoluteHKLattice.lean` | `TINT_THM_00072_abs_hk_iff_bv` | `none` |
| `TINT-PRO-00065` | §14.2.2 | `Chapter14/AbsoluteHKLattice.lean` | `TINT_PRO_00065_HKAbs`, `_comparison`, `_lattice_max_min`, `_hkAbs_vector_lattice_seminorm` | `none` |
| `TINT-THM-00073` | §14.3.1 | `Chapter14/HKConvergenceLebesgue.lean` | `TINT_THM_00073_hk_monotone_convergence_inc`, `_dec` | **`AC_omega`** |
| `TINT-COR-00024` | §14.3.2 | `Chapter14/HKConvergenceLebesgue.lean` | `TINT_COR_00024_hk_fatou_inf`, `_sup` | **`AC_omega`** |
| `TINT-THM-00074` | §14.3.3 | `Chapter14/HKConvergenceLebesgue.lean` | `TINT_THM_00074_hk_dominated_convergence` | **`AC_omega`** |
| `TINT-THM-00075` | §14.4.1 | `Chapter14/HKConvergenceLebesgue.lean` | `TINT_THM_00075_lebesgue_subset_hk`, `_strict_chain` | **`AC_omega`** |
| `TINT-THM-00076` | §14.4.2 | `Chapter14/HKConvergenceLebesgue.lean` | `TINT_THM_00076_abs_hk_equiv_L1_bv_ac` | **`AC_omega`** |
| `TINT-THM-00077` | §14.5.1 | `Chapter14/HakeImproper.lean` | `TINT_THM_00077_hake_right`, `_hake_left` | **`AC_omega`** |
| `TINT-COR-00025` | §14.5.2 | `Chapter14/HakeImproper.lean` | `TINT_COR_00025_improper_lebesgue_right`, `_left`, `_interior` | **`AC_omega`** |
| `TINT-DEF-00055` | §14.6.1 | `Chapter14/GrandUnification.lean` | `TINT_DEF_00055_osc`, `_VBStar`, `_ACStar`, `_ACStar1`, `_ACGStar`, `_DenjoyStarIntegrable`, `_denjoyStarIntegral` | `none` |
| `TINT-LEM-00019` | §14.6.2 | `Chapter14/GrandUnification.lean` | `TINT_LEM_00019_acStar_closure`, `_acStar_iff_acStar1_closed` | `none` |
| `TINT-LEM-00020` | §14.6.3 | `Chapter14/GrandUnification.lean` | `TINT_LEM_00020_banach_zarecki_restricted`, `_hk_primitive_lusin_N` | **`AC_omega`** |
| `TINT-THM-00078` | §14.6.4 | `Chapter14/GrandUnification.lean` | `TINT_THM_00078_perron_subset_hk`, `_hk_subset_denjoyStar` | **`AC_omega`** |
| `TINT-THM-00079` | §14.6.5 | `Chapter14/GrandUnification.lean` | `TINT_THM_00079_denjoyStar_subset_perron`, `_grand_unification` | **`AC_omega`** |

## Nodos certificados — Capítulo 15 (`19/19` nodos, `TINT-LEAN-0016`, `closed v1.0.0` / `v0.16.0` — apertura formal del Tomo III)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00056` | §15.2.1 | `Chapter15/DaniellElementary.lean` | `TINT_DEF_00056_ElementaryLattice`, `_DaniellSystem` | `none` |
| `TINT-PRO-00066` | §15.2.2 | `Chapter15/DaniellElementary.lean` | `TINT_PRO_00066_lattice_equiv`, `_mono_triangle_modular`, `_d3_equivalences` | `none` |
| `TINT-EXA-00008` | §15.2.3 | `Chapter15/DaniellElementary.lean` | `TINT_EXA_00008_ccRn_riemann`, `_stepHalfOpen`, `_dirac_and_weighted`, `_lebesgue_model` | `none` |
| `TINT-CEX-00037` | §15.2.4 | `Chapter15/DaniellElementary.lean` | `TINT_CEX_00037_d3_essential` | `none` |
| `TINT-DEF-00057` | §15.3.1 | `Chapter15/DaniellExtension.lean` | `TINT_DEF_00057_UpCone`, `_DownCone`, `_upIntegral`, `_downIntegral` | `none` |
| `TINT-PRO-00067` | §15.3.2 | `Chapter15/DaniellExtension.lean` | `TINT_PRO_00067_upCone_props`, `_downCone_props` | `none` |
| `TINT-LEM-00021` | §15.3.3 | `Chapter15/DaniellExtension.lean` | `TINT_LEM_00021_upCone_monotone_closed` | **`AC_omega`** |
| `TINT-DEF-00058` | §15.3.4 | `Chapter15/DaniellExtension.lean` | `TINT_DEF_00058_upperIntegral`, `_lowerIntegral`, `_DaniellL1`, `_daniellIntegral`, `_IsDaniellNull`, `_DaniellAE` | `none` |
| `TINT-PRO-00068` | §15.3.5 | `Chapter15/DaniellExtension.lean` | `TINT_PRO_00068_upper_lower_and_null_props` | **`AC_omega`** |
| `TINT-THM-00080` | §15.4.1 | `Chapter15/DaniellExtension.lean` | `TINT_THM_00080_sandwich_lattice_density` | **`AC_omega`** |
| `TINT-THM-00081` | §15.4.2 | `Chapter15/DaniellExtension.lean` | `TINT_THM_00081_daniell_mct` | **`AC_omega`** |
| `TINT-COR-00026` | §15.4.3 | `Chapter15/DaniellExtension.lean` | `TINT_COR_00026_DaniellL1Quot`, `_daniell_fatou`, `_daniell_dct`, `_daniell_riesz_fischer` | **`AC_omega`** |
| `TINT-DEF-00059` | §15.5.1 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_DEF_00059_SatisfiesStone`, `_extMid`, `_IsDaniellMeasurable`, `_daniellMeasurableSets`, `_IsDaniellIntegrableSet`, `_daniellMeasure` | `none` |
| `TINT-LEM-00022` | §15.5.2 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_LEM_00022_stone_hereditary`, `_superlevel_integrable`, `_measurable_stability` | **`AC_omega`** |
| `TINT-THM-00082` | §15.5.3 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_THM_00082_daniellSigma`, `_daniellMeasureObj`, `_daniell_stone_measure`, `_measurable_equiv`, `_l1_representation` | **`AC_omega`** |
| `TINT-THM-00083` | §15.5.4 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_THM_00083_sigmaGenerated`, `_sigma_generated_subset`, `_restrictedMeasure`, `_uniqueness_sigma_finite` | **`AC_omega`** |
| `TINT-CEX-00038` | §15.5.5 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_CEX_00038_stone_essential` | `none` |
| `TINT-THM-00084` | §15.6.1 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_THM_00084_lebesgue_from_ccRn` | **`AC_omega`** |
| `TINT-PRO-00069` | §15.6.2 | `Chapter15/DaniellStoneRepresentation.lean` | `TINT_PRO_00069_daniellOuterMeasure`, `_outer_variational_caratheodory` | **`AC_omega`** |

## Nodos certificados — Capítulo 16 (`17/17` nodos, `TINT-LEAN-0017`, `closed v1.0.0` / `v0.17.0` — Medidas de Radon y Riesz–Markov–Kakutani)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00060` | §16.2.1 | `Chapter16/LCHTopologyUrysohn.lean` | `TINT_DEF_00060_TopSpace`, `_IsClosed`, `_closure`, `_interior`, `_IsContinuousReal`, `_IsCompact`, `_IsHausdorff`, `_IsPrecompact`, `_IsLCH`, `_IsSigmaCompact`, `_IsSecondCountable`, `_supp`, `_IsCc`, `_CompactPrec`, `_PrecOpen` | `none` |
| `TINT-PRO-00070` | §16.2.2 | `Chapter16/LCHTopologyUrysohn.lean` | `TINT_PRO_00070_compact_closed_and_extrema`, `_separate_compacts`, `_precompact_between` | `none` |
| `TINT-LEM-00023` | §16.2.3 | `Chapter16/LCHTopologyUrysohn.lean` | `TINT_LEM_00023_lch_urysohn` | **`DC`** |
| `TINT-PRO-00071` | §16.2.4 | `Chapter16/LCHTopologyUrysohn.lean` | `TINT_PRO_00071_partition_of_unity` | **`DC`** |
| `TINT-DEF-00061` | §16.3.1 | `Chapter16/RadonMeasures.lean` | `TINT_DEF_00061_borelSigmaTop`, `_IsOuterRegular`, `_IsInnerRegular`, `_IsRadonMeasure`, `_IsSignedRadon` | `none` |
| `TINT-PRO-00072` | §16.3.2 | `Chapter16/RadonMeasures.lean` | `TINT_PRO_00072_radon_inner_regular_finite_and_sigmaFinite`, `_topological_dini`, `_cc_daniell_stone_bridge` | `none` |
| `TINT-THM-00085` | §16.3.3 | `Chapter16/RadonMeasures.lean` | `TINT_THM_00085_secondCountable_exhaustion`, `_secondCountable_auto_radon` | **`AC_omega`** |
| `TINT-CEX-00039` | §16.3.4 | `Chapter16/RadonMeasures.lean` | `TINT_CEX_00039_prodDiscTop`, `_fiberMeasureVal`, `_fiberMeasure`, `_inner_regularity_fails_non_sigmaCompact` | **`AC_omega`** |
| `TINT-THM-00086` | §16.4.1 | `Chapter16/RieszMarkovKakutani.lean` | `TINT_THM_00086_IsPositiveCcFunctional`, `_rmkOpenVal`, `_rmkOuter`, `_rmkCompleteSigma`, `_rmkCompleteMeasure`, `_rmkBorelMeasure`, `_rmk_positive_representation` | **`DC`** |
| `TINT-PRO-00073` | §16.4.2 | `Chapter16/RieszMarkovKakutani.lean` | `TINT_PRO_00073_ccLattice`, `_local_bound_and_daniell`, `_daniellSystemOfPosCc`, `_daniell_rmk_coupling`, `_secondCountable_identity` | **`DC`** |
| `TINT-THM-00087` | §16.5.1 | `Chapter16/RieszMarkovKakutani.lean` | `TINT_THM_00087_cc_dense_Lp` | **`DC`** |
| `TINT-THM-00088` | §16.5.2 | `Chapter16/RieszMarkovKakutani.lean` | `TINT_THM_00088_IsContinuousOnSubspace`, `_lusin_lch` | **`DC`** |
| `TINT-DEF-00062` | §16.6.1 | `Chapter16/C0DualityRiesz1909.lean` | `TINT_DEF_00062_IsC0`, `_C0Space`, `_supNorm`, `_IsC0Pos` | `none` |
| `TINT-PRO-00074` | §16.6.2 | `Chapter16/C0DualityRiesz1909.lean` | `TINT_PRO_00074_c0_normedSpace`, `_c0_banach_lattice_and_cc_dense` | `none` |
| `TINT-PRO-00075` | §16.6.3 | `Chapter16/C0DualityRiesz1909.lean` | `TINT_PRO_00075_IsBoundedC0Functional`, `_opNorm`, `_posPartOnCone`, `_posPartFunc`, `_negPartFunc`, `_jordan_functional_decomp` | `none` |
| `TINT-THM-00089` | §16.6.4 | `Chapter16/C0DualityRiesz1909.lean` | `TINT_THM_00089_MrSpace`, `_rieszOp`, `_Mr_banach_and_jordan_char`, `_riesz_markov_kakutani_C0` | **`DC`** |
| `TINT-COR-00027` | §16.6.5 | `Chapter16/C0DualityRiesz1909.lean` | `TINT_COR_00027_IccTop`, `_IsNBV`, `_nbvOfMeasure`, `_riesz_1909_Icc` | **`DC`** |

## Nodos certificados — Capítulo 17 (`18/18` nodos, `TINT-LEAN-0018`, `closed v1.0.0` / `v0.18.0` — Medida de Haar y cierre de la Parte V)

| `result-id` | Localizador `TINT` | Módulo Lean | Declaraciones certificadas | `set-theoretic-choice` |
|---|---|---|---|---|
| `TINT-DEF-00063` | §17.2.1 | `Chapter17/TopologicalGroupsHaarDef.lean` | `TINT_DEF_00063_prodTop`, `_IsContinuousMap`, `_TopGroup`, `_LCHGroup`, `_setMul`, `_leftMulSet`, `_rightMulSet`, `_setInv`, `_setPow`, `_IsSymmetric`, `_leftTranslate`, `_rightTranslate`, `_reflectFun` | `none` |
| `TINT-PRO-00076` | §17.2.2 | `Chapter17/TopologicalGroupsHaarDef.lean` | `TINT_PRO_00076_group_homeomorphisms_and_cc`, `_symmetric_nbhd_and_compact_prod`, `_cc_uniform_continuity` | `none` |
| `TINT-DEF-00064` | §17.3.1 | `Chapter17/TopologicalGroupsHaarDef.lean` | `TINT_DEF_00064_IsLeftHaarMeasure`, `_IsRightHaarMeasure`, `_IsBiInvariantHaar` | `none` |
| `TINT-PRO-00077` | §17.3.2 | `Chapter17/TopologicalGroupsHaarDef.lean` | `TINT_PRO_00077_haar_equiv_integral`, `_haar_positivity_and_compact_iff` | **`DC`** |
| `TINT-DEF-00065` | §17.4.1 | `Chapter17/HaarExistence.lean` | `TINT_DEF_00065_HaarCoverSet`, `_haarRatio`, `_normHaarRatio` | `none` |
| `TINT-LEM-00024` | §17.4.2 | `Chapter17/HaarExistence.lean` | `TINT_LEM_00024_haarRatio_props` | `none` |
| `TINT-LEM-00025` | §17.4.3 | `Chapter17/HaarExistence.lean` | `TINT_LEM_00025_cartan_weil_quasi_additivity` | **`DC`** |
| `TINT-THM-00090` | §17.4.4 | `Chapter17/HaarExistence.lean` | `TINT_THM_00090_haar_existence_secondCountable` | **`DC`** |
| `TINT-LEM-00026` | §17.4.5 | `Chapter17/HaarExistence.lean` | `TINT_LEM_00026_PiIcc`, `_piIccTop`, `_HasFIP`, `_ProperFilter`, `_IsMaxProperFilter`, `_tychonoff_Icc_pi` | **`BPI`** |
| `TINT-THM-00091` | §17.4.6 | `Chapter17/HaarExistence.lean` | `TINT_THM_00091_haar_existence_general` | **`BPI`** |
| `TINT-LEM-00027` | §17.5.1 | `Chapter17/HaarUniquenessModular.lean` | `TINT_LEM_00027_continuous_fubini_radon` | **`DC`** |
| `TINT-THM-00092` | §17.5.2 | `Chapter17/HaarUniquenessModular.lean` | `TINT_THM_00092_haar_uniqueness` | **`DC`** |
| `TINT-COR-00028` | §17.5.3 | `Chapter17/HaarUniquenessModular.lean` | `TINT_COR_00028_euclidTop`, `_lebesgueBorelMeasure`, `_euclidAddTopGroup`, `_lebesgue_haar_char` | **`DC`** |
| `TINT-THM-00093` | §17.6.1 | `Chapter17/HaarUniquenessModular.lean` | `TINT_THM_00093_modularFunc`, `_reflectedMeasure`, `_modular_props_and_inversion` | **`DC`** |
| `TINT-PRO-00078` | §17.6.2 | `Chapter17/HaarUniquenessModular.lean` | `TINT_PRO_00078_IsUnimodular`, `_discreteTop`, `_discreteTopGroup`, `_countingMeasure`, `_unimodular_criteria` | **`DC`** |
| `TINT-EXA-00009` | §17.6.3 | `Chapter17/HaarExamplesConvolution.lean` | `TINT_EXA_00009_PosReal`, `_posRealTopGroup`, `_posRealHaarMeasure`, `_NZReal`, `_nzRealTopGroup`, `_nzRealHaarMeasure`, `_Circle`, `_circleTopGroup`, `_circleHaarMeasure`, `_canonical_unimodular_haar` | **`AC_omega`** |
| `TINT-CEX-00040` | §17.6.4 | `Chapter17/HaarExamplesConvolution.lean` | `TINT_CEX_00040_AffPos`, `_affPosTopGroup`, `_affLeftMeasure`, `_affRightMeasure`, `_affPos_non_unimodular` | **`DC`** |
| `TINT-PRO-00079` | §17.7.1 | `Chapter17/HaarExamplesConvolution.lean` | `TINT_PRO_00079_conv`, `_convolution_props` | **`DC`** |

## Reproducibilidad local

```bash
lake exe cache get
lake build
lake env lean TratadoIntegracion/Audit.lean
```

> **Nota sobre axiomas:** `#print axioms` reporta los axiomas metateóricos de Lean 4 (`propext`, `Classical.choice`, `Quot.sound`). La presencia de `Classical.choice` en el metanivel proviene de la representación de `ℝ` y los cocientes de Mathlib y no implica uso del axioma de elección en la teoría objeto (`set-theoretic-choice`).

## Licencia

Apache License 2.0 (véanse `LICENSE` y `NOTICE`).
