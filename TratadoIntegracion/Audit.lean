import TratadoIntegracion.Chapter1.PowerSums
import TratadoIntegracion.Chapter1.Exhaustion
import TratadoIntegracion.Chapter1.Archimedes
import TratadoIntegracion.Chapter1.Fermat
import TratadoIntegracion.Chapter1.BarrowDirichlet
import TratadoIntegracion.Chapter2.Partitions
import TratadoIntegracion.Chapter2.Darboux
import TratadoIntegracion.Chapter2.RiemannEquiv
import TratadoIntegracion.Chapter2.AlgebraProperties
import TratadoIntegracion.Chapter2.Pathologies
import TratadoIntegracion.Chapter2.FTC
import TratadoIntegracion.Chapter3.OscillationMeasureZero
import TratadoIntegracion.Chapter3.LebesgueVitaliCantor

/-!
# Auditoría metateórica de axiomas — Capítulos 1–2 completos y Capítulo 3 §§3.2–3.3 (`TINT-LEAN-0001`–`0004`)

Ejecutar con:

    lake env lean TratadoIntegracion/Audit.lean

Cada `#print axioms` inspecciona la huella metateórica en Lean 4 de la
declaración certificada. Esta huella (`lean-meta-axioms`) se registra por
separado de `set-theoretic-choice` (`choice-use` del tratado objeto).
En particular, el tipo `ℝ` de Mathlib introduce `Classical.choice` en el
metanivel de Lean sin que ello implique uso del axioma de elección dentro de
la teoría objeto del *Tratado de integración*.
-/

-- Capítulo 1, Sección 1.2: Sumas finitas de potencias y desigualdades arquimedianas
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_PRO_00001_sum_naturals
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_PRO_00002_sum_squares
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_COR_00001_archimedean_squares_bounds
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_PRO_00003_sum_cubes

-- Capítulo 1, Sección 1.3: Principio de exhaución en ℝ y funcional de área admisible
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_THM_00001_exhaustion_unique
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_THM_00001_exhaustion_tendsto
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_THM_00001_exhaustion_monotone
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_LEM_00001_eudoxus_archimedes
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_CEX_00001_exhaustion_necessity
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_DEF_00001_AdmissibleArea
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_DEF_00001_AdditiveAreaFamily
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_PRO_00004_finite_additivity
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_PRO_00004_abs_bound
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_PRO_00004_const
#print axioms TratadoIntegracion.Chapter1.Exhaustion.TINT_PRO_00004_locality

-- Capítulo 1, Secciones 1.4–1.5: Arquímedes (parábola, esfera) y fracaso de los indivisibles
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00005_parabolicHeight
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00005_archTriangleRoof
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00005_archTriangleArea
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00005_triangle_area_formula
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00005_quarter_ratio
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00005_residual_heights
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_THM_00002_quadrature_x_sq
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_THM_00002_extZero
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_THM_00002_quadrature_parabolic_segment
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_PRO_00006_sphere_volume
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_CEX_00002_segLength
#print axioms TratadoIntegracion.Chapter1.Archimedes.TINT_CEX_00002_indivisibles_failure

-- Capítulo 1, Sección 1.6: Potencias racionales y cuadratura de Fermat
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_DEF_00002_nthRoot
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_DEF_00002_nthRoot_nonneg
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_DEF_00002_nthRoot_pow
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_DEF_00002_nthRoot_unique
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_DEF_00002_ratPowPair
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_DEF_00002_ratPow
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_well_defined
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_ratPow_eq_pair
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_ratPow_nonneg
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_ratPow_zero
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_ratPow_one
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_algebra
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_strictMono
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_PRO_00007_unit_interval
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_LEM_00002_fermat_quotient_bounds
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_THM_00003_powerFun
#print axioms TratadoIntegracion.Chapter1.Fermat.TINT_THM_00003_fermat_quadrature

-- Capítulo 1, Secciones 1.7–1.8: Barrow–Newton–Leibniz y la función de Dirichlet
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_THM_00004_barrow_deriv
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_THM_00004_barrow_weierstrass_bounds
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_NOT_00001_evalBar
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_COR_00002_newton_leibniz
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_COR_00002_admissible_unique
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_CEX_00003_stepFun
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_CEX_00003_stepArea
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_CEX_00003_continuity_essential
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_EXA_00001_dirichlet
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_PRO_00008_dirichlet_nowhere_continuous
#print axioms TratadoIntegracion.Chapter1.BarrowDirichlet.TINT_PRO_00008_dirichlet_no_antiderivative

-- Capítulo 2, Sección 2.2: Particiones, refinamientos y teorema de Cauchy
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_DEF_00003_Partition
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_DEF_00003_Tag
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_DEF_00003_leftTag
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_DEF_00003_riemannSum
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_sum_widths
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_equidistant
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_equidistant_mesh
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_exists_equidistant_mesh_lt
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_commonRefinement
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_coverIdx
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_coverIdx_spec
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_coverIdx_unique
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_mesh_le_of_refines
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_sum_regroup
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_commonRefinement_unique
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_insertNode
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_restrictLeft
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_restrictRight
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_LEM_00003_sum_split_at_node
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_THM_00005_cauchy_exists_unique
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_THM_00005_cauchyIntegral
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_THM_00005_cauchyIntegral_spec
#print axioms TratadoIntegracion.Chapter2.Partitions.TINT_THM_00005_cauchyAreaFamily

-- Capítulo 2, Secciones 2.3.1–2.3.5: Sumas, integrales y criterio de Darboux
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00004_subInf
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00004_subSup
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00004_lowerSum
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00004_upperSum
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_PRO_00009_darboux_bounds
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_PRO_00009_refinement_mono
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_PRO_00009_lower_le_upper
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00005_lowerIntegral
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00005_upperIntegral
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00005_lower_le_upper
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_DEF_00005_DarbouxIntegrable
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_NOT_00002_RiemannSet
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_NOT_00002_integral
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_NOT_00002_integral_eq_upper
#print axioms TratadoIntegracion.Chapter2.Darboux.TINT_THM_00006_darboux_criterion

-- Capítulo 2, Secciones 2.3.6–2.3.7: Equivalencia entre Darboux y Riemann
#print axioms TratadoIntegracion.Chapter2.RiemannEquiv.TINT_LEM_00004_tag_approx
#print axioms TratadoIntegracion.Chapter2.RiemannEquiv.TINT_LEM_00004_small_mesh_stability
#print axioms TratadoIntegracion.Chapter2.RiemannEquiv.TINT_THM_00007_darboux_iff_riemann

-- Capítulo 2, Sección 2.4: Clases integrables, propiedades estructurales e integral orientada
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_THM_00008_continuous_integrable
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_THM_00008_monotone_integrable
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_THM_00008_antitone_integrable
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_add
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_smul
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_mono
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_bounds
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_abs
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_mul
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00010_finite_mod
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00011_interval_additivity
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_PRO_00011_subinterval
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_CNV_00001_orientedIntegral
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_CNV_00001_self
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_CNV_00001_of_lt
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_CNV_00001_swap
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_COR_00003_oriented_add
#print axioms TratadoIntegracion.Chapter2.AlgebraProperties.TINT_COR_00003_riemannAreaFamily

-- Capítulo 2, Sección 2.5: Frontera de Riemann (Dirichlet, no acotadas, Thomae y composición)
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_CEX_00004_dirichlet_not_integrable
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_CEX_00005_invSqrt
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_CEX_00005_unbounded_not_integrable
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_EXA_00002_thomae
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_EXA_00002_thomae_rat
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_EXA_00002_thomae_zero
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_EXA_00002_thomae_irr
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_EXA_00002_den_minimal
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_PRO_00012_thomae_properties
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_CEX_00006_stepFun
#print axioms TratadoIntegracion.Chapter2.Pathologies.TINT_CEX_00006_comp_not_integrable

-- Capítulo 2, Sección 2.6: Teorema Fundamental del Cálculo, partes y cambio de variable
#print axioms TratadoIntegracion.Chapter2.FTC.TINT_THM_00009_ftc1
#print axioms TratadoIntegracion.Chapter2.FTC.TINT_THM_00009_ftc1_continuous
#print axioms TratadoIntegracion.Chapter2.FTC.TINT_THM_00010_ftc2
#print axioms TratadoIntegracion.Chapter2.FTC.TINT_THM_00011_integration_by_parts
#print axioms TratadoIntegracion.Chapter2.FTC.TINT_THM_00012_change_of_variables

-- Capítulo 3, Sección 3.2: Oscilación, contenido nulo y medida nula elemental
#print axioms TratadoIntegracion.Chapter3.TINT_DEF_00006_setOsc
#print axioms TratadoIntegracion.Chapter3.TINT_DEF_00006_pointOsc
#print axioms TratadoIntegracion.Chapter3.TINT_DEF_00006_discontSet
#print axioms TratadoIntegracion.Chapter3.TINT_DEF_00006_oscGeSet
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00013_setOsc_eq_sSup_abs_diff
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00013_setOsc_mono
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00013_continuousWithinAt_iff_pointOsc_zero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00013_oscGeSet_isClosed_isCompact
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00013_discontSet_eq_iUnion
#print axioms TratadoIntegracion.Chapter3.TINT_DEF_00007_HasContentZero
#print axioms TratadoIntegracion.Chapter3.TINT_DEF_00007_HasElementalMeasureZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_subset_mono
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_finite_contentZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_contentZero_imp_measureZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_countable_measureZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_rat_measureZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_union_contentZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_finset_biUnion_contentZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_compact_measureZero_iff_contentZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_interval_cover_length_gt
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00014_interval_not_measureZero
#print axioms TratadoIntegracion.Chapter3.TINT_CEX_00007_rat_unit_cover_length_ge
#print axioms TratadoIntegracion.Chapter3.TINT_CEX_00007_rat_unit_measureZero_not_contentZero
#print axioms TratadoIntegracion.Chapter3.TINT_LEM_00005_countable_iUnion_measureZero

-- Capítulo 3, Sección 3.3: Criterio de Lebesgue–Vitali y conjunto ternario de Cantor
#print axioms TratadoIntegracion.Chapter3.TINT_THM_00013_lebesgue_vitali
#print axioms TratadoIntegracion.Chapter3.TINT_COR_00004_comp_continuous
#print axioms TratadoIntegracion.Chapter3.TINT_COR_00004_div
#print axioms TratadoIntegracion.Chapter3.TINT_EXA_00003_cantorStage
#print axioms TratadoIntegracion.Chapter3.TINT_EXA_00003_cantorSet
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00015_cantorLeft
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00015_cantor_structure
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00015_cantor_contentZero
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00015_cantor_uncountable
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00015_cantorIndicator
#print axioms TratadoIntegracion.Chapter3.TINT_PRO_00015_cantorIndicator_properties
