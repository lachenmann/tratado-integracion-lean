import TratadoIntegracion.Chapter1.PowerSums
import TratadoIntegracion.Chapter1.Exhaustion
import TratadoIntegracion.Chapter1.Archimedes
import TratadoIntegracion.Chapter1.Fermat
import TratadoIntegracion.Chapter1.BarrowDirichlet

/-!
# Auditoría metateórica de axiomas — Capítulo 1 completo (`TINT-LEAN-0001` + `TINT-LEAN-0002`)

Ejecutar con:

    lake env lean TratadoIntegracion/Audit.lean

Cada `#print axioms` inspecciona la huella metateórica en Lean 4 de la
declaración certificada. Esta huella (`lean-meta-axioms`) se registra por
separado de `set-theoretic-choice` (`choice-use` del tratado objeto).
En particular, el tipo `ℝ` de Mathlib introduce `Classical.choice` en el
metanivel de Lean sin que ello implique uso del axioma de elección dentro de
la teoría objeto del *Tratado de integración*.
-/

-- Sección 1.2: Sumas finitas de potencias y desigualdades arquimedianas
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_PRO_00001_sum_naturals
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_PRO_00002_sum_squares
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_COR_00001_archimedean_squares_bounds
#print axioms TratadoIntegracion.Chapter1.PowerSums.TINT_PRO_00003_sum_cubes

-- Sección 1.3: Principio de exhaución en ℝ y funcional de área admisible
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

-- Secciones 1.4–1.5: Arquímedes (parábola, esfera) y fracaso de los indivisibles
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

-- Sección 1.6: Potencias racionales y cuadratura de Fermat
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

-- Secciones 1.7–1.8: Barrow–Newton–Leibniz y la función de Dirichlet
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
