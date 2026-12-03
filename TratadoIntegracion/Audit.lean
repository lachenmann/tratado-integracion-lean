import TratadoIntegracion.Chapter1.PowerSums
import TratadoIntegracion.Chapter1.Exhaustion

/-!
# Auditoría metateórica de axiomas — `TINT-LEAN-0001`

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
