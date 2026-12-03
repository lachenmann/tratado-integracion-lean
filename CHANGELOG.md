# Registro de cambios (`tratado-integracion-lean`)

## [Unreleased] — 2026-12-03 (`TINT-LEAN-0002`, `proof-review`)

### Añadido
- Módulo `TratadoIntegracion/Chapter1/Archimedes.lean` certificando 4 nodos de §§1.4–1.5 (`TINT-PRO-00005`, `TINT-THM-00002`, `TINT-PRO-00006`, `TINT-CEX-00002`; 12 declaraciones).
- Módulo `TratadoIntegracion/Chapter1/Fermat.lean` certificando 4 nodos de §1.6 (`TINT-DEF-00002`, `TINT-PRO-00007`, `TINT-LEM-00002`, `TINT-THM-00003`; 17 declaraciones, construcción propia de raíces `q`-ésimas y potencias racionales sin `Real.rpow`).
- Módulo `TratadoIntegracion/Chapter1/BarrowDirichlet.lean` certificando 6 nodos de §§1.7–1.8 (`TINT-THM-00004`, `TINT-NOT-00001`, `TINT-COR-00002`, `TINT-CEX-00003`, `TINT-EXA-00001`, `TINT-PRO-00008`; 11 declaraciones).
- Completado el **Capítulo 1 (`23/23` nodos, `55` declaraciones)** auditado en `TratadoIntegracion/Audit.lean` (`0` violaciones estáticas, `0` warnings).
- Acta técnica de checkpoint `docs/checkpoints/TINT-LEAN-0002.md` (`status: proof-review`, sin etiqueta ni release hasta cotejo semántico independiente).

## [0.1.0] — 2026-12-02 (`TINT-LEAN-0001`)

### Añadido
- Infraestructura base del repositorio público de verificación formal en Lean 4 para el *Tratado de integración* (`TINT`), fijada en Lean `v4.32.1` y Mathlib `v4.32.1` (`520045ab14e26149ee970e2e617ca04b09bde5d6`), con `autoImplicit = false` y `warningAsError = true`.
- Módulo `TratadoIntegracion/Chapter1/PowerSums.lean` certificando 4 nodos del Capítulo 1 (`TINT-PRO-00001`, `TINT-PRO-00002`, `TINT-COR-00001`, `TINT-PRO-00003`).
- Módulo `TratadoIntegracion/Chapter1/Exhaustion.lean` certificando 5 nodos del Capítulo 1 (`TINT-THM-00001`, `TINT-LEM-00001`, `TINT-CEX-00001`, `TINT-DEF-00001`, `TINT-PRO-00004`).
- Módulo central de auditoría `TratadoIntegracion/Audit.lean` con `#print axioms` sobre todas las declaraciones certificadas.
- Flujo de integración continua `.github/workflows/ci.yml` (`lake exe cache get`, `lake build`, `TratadoIntegracion/Audit.lean` y escaneo estático anti-`sorry` / anti-`MeasureTheory`).
