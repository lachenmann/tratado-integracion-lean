# Registro de cambios (`tratado-integracion-lean`)

## [0.1.0] — 2026-12-02 (`TINT-LEAN-0001`)

### Añadido
- Infraestructura base del repositorio público de verificación formal en Lean 4 para el *Tratado de integración* (`TINT`), fijada en Lean `v4.32.1` y Mathlib `v4.32.1` (`520045ab14e26149ee970e2e617ca04b09bde5d6`), con `autoImplicit = false` y `warningAsError = true`.
- Módulo `TratadoIntegracion/Chapter1/PowerSums.lean` certificando 4 nodos del Capítulo 1 (`TINT-PRO-00001`, `TINT-PRO-00002`, `TINT-COR-00001`, `TINT-PRO-00003`).
- Módulo `TratadoIntegracion/Chapter1/Exhaustion.lean` certificando 5 nodos del Capítulo 1 (`TINT-THM-00001`, `TINT-LEM-00001`, `TINT-CEX-00001`, `TINT-DEF-00001`, `TINT-PRO-00004`).
- Módulo central de auditoría `TratadoIntegracion/Audit.lean` con `#print axioms` sobre todas las declaraciones certificadas.
- Flujo de integración continua `.github/workflows/ci.yml` (`lake exe cache get`, `lake build`, `TratadoIntegracion/Audit.lean` y escaneo estático anti-`sorry` / anti-`MeasureTheory`).
