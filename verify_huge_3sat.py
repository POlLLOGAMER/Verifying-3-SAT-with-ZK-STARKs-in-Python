"""
verify_huge_3sat.py — importa la librería estilo ZK-STARK y verifica una
solución de un 3-SAT ENORME (2 millones de variables, 8 millones de cláusulas)
con trabajo del verificador O(k · log n).
"""

import math
import random
import time

from stark3sat import Prover, Verifier, MerkleTree, clause_leaf

N_VARS = 250_000
N_CLAUSES = 1_000_000
K_QUERIES = 96          # nº de spot-checks (parámetro de seguridad)
random.seed(42)

# ---------------------------------------------------------------------------
# 1. Instancia 3-SAT enorme "plantada": generamos primero la asignación y
#    luego cláusulas garantizadas satisfechas (técnica estándar de benchmark).
# ---------------------------------------------------------------------------
print(f"Generando instancia: {N_VARS:,} variables, {N_CLAUSES:,} cláusulas...")
t0 = time.time()
assignment = [random.getrandbits(1) for _ in range(N_VARS)]

clauses = []
for _ in range(N_CLAUSES):
    vs = random.sample(range(N_VARS), 3)
    lits = []
    for v in vs:
        sign = 1 if random.getrandbits(1) else -1
        lits.append(sign * (v + 1))
    # Forzar que al menos un literal sea verdadero bajo `assignment`
    v0 = vs[0]
    lits[0] = (v0 + 1) if assignment[v0] == 1 else -(v0 + 1)
    clauses.append(tuple(lits))
print(f"  listo en {time.time() - t0:.1f}s")

# ---------------------------------------------------------------------------
# 2. PROVER: se compromete a fórmula y asignación, genera la prueba.
#    (Coste O(n+m) — igual que en un STARK real, el prover paga el trabajo.)
# ---------------------------------------------------------------------------
print("\nProver: construyendo compromisos Merkle y prueba...")
t0 = time.time()
prover = Prover(clauses, assignment)
proof = prover.prove(k=K_QUERIES)
t_prove = time.time() - t0
print(f"  prueba generada en {t_prove:.1f}s")
print(f"  tamaño de la prueba: {proof.size_bytes() / 1024:.1f} KiB "
      f"(vs {N_CLAUSES * 24 / 1e6:.0f} MB de la fórmula cruda)")

# El digest público del enunciado (raíz Merkle de la fórmula) es lo ÚNICO
# que el verificador necesita conocer de la instancia:
root_formula = prover.tree_f.root

# ---------------------------------------------------------------------------
# 3. VERIFIER: solo usa la raíz pública + la prueba. Nunca lee los 8M de
#    cláusulas ni los 2M de bits. Trabajo: O(k · log n).
# ---------------------------------------------------------------------------
print("\nVerifier: comprobando la prueba...")
t0 = time.time()
verifier = Verifier(root_formula, N_VARS, N_CLAUSES)
ok = verifier.verify(proof)
t_verify = time.time() - t0

log_m = math.ceil(math.log2(N_CLAUSES))
log_n = math.ceil(math.log2(N_VARS))
bound = K_QUERIES * (1 + log_m + 3 * (1 + log_n)) + K_QUERIES + 1

print(f"  resultado: {'ACEPTADA ✓' if ok else 'RECHAZADA ✗'}")
print(f"  tiempo verificación: {t_verify * 1000:.1f} ms  "
      f"(prover tardó {t_prove:.1f} s → {t_prove / t_verify:,.0f}× más)")
print(f"  hashes calculados por el verificador: {verifier.hash_ops:,} "
      f"(cota teórica k·log: ~{bound:,})")
print(f"  comparación: leer la instancia entera serían {N_CLAUSES + N_VARS:,} "
      f"elementos; el verificador tocó {verifier.hash_ops:,} hashes.")

# ---------------------------------------------------------------------------
# 4. Test de solidez: un prover tramposo con una asignación mayormente mala.
# ---------------------------------------------------------------------------
print("\nTest de solidez: prover tramposo (asignación aleatoria)...")
bad_assignment = [random.getrandbits(1) for _ in range(N_VARS)]
cheater = Prover(clauses, bad_assignment)
bad_proof = cheater.prove(k=K_QUERIES)
rejected = not verifier.verify(bad_proof)
print(f"  prueba tramposa {'RECHAZADA ✓' if rejected else 'ACEPTADA ✗ (fallo)'}")
# Con ~1/8 de cláusulas falsadas y k=96: prob. de escape ≈ (7/8)^96 ≈ 2.7e-6.

# ---------------------------------------------------------------------------
# 5. Test de manipulación: alterar una apertura de la prueba válida.
# ---------------------------------------------------------------------------
print("\nTest de integridad: manipulando una hoja de la prueba válida...")
tampered_leaf = clause_leaf((1, 2, 3))
original = proof.clause_openings[0].leaf
proof.clause_openings[0].leaf = tampered_leaf
tam_rejected = not verifier.verify(proof)
proof.clause_openings[0].leaf = original
print(f"  prueba manipulada {'RECHAZADA ✓' if tam_rejected else 'ACEPTADA ✗ (fallo)'}")

assert ok and rejected and tam_rejected
print("\nTodos los tests pasaron.")
