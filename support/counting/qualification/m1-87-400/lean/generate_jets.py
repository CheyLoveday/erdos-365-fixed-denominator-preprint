from itertools import product
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import sys

out = Path(sys.argv[1])
shapes = {(2, 2): 7, (2, 3): 8, (3, 2): 8, (3, 3): 10, (4, 2): 10, (4, 3): 12, (5, 2): 11, (5, 3): 13}
lines = ['import E365M1.TiltedJets', 'import Mathlib.LinearAlgebra.Matrix.Notation', '',
    '/-! Exact left inverse certificates for the order-six Taylor cutoff. -/',
    'namespace E365M1', 'open Matrix', 'open scoped BigOperators', '',
    'set_option maxRecDepth 4096', 'set_option maxHeartbeats 0', '']
for (r, q), cutoff in shapes.items():
    cols = list(product(range(r+1),range(q+1)))
    n = len(cols)
    basis = {}
    keys = []
    rows = []
    for b in range(cutoff//6+1):
        for a in range(cutoff-6*b+1):
            initial = [comb(j,b)*comb(2*i+3*(j-b),a) if j>=b else 0 for i,j in cols]
            residual = list(map(Q,initial))
            for j in range(n):
                value = residual[j]
                if not value: continue
                if j not in basis:
                    basis[j] = [x/value for x in residual]
                    keys.append((a,b))
                    rows.append(initial)
                    break
                residual = [x-value*y for x,y in zip(residual,basis[j])]
    assert len(rows)==n
    block = [list(map(Q,row))+[Q(i==j) for j in range(n)] for i,row in enumerate(rows)]
    for i in range(n):
        k = next(k for k in range(i,n) if block[k][i])
        block[i],block[k] = block[k],block[i]
        pivot=block[i][i]
        block[i] = [x/pivot for x in block[i]]
        for k in range(n):
            if k!=i:
                scale=block[k][i]
                block[k] = [x-scale*y for x,y in zip(block[k],block[i])]
    entries=[row[n:] for row in block]
    d=lcm(*(x.denominator for row in entries for x in row))
    entries=[[int(x*d) for x in row] for row in entries]
    p=f'jets{r}{q}'
    lean_rows = ', '.join(f'({a}, {b})' for a,b in keys)
    lines += [f'private def {p} : Fin {n} → ℕ × ℕ := ![{lean_rows}]', '',
              f'private def {p}Inverse : Matrix (Fin {n}) (Fin {n}) ℤ := !![']
    lines += ['  '+', '.join(map(str,row))+(';' if i!=n-1 else ']') for i,row in enumerate(entries)]
    lines += ['', f'private theorem {p}Identity : {p}Inverse * jetMatrix {q} {p} = Matrix.diagonal (fun _ => ({d}:ℤ)) := by',
        '  decide', '', f'theorem tilted_jet_cutoff_{r}{q} {{K : Type*}} [Field K] [CharZero K]',
        f'    (v : Fin {n} → K)',
        f'    (h : ∀ a b, a + 6*b ≤ {cutoff} →',
        f'      ∑ k : Fin {n}, (jetEntry (k.val/{q+1}) (k.val%{q+1}) a b : K) * v k = 0) :',
        '    v = 0 := by',
        f'  exact jet_cutoff_of_left_inverse {q} {cutoff} {p} {p}Inverse {d} (by decide) (by decide) {p}Identity v h', '']
lines += ['end E365M1', '']
out.write_text('\n'.join(lines))
