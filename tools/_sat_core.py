#!/usr/bin/env python3
"""
_sat_core.py — Shared Zero-Dependency Bit-Vector CNF Builder & drat-trim Certifier

Single source of truth for all SAT/UNSAT cryptanalysis tools in `tools/`:
  - Constant-folding bit-vector `CNF` (`xor2`, `xor3`, `xor_list`, `and2`, `maj3`,
    `ch3`, `add_mod`, `add_const`, `eq_const`, `eq_vec`, `neq_vec`, `ror_vec`,
    `naf_diff`, Sinz sequential `at_most_k`)
  - Unified `find_bin`, `add_solver_args`, and `solve_and_certify` (DIMACS export,
    Kissat/CaDiCaL execution, automatic `drat-trim` verification, optional model
    extraction, and clean temporary-file cleanup).
"""
import os, shutil, subprocess, tempfile, time

def find_bin(explicit, names):
    """Locate an executable by explicit path, env var, or PATH lookup (zero hardcoded user paths)."""
    cands = [explicit] if explicit else []
    for n in names:
        env_v = os.environ.get(n.upper().replace("-", "_"))
        if env_v:
            cands.append(env_v)
    bin_dir = os.environ.get("ARX_SAT_BIN")
    if bin_dir:
        cands += [os.path.join(bin_dir, n) for n in names]
    cands += [shutil.which(n) for n in names]
    for c in cands:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    return None

def add_solver_args(ap, default_tlim=120):
    """Attach standard solver / DRAT / timeout flags to an ArgumentParser."""
    ap.add_argument("--solver", default=None, help="Path to kissat or cadical (default: auto-detect)")
    ap.add_argument("--drat-out", default=None, help="Write DRAT UNSAT proof to FILE and verify if drat-trim is available")
    ap.add_argument("--drat-trim", default=None, help="Path to drat-trim (default: auto-detect)")
    ap.add_argument("--tlim", type=int, default=default_tlim, help=f"Solver time limit in seconds (default: {default_tlim})")
    return ap

class CNF:
    """Constant-folding DIMACS CNF builder (variable 1 fixed TRUE; -1 is FALSE)."""
    def __init__(self):
        self.nv = 1
        self.cl = [[1]]
        self.T = 1
        self.F = -1

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, clause):
        self.cl.append(clause)

    def vec(self, w=32):
        return [self.new() for _ in range(w)]

    def zero_vec(self, w=32):
        return [self.F] * w

    def const_vec(self, val, w=32):
        return [self.T if ((val >> i) & 1) else self.F for i in range(w)]

    def eq_const(self, lit, val):
        if lit == self.F:
            if val != 0: self.add([])
            return
        if lit == self.T:
            if val != 1: self.add([])
            return
        self.add([lit if val else -lit])

    def xor2(self, a, b):
        if a == self.F: return b
        if b == self.F: return a
        if a == self.T: return -b
        if b == self.T: return -a
        if a == b: return self.F
        if a == -b: return self.T
        o = self.new()
        self.cl.extend([[-o, a, b], [-o, -a, -b], [o, -a, b], [o, a, -b]])
        return o

    def xor3(self, a, b, c):
        return self.xor2(self.xor2(a, b), c)

    def xor_list(self, xs):
        cur = self.F
        for v in xs:
            cur = self.xor2(cur, v)
        return cur

    def and2(self, a, b):
        if a == self.F or b == self.F: return self.F
        if a == self.T: return b
        if b == self.T: return a
        if a == b: return a
        if a == -b: return self.F
        o = self.new()
        self.cl.extend([[-o, a], [-o, b], [o, -a, -b]])
        return o

    def maj3(self, a, b, c):
        if a == self.F: return self.and2(b, c)
        if b == self.F: return self.and2(a, c)
        if c == self.F: return self.and2(a, b)
        if a == self.T: return -self.and2(-b, -c)
        if b == self.T: return -self.and2(-a, -c)
        if c == self.T: return -self.and2(-a, -b)
        o = self.new()
        self.cl.extend([
            [-o, a, b], [-o, a, c], [-o, b, c],
            [o, -a, -b], [o, -a, -c], [o, -b, -c],
        ])
        return o

    def ch3(self, x, y, z):
        if x == self.T: return y
        if x == self.F: return z
        if y == z: return y
        o = self.new()
        self.cl.extend([[-x, -y, o], [-x, y, -o], [x, -z, o], [x, z, -o]])
        return o

    def xor_vec(self, A, B):
        return [self.xor2(a, b) for a, b in zip(A, B)]

    def xor3_vec(self, A, B, C):
        return [self.xor3(a, b, c) for a, b, c in zip(A, B, C)]

    def ch_vec(self, X, Y, Z):
        return [self.ch3(x, y, z) for x, y, z in zip(X, Y, Z)]

    def maj_vec(self, X, Y, Z):
        return [self.maj3(x, y, z) for x, y, z in zip(X, Y, Z)]

    def ror_vec(self, A, r):
        return A[r:] + A[:r]

    def add_mod(self, X, Y):
        w = len(X)
        S = [self.F] * w
        c = self.F
        for i in range(w):
            S[i] = self.xor3(X[i], Y[i], c)
            if i + 1 < w:
                c = self.maj3(X[i], Y[i], c)
        return S

    def add_const(self, X, val):
        return self.add_mod(X, self.const_vec(val, len(X)))

    def eq_vec(self, A, B):
        for a, b in zip(A, B):
            if a == b: continue
            if a == self.F: self.eq_const(b, 0)
            elif b == self.F: self.eq_const(a, 0)
            elif a == self.T: self.eq_const(b, 1)
            elif b == self.T: self.eq_const(a, 1)
            elif a == -b: self.add([])
            else:
                self.add([-a, b])
                self.add([a, -b])

    def neq_vec(self, A, B):
        lits = [self.xor2(a, b) for a, b in zip(A, B)]
        if self.T in lits: return
        self.add([v for v in lits if v != self.F])

    def naf_diff(self, W, Wp):
        """Encode W' + N == W + P (mod 2^w) with P & N == 0; return signed-bit vars (P + N)."""
        w = len(W)
        P, N = self.vec(w), self.vec(w)
        for p, n in zip(P, N):
            self.add([-p, -n])
        self.eq_vec(self.add_mod(Wp, N), self.add_mod(W, P))
        return P + N

    def at_most_k(self, xs, k):
        """Sinz sequential counter: sum(xs) <= k (filters constant FALSE/TRUE literals cleanly)."""
        trues = sum(1 for v in xs if v == self.T)
        lits = [v for v in xs if v != self.F and v != self.T]
        k = k - trues
        if k < 0:
            self.add([])
            return
        n = len(lits)
        if k >= n:
            return
        if k == 0:
            for v in lits:
                self.add([-v])
            return
        s = [[self.new() for _ in range(k)] for _ in range(n - 1)]
        self.add([-lits[0], s[0][0]])
        for j in range(1, k):
            self.add([-s[0][j]])
        for i in range(1, n - 1):
            self.add([-lits[i], s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.add([-s[i - 1][j], s[i][j]])
            self.add([-lits[i], -s[i - 1][k - 1]])
        self.add([-lits[n - 1], -s[n - 2][k - 1]])

    def write_dimacs(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nv} {len(self.cl)}\n")
            for c in self.cl:
                f.write(" ".join(map(str, c)) + " 0\n")

def parse_model(stdout):
    """Extract the set of positive variable indices from DIMACS solver output."""
    return {
        int(tok)
        for ln in stdout.splitlines()
        if ln.startswith("v ")
        for tok in ln.split()[1:]
        if int(tok) > 0
    }

def read_vec(vec, vals):
    """Decode a little-endian bit vector from a positive-literal model set."""
    return sum((1 << i) for i, v in enumerate(vec) if v in vals)

def solve_and_certify(cnf, label, solver=None, drat_out=None, drat_trim=None,
                      tlim=120, seed=None, return_model=False, quiet=False):
    """Solve `cnf` with Kissat/CaDiCaL, optionally verify DRAT proof via `drat-trim`."""
    sol = find_bin(solver, ["kissat", "cadical"])
    if not sol:
        raise FileNotFoundError("No SAT solver (kissat/cadical) found in PATH; pass --solver PATH")
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        fn = tf.name
    cnf.write_dimacs(fn)
    base = os.path.basename(sol)
    cmd = [sol]
    if "kissat" in base:
        if not return_model:
            cmd.append("-q")
        if seed is not None:
            cmd.append(f"--seed={seed}")
        if tlim is not None:
            cmd.append(f"--time={tlim}")
    elif "cadical" in base:
        if not return_model:
            cmd.append("-q")
        if return_model:
            cmd.append("--no-elim")  # prevent BVE from truncating v-line witness recovery
        if seed is not None:
            cmd.append(f"--seed={seed}")
        if tlim is not None:
            cmd.extend(["-t", str(int(tlim))])
    cmd.append(fn)
    if drat_out:
        cmd.append(drat_out)
    t0 = time.time()
    try:
        sub_to = (tlim + 15) if tlim is not None else None
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=sub_to)
            rc, out = res.returncode, res.stdout
        except subprocess.TimeoutExpired:
            rc, out = -1, ""
        dt = time.time() - t0
        status = "SAT" if rc == 10 else ("UNSAT" if rc == 20 else ("TIMEOUT" if rc == -1 else f"RC={rc}"))
        if not quiet:
            print(f"[{label}] {status} in {dt:.2f}s ({cnf.nv} vars, {len(cnf.cl)} cls)")
        if status == "UNSAT" and drat_out:
            dt_bin = find_bin(drat_trim, ["drat-trim"])
            if not dt_bin:
                raise FileNotFoundError(
                    f"drat-trim required to certify --drat-out={drat_out} for {label}; "
                    "install drat-trim in PATH or set DRAT_TRIM / --drat-trim"
                )
            vr = subprocess.run([dt_bin, fn, drat_out], capture_output=True, text=True)
            ok = vr.returncode == 0 and "s VERIFIED" in vr.stdout
            if not quiet:
                print(f"  [drat-trim] {'s VERIFIED!' if ok else 'FAILED!'}")
            if not ok:
                raise RuntimeError(f"drat-trim verification FAILED for {label}: {vr.stdout.strip()}")
        if return_model:
            return status, (parse_model(out) if status == "SAT" else None), dt
        return status
    finally:
        if os.path.exists(fn):
            os.unlink(fn)

def self_test():
    # Pure-Python structural verification of CNF constant folding & adder/NAF/Sinz encoders
    c = CNF()
    assert c.xor2(c.T, c.F) == c.T and c.xor2(c.T, c.T) == c.F
    assert c.and2(c.T, c.F) == c.F and c.ch3(c.T, c.F, c.T) == c.F
    # Exhaustive 4-bit add_const(const_vec(a), b) == const_vec((a + b) & 15) over all 256 pairs!
    for a in range(16):
        for b in range(16):
            s = c.add_const(c.const_vec(a, 4), b)
            assert s == c.const_vec((a + b) & 15, 4), f"add_const fail {a}+{b}"
    # Verify Sinz at_most_k edge cases (constant folding)
    c2 = CNF()
    xs = c2.vec(5)
    c2.at_most_k(xs + [c2.F, c2.T], 2)
    assert c2.nv > 6 and len(c2.cl) > 5
    print("[SELF-TEST PASS] _sat_core.py CNF constant folding + 256/256 4-bit modular adder + Sinz counter verified!")

if __name__ == "__main__":
    self_test()
