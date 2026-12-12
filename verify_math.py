import random

def full_eval(pi, L0, O, P, gd, S, R):
    N = len(pi)
    T = L0
    C = 0
    for u in pi:
        C += P[u] * T + gd[u] * O[u]
        T += O[u]
    G = sum(S[pi[k]][pi[k+1]] for k in range(N - 1))
    E = sum(R[pi[k]][pi[k+1]] for k in range(N - 1))
    return C, G, E

def test_formulas():
    rng = random.Random(42)
    N = 18
    L0 = 13
    O = [rng.randint(1, 20) for _ in range(N)]
    P = [rng.randint(1, 20) for _ in range(N)]
    gd = [rng.randint(0, 15) for _ in range(N)]
    S = [[rng.randint(0, 1000) for _ in range(N)] for _ in range(N)]
    R = [[rng.randint(0, 200) for _ in range(N)] for _ in range(N)]

    for _ in range(300):
        pi = list(range(N))
        rng.shuffle(pi)
        pO = [0]*(N+1)
        pP = [0]*(N+1)
        for k in range(N):
            pO[k+1] = pO[k] + O[pi[k]]
            pP[k+1] = pP[k] + P[pi[k]]
        C0, G0, E0 = full_eval(pi, L0, O, P, gd, S, R)

        # 1. Test revA_swap: A=[a..b], B=[b+1..c] -> B + rev(A)
        a = rng.randint(0, N-2)
        b = rng.randint(a, N-2)
        c = rng.randint(b+1, N-1)
        a0, a1, b0, b1 = pi[a], pi[b], pi[b+1], pi[c]
        dg = S[b1][a1] - S[a1][b0]
        de = R[b1][a1] - R[a1][b0]
        OA = 0; PA = 0; sumOP = 0; vA = 0
        for k in range(a, b):
            u, v = pi[k], pi[k+1]
            dg += S[v][u] - S[u][v]
            de += R[v][u] - R[u][v]
            vA += P[u] * OA
            OA += O[u]; PA += P[u]; sumOP += O[u] * P[u]
        u = pi[b]
        vA += P[u] * OA
        OA += O[u]; PA += P[u]; sumOP += O[u] * P[u]
        if a > 0:
            uL = pi[a-1]
            dg += S[uL][b0] - S[uL][a0]
            de += R[uL][b0] - R[uL][a0]
        if c + 1 < N:
            uR = pi[c+1]
            dg += S[a0][uR] - S[b1][uR]
            de += R[a0][uR] - R[b1][uR]
        OB = pO[c+1] - pO[b+1]
        PB = pP[c+1] - pP[b+1]
        dc = (OA * PA - sumOP - 2 * vA) + OB * PA - OA * PB
        pi_new = pi[:a] + pi[b+1:c+1] + list(reversed(pi[a:b+1])) + pi[c+1:]
        C1, G1, E1 = full_eval(pi_new, L0, O, P, gd, S, R)
        assert (C1 - C0, G1 - G0, E1 - E0) == (dc, dg, de), f"revA_swap mismatch {(C1-C0, G1-G0, E1-E0)} vs {(dc, dg, de)}"

        # 2. Test 4-block permutation (perm of 4 blocks on [l0..r3])
        pts = sorted(rng.sample(range(N+1), 5))
        if pts[1] > pts[0] and pts[2] > pts[1] and pts[3] > pts[2] and pts[4] > pts[3]:
            blks = [(pts[i], pts[i+1]-1) for i in range(4)]
            Ob = [pO[r+1] - pO[l] for l, r in blks]
            Pb = [pP[r+1] - pP[l] for l, r in blks]
            for perm in [(1,3,0,2), (2,0,3,1)]:
                pos_p = [0]*4
                for idx, b_id in enumerate(perm):
                    pos_p[b_id] = idx
                dc4 = 0
                for i in range(4):
                    for j in range(i+1, 4):
                        if pos_p[i] > pos_p[j]:
                            dc4 += Pb[i] * Ob[j] - Ob[i] * Pb[j]
                dg4 = 0; de4 = 0
                l0, r3 = blks[0][0], blks[3][1]
                # subtract old junctions
                if l0 > 0:
                    dg4 -= S[pi[l0-1]][pi[blks[0][0]]]
                    de4 -= R[pi[l0-1]][pi[blks[0][0]]]
                for i in range(3):
                    dg4 -= S[pi[blks[i][1]]][pi[blks[i+1][0]]]
                    de4 -= R[pi[blks[i][1]]][pi[blks[i+1][0]]]
                if r3 + 1 < N:
                    dg4 -= S[pi[blks[3][1]]][pi[r3+1]]
                    de4 -= R[pi[blks[3][1]]][pi[r3+1]]
                # add new junctions
                if l0 > 0:
                    dg4 += S[pi[l0-1]][pi[blks[perm[0]][0]]]
                    de4 += R[pi[l0-1]][pi[blks[perm[0]][0]]]
                for i in range(3):
                    dg4 += S[pi[blks[perm[i]][1]]][pi[blks[perm[i+1]][0]]]
                    de4 += R[pi[blks[perm[i]][1]]][pi[blks[perm[i+1]][0]]]
                if r3 + 1 < N:
                    dg4 += S[pi[blks[perm[3]][1]]][pi[r3+1]]
                    de4 += R[pi[blks[perm[3]][1]]][pi[r3+1]]
                pi4 = pi[:l0]
                for b_id in perm:
                    pi4.extend(pi[blks[b_id][0]:blks[b_id][1]+1])
                pi4.extend(pi[r3+1:])
                C4, G4, E4 = full_eval(pi4, L0, O, P, gd, S, R)
                assert (C4 - C0, G4 - G0, E4 - E0) == (dc4, dg4, de4), "4-opt mismatch"

    print("All 300 random revA_swap and 4-opt delta tests PASSED!")

if __name__ == "__main__":
    test_formulas()
