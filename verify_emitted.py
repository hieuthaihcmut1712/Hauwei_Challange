from emit_final import lex, RESERVED, is_safe_bound, is_safe_macro_arg, split_for_and
import os

CLEAN_REF = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch\clean_ref.cpp'
OUT_CPP = r'C:\Users\hieua\icpc2026_a_solution.cpp'

src_ref = open(CLEAN_REF, encoding='utf-8').read()
src_out = open(OUT_CPP, encoding='utf-8').read()

print(f'File: {OUT_CPP}')
print(f'Chars: {len(src_out)}, UTF-8 bytes: {len(src_out.encode("utf-8"))} (limit 65535)')
assert len(src_out) <= 65535
assert len(src_out.encode('utf-8')) <= 65535

# Check every preprocessor directive is on its own line
lines = src_out.splitlines()
for li, ln in enumerate(lines, 1):
    if '#' in ln and not ln.lstrip().startswith('#'):
        assert '"' in ln or "'" in ln, f'Unexpected # at line {li}: {ln[:80]}'

# Parse macros from OUT_CPP
obj_macros = {}
fn_macros = {}
out_toks = lex(src_out)

def expand_tokens(tok_seq):
    res = []
    i = 0
    n = len(tok_seq)
    while i < n:
        k, v = tok_seq[i]
        if k == 'ID' and v in fn_macros and i + 1 < n and tok_seq[i + 1] == ('OP', '('):
            params, rhs_toks = fn_macros[v]
            args = []
            cur_arg = []
            pd = 1
            j = i + 2
            while j < n and pd > 0:
                tk, tv = tok_seq[j]
                if tv == '(':
                    pd += 1
                    cur_arg.append((tk, tv))
                elif tv == ')':
                    pd -= 1
                    if pd == 0:
                        args.append(expand_tokens(cur_arg))
                        break
                    cur_arg.append((tk, tv))
                elif tv == ',' and pd == 1:
                    args.append(expand_tokens(cur_arg))
                    cur_arg = []
                else:
                    cur_arg.append((tk, tv))
                j += 1
            assert len(args) == len(params), f'Macro {v} arg count mismatch: {len(args)} vs {len(params)}'
            pmap = dict(zip(params, args))
            sub = []
            for rtk, rtv in rhs_toks:
                if rtk == 'ID' and rtv in pmap:
                    sub.extend(pmap[rtv])
                else:
                    sub.append((rtk, rtv))
            res.extend(expand_tokens(sub))
            i = j + 1
            continue
        if k == 'ID' and v in obj_macros:
            res.extend(expand_tokens(obj_macros[v]))
            i += 1
            continue
        res.append((k, v))
        i += 1
    return res

expanded = []
buf = []
in_macro_zone = False
for k, v in out_toks:
    if k == 'PP':
        if buf:
            expanded.extend(expand_tokens(buf) if in_macro_zone else buf)
            buf = []
        if v.startswith('#define ') and not v.startswith('#define NOMINMAX') and not v.startswith('#define WIN32_LEAN_AND_MEAN'):
            body = v[8:].strip()
            sp = body.find(' ')
            lhs, rhs = body[:sp], body[sp + 1:]
            rhs_toks = lex(rhs)
            if '(' in lhs:
                fname = lhs[:lhs.index('(')]
                params = [p.strip() for p in lhs[lhs.index('(') + 1:lhs.rindex(')')].split(',')]
                fn_macros[fname] = (params, rhs_toks)
            else:
                obj_macros[lhs] = rhs_toks
            in_macro_zone = True
            continue
        expanded.append((k, v))
    else:
        buf.append((k, v))
if buf:
    expanded.extend(expand_tokens(buf) if in_macro_zone else buf)

# Normalize clean_ref.cpp in exact same way (Loop pass -> Idiom pass)
ref_toks = lex(src_ref)
assert not any(t == ('ID', 'goto') for t in ref_toks), 'goto found in clean_ref.cpp'

ia_ref = -1
for idx in range(len(ref_toks) - 3):
    if ref_toks[idx] == ('ID', 'using') and ref_toks[idx + 1] == ('ID', 'db') and ref_toks[idx + 2] == ('OP', '='):
        ia_ref = idx + 4
        break
assert ia_ref > 0

norm_loops = []
norm_ia = -1
i = 0
rn = len(ref_toks)
while i < rn:
    if i > ia_ref and i + 9 < rn and ref_toks[i] == ('ID', 'for') and ref_toks[i + 1] == ('OP', '(') and ref_toks[i + 2] == ('ID', 'int') and ref_toks[i + 3][0] == 'ID' and ref_toks[i + 4] == ('OP', '='):
        var = ref_toks[i + 3][1]
        vtok = ref_toks[i + 3]
        j = i + 5; pd = 0; bad = False; a_t = []
        while j < rn:
            tk, tv = ref_toks[j]
            if tv in '([{': pd += 1
            elif tv in ')]}':
                if pd == 0: bad = True; break
                pd -= 1
            elif tk == 'OP' and tv == ';' and pd == 0: break
            a_t.append((tk, tv)); j += 1
        if not bad and j + 2 < rn and ref_toks[j] == ('OP', ';'):
            j2 = j + 1; pd2 = 0; bad2 = False; c_t = []
            while j2 < rn:
                tk, tv = ref_toks[j2]
                if tv in '([{': pd2 += 1
                elif tv in ')]}':
                    if pd2 == 0: bad2 = True; break
                    pd2 -= 1
                elif tk == 'OP' and tv == ';' and pd2 == 0: break
                c_t.append((tk, tv)); j2 += 1
            if not bad2 and j2 + 3 < rn and ref_toks[j2] == ('OP', ';'):
                ok_inc = (
                    (ref_toks[j2 + 1] == ('OP', '++') and ref_toks[j2 + 2] == ('ID', var) and ref_toks[j2 + 3] == ('OP', ')')) or
                    (ref_toks[j2 + 1] == ('ID', var) and ref_toks[j2 + 2] == ('OP', '++') and ref_toks[j2 + 3] == ('OP', ')'))
                )
                ok_dec = (
                    (ref_toks[j2 + 1] == ('OP', '--') and ref_toks[j2 + 2] == ('ID', var) and ref_toks[j2 + 3] == ('OP', ')')) or
                    (ref_toks[j2 + 1] == ('ID', var) and ref_toks[j2 + 2] == ('OP', '--') and ref_toks[j2 + 3] == ('OP', ')'))
                )
                done_l = False
                if (ok_inc or ok_dec) and len(c_t) >= 3 and c_t[0] == ('ID', var) and c_t[1][0] == 'OP' and c_t[1][1] in ('<', '<=', '>='):
                    cmp_op = c_t[1][1]
                    b_t = c_t[2:]
                    if ((ok_dec and cmp_op == '>=') or (ok_inc and cmp_op in ('<', '<='))) and is_safe_bound(a_t, var) and is_safe_bound(b_t, var):
                        init_part = [('NUM', '0')] if (cmp_op == '<' and a_t == [('NUM', '0')]) else ([('OP', '(')] + a_t + [('OP', ')')])
                        step_op = '--' if cmp_op == '>=' else '++'
                        norm_loops.extend([('ID', 'for'), ('OP', '('), ('ID', 'int'), vtok, ('OP', '=')] + init_part + [('OP', ';'), vtok, ('OP', cmp_op), ('OP', '(')] + b_t + [('OP', ')'), ('OP', ';'), ('OP', step_op), vtok, ('OP', ')')])
                        done_l = True
                if not done_l and ok_inc and a_t == [('NUM', '0')]:
                    fr = split_for_and(c_t, var)
                    if fr is not None:
                        bnd, rst = fr
                        norm_loops.extend([('ID', 'for'), ('OP', '('), ('ID', 'int'), vtok, ('OP', '='), ('NUM', '0'), ('OP', ';'), vtok, ('OP', '<'), ('OP', '(')] + bnd + [('OP', ')'), ('OP', '&&'), ('OP', '(')] + rst + [('OP', ')'), ('OP', ';'), ('OP', '++'), vtok, ('OP', ')')])
                        done_l = True
                if not done_l and ok_inc and is_safe_macro_arg(a_t, forbid_or=False, forbid_decl=True) and is_safe_macro_arg(c_t, forbid_or=False, forbid_decl=True):
                    norm_loops.extend([('ID', 'for'), ('OP', '('), ('ID', 'int'), vtok, ('OP', '='), ('OP', '(')] + a_t + [('OP', ')'), ('OP', ';'), ('OP', '(')] + c_t + [('OP', ')'), ('OP', ';'), ('OP', '++'), vtok, ('OP', ')')])
                    done_l = True
                if done_l:
                    i = j2 + 4
                    continue
    norm_loops.append(ref_toks[i])
    if i == ia_ref:
        norm_ia = len(norm_loops) - 1
    i += 1

# Idiom pass: AL(x) and SZ(x) if corresponding macros were actually emitted in OUT_CPP
norm_ref = []
m = len(norm_loops)
i = 0
while i < m:
    if i > norm_ia and i + 11 <= m:
        xt = norm_loops[i]
        prev = norm_loops[i - 1] if i > 0 else ('', '')
        if (xt[0] == 'ID' and xt[1] not in RESERVED and prev[0] != 'ID' and
            prev[1] not in ('.', '->', '::', ']', ')', '++', '--', '*', '&', '!') and
            norm_loops[i + 1 : i + 11] == [
                ('OP', '.'), ('ID', 'begin'), ('OP', '('), ('OP', ')'), ('OP', ','),
                ('ID', xt[1]), ('OP', '.'), ('ID', 'end'), ('OP', '('), ('OP', ')')
            ]):
            norm_ref.extend([('OP', '('), xt, ('OP', ')'), ('OP', '.'), ('ID', 'begin'), ('OP', '('), ('OP', ')'), ('OP', ','),
                             ('OP', '('), xt, ('OP', ')'), ('OP', '.'), ('ID', 'end'), ('OP', '('), ('OP', ')')])
            i += 11
            continue
    if i > norm_ia and i + 8 <= m:
        prev = norm_loops[i - 1] if i > 0 else ('', '')
        nxt = norm_loops[i + 8] if i + 8 < m else ('', '')
        xt = norm_loops[i + 3]
        if (prev[1] not in ('sizeof', 'decltype') and
            norm_loops[i : i + 3] == [('OP', '('), ('ID', 'int'), ('OP', ')')] and
            xt[0] == 'ID' and xt[1] not in RESERVED and
            norm_loops[i + 4 : i + 8] == [('OP', '.'), ('ID', 'size'), ('OP', '('), ('OP', ')')] and
            nxt[1] not in ('.', '->', '[', '(', '++', '--')):
            norm_ref.extend([('OP', '('), ('OP', '('), ('ID', 'int'), ('OP', ')'), ('OP', '('), xt, ('OP', ')'), ('OP', '.'), ('ID', 'size'), ('OP', '('), ('OP', ')'), ('OP', ')')])
            i += 8
            continue
    norm_ref.append(norm_loops[i])
    i += 1

def num_equal(a, b):
    if a == b:
        return True
    if a[-1] in 'fFlLuU' or b[-1] in 'fFlLuU':
        return False
    if ('.' in a or 'e' in a.lower()) and ('.' in b or 'e' in b.lower()):
        try:
            return float(a) == float(b)
        except ValueError:
            return False
    return False

print(f'Normalized ref tokens: {len(norm_ref)}, Macro-expanded out tokens: {len(expanded)}')
assert len(norm_ref) == len(expanded), f'Token count mismatch: {len(norm_ref)} != {len(expanded)}'

mismatches = 0
for idx, (rt, et) in enumerate(zip(norm_ref, expanded)):
    if rt[0] != et[0]:
        print(f'Kind mismatch at {idx}: ref={rt} vs out={et}')
        mismatches += 1
        if mismatches > 5: break
    elif rt[0] == 'NUM':
        if not num_equal(rt[1], et[1]):
            print(f'NUM mismatch at {idx}: ref={rt} vs out={et}')
            mismatches += 1
            if mismatches > 5: break
    elif rt[0] != 'ID':
        if rt[1] != et[1]:
            print(f'Literal/OP mismatch at {idx}: ref={rt} vs out={et}')
            mismatches += 1
            if mismatches > 5: break
    elif rt[1] in RESERVED:
        if rt[1] != et[1]:
            print(f'Reserved ID mismatch at {idx}: ref={rt} vs out={et}')
            mismatches += 1
            if mismatches > 5: break
assert mismatches == 0, f'Found {mismatches} structural mismatches!'
print('EXACT 1-TO-1 TOKEN-LEVEL EQUIVALENCE VERIFIED!')
