from collections import Counter
import os

CLEAN_REF = r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch\clean_ref.cpp'
OUT_CPP = r'C:\Users\hieua\icpc2026_a_solution.cpp'

OP3 = {'>>=', '<<=', '->*', '...'}
OP2 = {'<=', '>=', '==', '!=', '&&', '||', '++', '--', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<', '>>', '::', '->', '.*'}

def lex(text):
    res = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in ' \t\r\n':
            i += 1
            continue
        if c == '#':
            j = i
            while j < n and text[j] != '\n':
                if text[j] == '\\' and j + 1 < n and text[j + 1] == '\n':
                    j += 2
                else:
                    j += 1
            res.append(('PP', text[i:j]))
            i = j
            continue
        if c == '/' and i + 1 < n and text[i + 1] == '/':
            j = text.find('\n', i)
            i = n if j == -1 else j + 1
            continue
        if c == '/' and i + 1 < n and text[i + 1] == '*':
            j = text.find('*/', i + 2)
            i = (j + 2) if j != -1 else n
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == '\\':
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            res.append(('STR', text[i:j]))
            i = j
            continue
        if c == "'":
            j = i + 1
            while j < n:
                if text[j] == '\\':
                    j += 2
                elif text[j] == "'":
                    j += 1
                    break
                else:
                    j += 1
            res.append(('CHR', text[i:j]))
            i = j
            continue
        if c.isalpha() or c == '_':
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == '_'):
                j += 1
            res.append(('ID', text[i:j]))
            i = j
            continue
        if c.isdigit() or (c == '.' and i + 1 < n and text[i + 1].isdigit()):
            j = i
            while j < n and (text[j].isalnum() or text[j] in '._'):
                if text[j] in 'eE' and j + 1 < n and text[j + 1] in '+-':
                    j += 2
                else:
                    j += 1
            res.append(('NUM', text[i:j]))
            i = j
            continue
        if text[i:i + 3] in OP3:
            res.append(('OP', text[i:i + 3]))
            i += 3
        elif text[i:i + 2] in OP2:
            res.append(('OP', text[i:i + 2]))
            i += 2
        else:
            res.append(('OP', c))
            i += 1
    return res

RESERVED = {
    'alignas', 'alignof', 'and', 'and_eq', 'asm', 'auto', 'bitand', 'bitor', 'bool', 'break', 'case', 'catch',
    'char', 'char8_t', 'char16_t', 'char32_t', 'class', 'compl', 'concept', 'const', 'consteval', 'constexpr',
    'constinit', 'const_cast', 'continue', 'co_await', 'co_return', 'co_yield', 'decltype', 'default',
    'delete', 'do', 'double', 'dynamic_cast', 'else', 'enum', 'explicit', 'export', 'extern', 'false', 'float',
    'for', 'friend', 'goto', 'if', 'inline', 'int', 'long', 'mutable', 'namespace', 'new', 'noexcept', 'not',
    'not_eq', 'nullptr', 'operator', 'or', 'or_eq', 'private', 'protected', 'public', 'register',
    'reinterpret_cast', 'requires', 'return', 'short', 'signed', 'sizeof', 'static', 'static_assert',
    'static_cast', 'struct', 'switch', 'template', 'this', 'thread_local', 'throw', 'true', 'try', 'typedef',
    'typeid', 'typename', 'union', 'unsigned', 'using', 'virtual', 'void', 'volatile', 'wchar_t', 'while',
    'xor', 'xor_eq', 'main', 'override', 'final',
    'int8_t', 'int16_t', 'int32_t', 'int64_t', 'uint8_t', 'uint16_t', 'uint32_t', 'uint64_t', 'size_t',
    'std', 'vector', 'pair', 'array', 'chrono', 'steady_clock', 'time_point', 'duration', 'now', 'count',
    'min', 'max', 'abs', 'llabs', 'fabs', 'llround', 'log', 'exp', 'sqrt', 'pow', 'sort', 'nth_element', 'fill', 'iota',
    'rotate', 'reverse', 'move', 'swap', 'memcpy', 'memset', 'fread', 'printf', 'stdin', 'EOF',
    'first', 'second', 'size', 'empty', 'push_back', 'emplace_back', 'reserve', 'clear', 'begin', 'end',
    'data', 'back', 'pop_back', 'assign', 'resize',
    '__builtin_ctz', '__builtin_ctzll', '__builtin_popcount',
    'FILETIME', 'GetCurrentProcess', 'GetProcessTimes', 'dwHighDateTime', 'dwLowDateTime',
    'timespec', 'clock_gettime', 'CLOCK_PROCESS_CPUTIME_ID', 'tv_sec', 'tv_nsec', 'tm',
    # POSIX / C math global functions & Windows macros
    'j0', 'j1', 'jn', 'y0', 'y1', 'yn', 'IN', 'OUT', 'far', 'near',
    # Loop / idiom macro names & parameter tokens
    'F0', 'FA', 'FE', 'FD', 'FR', 'FC', 'AL', 'SZ', 'SF', 'ia_', 'ib_', 'ic_', 'nb_', 'x_',
}

CAND_PAIR_MACROS = [
    ('return', 'false'), ('return', 'true'), ('else', 'if'),
    ('static', 'int'), ('const', 'int'), ('const', 'auto'),
]

CAND_OBJ_MACROS = [
    'int', 'if', 'for', 'return', 'true', 'false', 'vector', 'min', 'max', 'bool', 'const', 'else',
    'break', 'continue', 'static', 'auto', 'size', 'push_back', 'void', 'while', 'sizeof', 'begin',
    'inline', 'end', 'sort', 'second', 'clear', 'size_t', 'memcpy', 'back', 'uint64_t', 'struct',
    'int8_t', 'constexpr', 'reserve', 'memset', 'first', '__builtin_ctz', 'chrono', 'empty',
    'nth_element', 'steady_clock', '__builtin_popcount',
]

SAFE_OPS_PD0 = {'.', '->', '(', ')', '[', ']', '+', '-', '*', '/', '%'}

def is_safe_bound(ts, var):
    pd = 0
    if not ts:
        return False
    for k, v in ts:
        if k in ('PP', 'STR', 'CHR') or v in ('{', '}'):
            return False
        if k == 'ID' and v == var:
            return False
        if v in '([':
            pd += 1
        elif v in ')]':
            if pd == 0:
                return False
            pd -= 1
        elif pd == 0:
            if k == 'OP' and v not in SAFE_OPS_PD0:
                return False
    return pd == 0

def is_safe_macro_arg(ts, forbid_or=False, forbid_decl=False):
    if not ts:
        return False
    pd = 0
    for k, v in ts:
        if k == 'PP' or v in ('{', '}'):
            return False
        if forbid_decl and k == 'ID' and v in ('int', 'll', 'db', 'bool', 'auto', 'uint64_t', 'int8_t', 'size_t'):
            return False
        if v in '([':
            pd += 1
        elif v in ')]':
            if pd == 0:
                return False
            pd -= 1
        elif pd == 0:
            if k == 'OP' and (v == ',' or (forbid_or and v == '||')):
                return False
    return pd == 0

def split_for_and(b_t, var):
    # Checks if cond starts with `var < bound && rest` at depth 0
    if len(b_t) < 5 or b_t[0] != ('ID', var) or b_t[1] != ('OP', '<'):
        return None
    pd = 0
    amp_idx = -1
    for idx in range(2, len(b_t)):
        tk, tv = b_t[idx]
        if tv in '([{':
            pd += 1
        elif tv in ')]}':
            if pd == 0:
                return None
            pd -= 1
        elif pd == 0 and tk == 'OP':
            if tv == '&&':
                amp_idx = idx
                break
            if tv in (',', '||', '?', ':'):
                return None
    if amp_idx <= 2 or amp_idx + 1 >= len(b_t):
        return None
    bnd = b_t[2:amp_idx]
    rst = b_t[amp_idx + 1:]
    if is_safe_bound(bnd, var) and is_safe_macro_arg(rst, forbid_or=True, forbid_decl=True):
        return bnd, rst
    return None

def compact_num(s):
    if '.' not in s or s[-1] in 'fFlLuU':
        return s
    try:
        val = float(s)
    except ValueError:
        return s
    cands = [s]
    if s.startswith('0.') and len(s) > 2:
        cands.append('.' + s[2:])
    if s.endswith('.0'):
        cands.append(s[:-1])
    if 'e' not in s and 'E' not in s:
        raw = s.rstrip('0')
        if '.' in raw:
            int_p, frac_p = raw.split('.')
            d_strip = (int_p + frac_p).strip('0')
            if d_strip:
                int_nz = int_p.lstrip('0')
                if int_nz:
                    exp = len(int_nz) - len(d_strip)
                else:
                    exp = -(len(frac_p) - len(frac_p.lstrip('0')) + len(d_strip))
                cands.append(f'{d_strip}e{exp}')
    best = s
    for c in cands:
        if not c or c == '.':
            continue
        try:
            if float(c) == val and len(c) < len(best):
                best = c
        except ValueError:
            pass
    return best

def need_space(t1, t2):
    k1, v1 = t1
    k2, v2 = t2
    if k1 == 'PP' or k2 == 'PP':
        return False
    if k1 in ('ID', 'NUM') and k2 in ('ID', 'NUM'):
        return True
    if v1 == '/' and (v2.startswith('/') or v2.startswith('*')):
        return True
    if v1 in ('+', '-', '<', '>', '&', '|', ':') and v2[0] == v1[0]:
        return True
    if v1 in ('+', '-', '*', '/', '%', '<', '>', '=', '!', '&', '|', '^') and v2[0] == '=':
        return True
    if v1 == '-' and v2[0] == '>':
        return True
    if k1 == 'NUM' and v2 == '.':
        return True
    if v1 == '.' and k2 == 'NUM':
        return True
    return False

def match_delims(toks):
    mb, mp, mk = {}, {}, {}
    sb, sp, sk = [], [], []
    for idx, (k, v) in enumerate(toks):
        if k == 'OP':
            if v == '{': sb.append(idx)
            elif v == '}': mb[sb.pop()] = idx
            elif v == '(': sp.append(idx)
            elif v == ')': mp[sp.pop()] = idx
            elif v == '[': sk.append(idx)
            elif v == ']': mk[sk.pop()] = idx
    assert not sb and not sp and not sk
    return mb, mp, mk

def find_stmt_end(toks, idx, mb, mp):
    n = len(toks)
    if idx >= n:
        return n - 1
    k, v = toks[idx]
    if k == 'OP' and v == '{':
        return mb[idx]
    if k == 'ID' and v in ('for', 'while', 'switch'):
        if idx + 1 < n and toks[idx + 1] == ('OP', '('):
            return find_stmt_end(toks, mp[idx + 1] + 1, mb, mp)
    if k == 'ID' and v == 'if':
        j = idx + 1
        if j < n and toks[j] == ('ID', 'constexpr'):
            j += 1
        if j < n and toks[j] == ('OP', '('):
            e1 = find_stmt_end(toks, mp[j] + 1, mb, mp)
            if e1 + 1 < n and toks[e1 + 1] == ('ID', 'else'):
                return find_stmt_end(toks, e1 + 2, mb, mp)
            return e1
    if k == 'ID' and v == 'do':
        e1 = find_stmt_end(toks, idx + 1, mb, mp)
        j = e1 + 1
        while j < n and toks[j] != ('OP', ';'):
            j = mp[j] + 1 if toks[j] == ('OP', '(') else j + 1
        return min(j, n - 1)
    dp = 0
    j = idx
    while j < n:
        tk, tv = toks[j]
        if tk == 'OP':
            if tv in '([{': dp += 1
            elif tv in ')]}':
                if dp == 0: return max(idx, j - 1)
                dp -= 1
            elif tv == ';' and dp == 0:
                return j
        j += 1
    return n - 1

def analyze_scopes(toks, mb, mp, mk):
    brace_is_struct = []
    brace_unit = []
    paren_depth = 0
    unit_id = 0
    tok_unit = [-1] * len(toks)
    is_global_nonparam = [False] * len(toks)
    in_func_params = False
    func_param_unit = -1
    unit_param_start = {}
    unit_braces = {}
    unit_root = {}

    for idx, (k, v) in enumerate(toks):
        if k == 'OP':
            if v == '{':
                in_func_params = False
                is_st = False
                for j in range(idx - 1, max(-1, idx - 8), -1):
                    tk, tv = toks[j]
                    if tk == 'OP' and tv in (';', '{', '}', '=', '(', '[', ':'):
                        break
                    if tk == 'ID' and tv in ('struct', 'class', 'union'):
                        is_st = True
                        break
                at_class_or_file = (len(brace_is_struct) == 0) or brace_is_struct[-1]
                if not is_st and at_class_or_file:
                    unit_id += 1
                    u_start = unit_param_start.get(unit_id, idx)
                    unit_root[unit_id] = (u_start, mb[idx])
                    unit_braces[unit_id] = [(u_start, mb[idx]), (idx, mb[idx])]
                    brace_unit.append(unit_id)
                elif is_st:
                    brace_unit.append(-1)
                else:
                    pu = brace_unit[-1]
                    brace_unit.append(pu)
                    if pu != -1:
                        unit_braces[pu].append((idx, mb[idx]))
                brace_is_struct.append(is_st)
                continue
            elif v == '}':
                if brace_is_struct:
                    brace_is_struct.pop()
                    brace_unit.pop()
                continue
            elif v == '(':
                at_class_or_file = (len(brace_is_struct) == 0) or brace_is_struct[-1]
                if at_class_or_file and paren_depth == 0:
                    j = mp[idx] + 1
                    if j < len(toks) and toks[j] == ('ID', 'const'):
                        j += 1
                    if j < len(toks) and toks[j] == ('OP', '{'):
                        in_func_params = True
                        func_param_unit = unit_id + 1
                        if func_param_unit not in unit_param_start:
                            unit_param_start[func_param_unit] = idx
                paren_depth += 1
            elif v == ')':
                paren_depth = max(0, paren_depth - 1)
                if paren_depth == 0:
                    in_func_params = False

        at_class_or_file = (len(brace_is_struct) == 0) or brace_is_struct[-1]
        if at_class_or_file and not in_func_params:
            is_global_nonparam[idx] = True
        if idx > 0 and toks[idx - 1][0] == 'OP' and toks[idx - 1][1] in ('.', '->', '::'):
            is_global_nonparam[idx] = True

        if in_func_params:
            tok_unit[idx] = func_param_unit
        elif not is_global_nonparam[idx]:
            tok_unit[idx] = unit_id

    unit_scopes = {}
    for u, (rs, re) in unit_root.items():
        cands = list(unit_braces[u])
        for idx in range(rs, re + 1):
            if is_global_nonparam[idx]:
                continue
            tk, tv = toks[idx]
            if tk == 'ID' and tv == 'for' and idx + 1 <= re and toks[idx + 1] == ('OP', '('):
                e = find_stmt_end(toks, idx, mb, mp)
                if e <= re:
                    cands.append((idx, e))
            elif tk == 'OP' and tv == '[':
                prev = toks[idx - 1] if idx > 0 else ('', '')
                if prev[0] == 'ID' or prev in (('OP', ')'), ('OP', ']')):
                    continue
                j = mk[idx] + 1
                if j <= re and toks[j] == ('OP', '('):
                    j = mp[j] + 1
                if j <= re and toks[j] == ('ID', 'mutable'):
                    j += 1
                if j <= re and toks[j] == ('OP', '->'):
                    j += 1
                    ad = 0
                    while j <= re:
                        ak, av = toks[j]
                        if ak == 'OP':
                            if av in '(<[': ad += 1
                            elif av in ')>]' and ad > 0: ad -= 1
                            elif ad == 0 and av in ('{', ';', '=', ')', ']'): break
                        j += 1
                if j <= re and toks[j] == ('OP', '{'):
                    cands.append((idx, mb[j]))
        cands = sorted(set(cands), key=lambda x: (x[0], -x[1]))
        stk = []
        valid = []
        for s, e in cands:
            while stk and stk[-1][1] < s:
                stk.pop()
            if stk and e > stk[-1][1]:
                continue
            stk.append((s, e))
            valid.append((s, e))
        unit_scopes[u] = valid

    return tok_unit, is_global_nonparam, unit_scopes

def tree_split_unit_colors(unit_scopes, unit_var_occ):
    tok_local_color = {}
    color_bucket_occ = Counter()
    for u, vmap in unit_var_occ.items():
        sc = unit_scopes[u]
        ch = [[] for _ in sc]
        stk = []
        for idx, (s, e) in enumerate(sc):
            while stk and sc[stk[-1]][1] < s:
                stk.pop()
            if stk:
                ch[stk[-1]].append(idx)
            stk.append(idx)

        def split_occ(node, ocs, out_list):
            if not ocs:
                return
            s, e = sc[node]
            by_c = [[] for _ in ch[node]]
            direct = False
            for p in ocs:
                placed = False
                for ci, c in enumerate(ch[node]):
                    cs, ce = sc[c]
                    if cs <= p <= ce:
                        by_c[ci].append(p)
                        placed = True
                        break
                if not placed:
                    direct = True
            if direct:
                out_list.append((s, e, ocs))
            else:
                for ci, c in enumerate(ch[node]):
                    if by_c[ci]:
                        split_occ(c, by_c[ci], out_list)

        entities = []
        for v, occ in vmap.items():
            parts = []
            split_occ(0, occ, parts)
            assert parts, f'Variable {v} outside root scope in unit {u}'
            for s, e, sub_occ in parts:
                entities.append((v, len(sub_occ), s, e, sub_occ))

        entities.sort(key=lambda x: (-x[1], x[2], x[3], x[0]))
        col_ivals = {}
        for v, freq, sv, ev, sub_occ in entities:
            chosen = None
            ci = 0
            while True:
                ivals = col_ivals.get(ci)
                if not ivals or all(ev < a or b < sv for a, b in ivals):
                    chosen = ci
                    break
                ci += 1
            col_ivals.setdefault(chosen, []).append((sv, ev))
            color_bucket_occ[chosen] += freq
            for p in sub_occ:
                tok_local_color[p] = chosen
        for ivals in col_ivals.values():
            siv = sorted(ivals)
            for ii in range(len(siv) - 1):
                assert siv[ii][1] < siv[ii + 1][0], f'Color overlap in unit {u}: {siv[ii]} vs {siv[ii+1]}'
    return tok_local_color, color_bucket_occ

def build_tagged_stream(toks, insert_after, local_only_ids):
    # Tag tokens into:
    # ('ORIG', idx) : reference to original toks[idx]
    # ('FN', mname) : function macro call name
    # ('OP', ch)    : synthetic operator '(', ',', ')'
    # ('IA',)       : insertion marker after `using db = ...;`
    stream = []
    i = 0
    n = len(toks)
    while i < n:
        if i > insert_after and i + 9 < n and toks[i] == ('ID', 'for') and toks[i + 1] == ('OP', '(') and toks[i + 2] == ('ID', 'int') and toks[i + 3][0] == 'ID' and toks[i + 4] == ('OP', '='):
            var = toks[i + 3][1]
            var_idx = i + 3
            j = i + 5
            pd = 0
            bad = False
            a_idxs = []
            while j < n:
                k, v = toks[j]
                if v in '([{':
                    pd += 1
                elif v in ')]}':
                    if pd == 0:
                        bad = True
                        break
                    pd -= 1
                elif k == 'OP' and v == ';' and pd == 0:
                    break
                a_idxs.append(j)
                j += 1
            if not bad and j + 2 < n and toks[j] == ('OP', ';'):
                j2 = j + 1
                pd2 = 0
                bad2 = False
                cond_idxs = []
                while j2 < n:
                    k, v = toks[j2]
                    if v in '([{':
                        pd2 += 1
                    elif v in ')]}':
                        if pd2 == 0:
                            bad2 = True
                            break
                        pd2 -= 1
                    elif k == 'OP' and v == ';' and pd2 == 0:
                        break
                    cond_idxs.append(j2)
                    j2 += 1
                if not bad2 and j2 + 3 < n and toks[j2] == ('OP', ';'):
                    ok_inc = (
                        (toks[j2 + 1] == ('OP', '++') and toks[j2 + 2] == ('ID', var) and toks[j2 + 3] == ('OP', ')')) or
                        (toks[j2 + 1] == ('ID', var) and toks[j2 + 2] == ('OP', '++') and toks[j2 + 3] == ('OP', ')'))
                    )
                    ok_dec = (
                        (toks[j2 + 1] == ('OP', '--') and toks[j2 + 2] == ('ID', var) and toks[j2 + 3] == ('OP', ')')) or
                        (toks[j2 + 1] == ('ID', var) and toks[j2 + 2] == ('OP', '--') and toks[j2 + 3] == ('OP', ')'))
                    )
                    a_toks = [toks[p] for p in a_idxs]
                    c_toks = [toks[p] for p in cond_idxs]
                    matched = False
                    if (ok_inc or ok_dec) and len(c_toks) >= 3 and c_toks[0] == ('ID', var) and c_toks[1][0] == 'OP' and c_toks[1][1] in ('<', '<=', '>='):
                        cmp_op = c_toks[1][1]
                        b_toks = c_toks[2:]
                        b_idxs = cond_idxs[2:]
                        if ok_dec and cmp_op == '>=' and is_safe_bound(a_toks, var) and is_safe_bound(b_toks, var):
                            stream.extend([('FN', 'FD'), ('OP', '('), ('ORIG', var_idx), ('OP', ',')] + [('ORIG', p) for p in a_idxs] + [('OP', ',')] + [('ORIG', p) for p in b_idxs] + [('OP', ')')])
                            matched = True
                        elif ok_inc and cmp_op == '<=' and is_safe_bound(a_toks, var) and is_safe_bound(b_toks, var):
                            stream.extend([('FN', 'FE'), ('OP', '('), ('ORIG', var_idx), ('OP', ',')] + [('ORIG', p) for p in a_idxs] + [('OP', ',')] + [('ORIG', p) for p in b_idxs] + [('OP', ')')])
                            matched = True
                        elif ok_inc and cmp_op == '<' and is_safe_bound(a_toks, var) and is_safe_bound(b_toks, var):
                            if a_toks == [('NUM', '0')]:
                                stream.extend([('FN', 'F0'), ('OP', '('), ('ORIG', var_idx), ('OP', ',')] + [('ORIG', p) for p in b_idxs] + [('OP', ')')])
                            else:
                                stream.extend([('FN', 'FA'), ('OP', '('), ('ORIG', var_idx), ('OP', ',')] + [('ORIG', p) for p in a_idxs] + [('OP', ',')] + [('ORIG', p) for p in b_idxs] + [('OP', ')')])
                            matched = True
                    if not matched and ok_inc and a_toks == [('NUM', '0')]:
                        fr = split_for_and(c_toks, var)
                        if fr is not None:
                            bnd_len = len(fr[0])
                            b_idxs = cond_idxs[2:2 + bnd_len]
                            r_idxs = cond_idxs[2 + bnd_len + 1:]
                            stream.extend([('FN', 'FR'), ('OP', '('), ('ORIG', var_idx), ('OP', ',')] + [('ORIG', p) for p in b_idxs] + [('OP', ',')] + [('ORIG', p) for p in r_idxs] + [('OP', ')')])
                            matched = True
                    if not matched and ok_inc and is_safe_macro_arg(a_toks, forbid_or=False, forbid_decl=True) and is_safe_macro_arg(c_toks, forbid_or=False, forbid_decl=True):
                        stream.extend([('FN', 'FC'), ('OP', '('), ('ORIG', var_idx), ('OP', ',')] + [('ORIG', p) for p in a_idxs] + [('OP', ',')] + [('ORIG', p) for p in cond_idxs] + [('OP', ')')])
                        matched = True
                    if matched:
                        i = j2 + 4
                        continue
        stream.append(('ORIG', i))
        if i == insert_after:
            stream.append(('IA',))
        i += 1

    # Idiom pass: AL(x) and SZ(x)
    out = []
    m = len(stream)
    i = 0
    while i < m:
        def orig_tok(pos):
            it = stream[pos]
            if it[0] == 'ORIG':
                return toks[it[1]]
            if it[0] == 'OP':
                return ('OP', it[1])
            if it[0] == 'FN':
                return ('ID', it[1])
            return ('', '')

        def is_after_ia(pos):
            return stream[pos][0] == 'ORIG' and stream[pos][1] > insert_after

        # AL(x): X . begin ( ) , X . end ( )
        if i + 11 <= m and is_after_ia(i) and stream[i][0] == 'ORIG':
            xt = orig_tok(i)
            prev = orig_tok(i - 1) if i > 0 else ('', '')
            if (xt[0] == 'ID' and xt[1] not in RESERVED and prev[0] != 'ID' and
                prev[1] not in ('.', '->', '::', ']', ')', '++', '--', '*', '&', '!') and
                all(stream[i + k][0] == 'ORIG' for k in range(11)) and
                [toks[stream[i + k][1]] for k in range(1, 11)] == [
                    ('OP', '.'), ('ID', 'begin'), ('OP', '('), ('OP', ')'), ('OP', ','),
                    ('ID', xt[1]), ('OP', '.'), ('ID', 'end'), ('OP', '('), ('OP', ')')
                ]):
                out.extend([('FN', 'AL'), ('OP', '('), stream[i], ('OP', ')')])
                i += 11
                continue

        # SZ(x): ( int ) X . size ( )
        if i + 8 <= m and is_after_ia(i) and all(stream[i + k][0] == 'ORIG' for k in range(8)):
            prev = orig_tok(i - 1) if i > 0 else ('', '')
            nxt = orig_tok(i + 8) if i + 8 < m else ('', '')
            if (prev[1] not in ('sizeof', 'decltype') and
                [toks[stream[i + k][1]] for k in (0, 1, 2)] == [('OP', '('), ('ID', 'int'), ('OP', ')')] and
                toks[stream[i + 3][1]][0] == 'ID' and toks[stream[i + 3][1]][1] not in RESERVED and
                [toks[stream[i + k][1]] for k in (4, 5, 6, 7)] == [('OP', '.'), ('ID', 'size'), ('OP', '('), ('OP', ')')] and
                nxt[1] not in ('.', '->', '[', '(', '++', '--')):
                out.extend([('FN', 'SZ'), ('OP', '('), stream[i + 3], ('OP', ')')])
                i += 8
                continue

        out.append(stream[i])
        i += 1

    pair_set = set(CAND_PAIR_MACROS)
    p_out = []
    pi_idx = 0
    pm = len(out)
    while pi_idx < pm:
        if pi_idx + 1 < pm and out[pi_idx][0] == 'ORIG' and out[pi_idx + 1][0] == 'ORIG':
            i1, i2 = out[pi_idx][1], out[pi_idx + 1][1]
            if i1 > insert_after:
                t1, t2 = toks[i1], toks[i2]
                if t1[0] == 'ID' and t2[0] == 'ID' and (t1[1], t2[1]) in pair_set:
                    p_out.append(('PAIR', f'{t1[1]} {t2[1]}'))
                    pi_idx += 2
                    continue
        p_out.append(out[pi_idx])
        pi_idx += 1
    return p_out

def render_stream(stream, toks, insert_after, compact_nums, g_map, tok_local_color, l_pool, active_obj, active_fn, obj_defs, fn_defs):
    out = []
    cur_len = 0
    prev = None

    def emit_tok(tok):
        nonlocal cur_len, prev
        k, nv = tok
        if prev is not None and need_space(prev, tok):
            out.append(' ')
            cur_len += 1
        out.append(nv)
        cur_len += len(nv)
        if k == 'OP' and nv in (';', '}') and cur_len >= 3800:
            out.append('\n')
            cur_len = 0
            prev = None
        else:
            prev = tok

    for item in stream:
        tag = item[0]
        if tag == 'IA':
            out.append('\n')
            for kw, mc in obj_defs:
                out.append(f'#define {mc} {kw}\n')
            for lhs, rhs in fn_defs:
                out.append(f'#define {lhs} {rhs}\n')
            cur_len = 0
            prev = None
            continue
        if tag == 'FN':
            emit_tok(('ID', active_fn[item[1]]))
        elif tag == 'OP':
            emit_tok(('OP', item[1]))
        elif tag == 'PAIR':
            ps = item[1]
            if ps in active_obj:
                emit_tok(('ID', active_obj[ps]))
            else:
                k1, k2 = ps.split(' ')
                emit_tok(('ID', active_obj.get(k1, k1)))
                emit_tok(('ID', active_obj.get(k2, k2)))
        else:
            idx = item[1]
            k, v = toks[idx]
            if k == 'PP':
                if out and not out[-1].endswith('\n'):
                    out.append('\n')
                out.append(v + '\n')
                cur_len = 0
                prev = None
                continue
            nv = v
            if k == 'NUM':
                nv = compact_nums[idx]
            elif k == 'ID':
                if idx > insert_after and v in active_obj:
                    nv = active_obj[v]
                elif v in g_map:
                    nv = g_map[v]
                elif idx in tok_local_color:
                    nv = l_pool[tok_local_color[idx]]
            emit_tok((k, nv))
    return ''.join(out)

def build_minified(src, use_loops=True):
    assert use_loops
    toks = lex(src)
    assert not any(t == ('ID', 'goto') for t in toks), 'goto not supported by interval coloring'
    mb, mp, mk = match_delims(toks)
    tok_unit, is_global_nonparam, unit_scopes = analyze_scopes(toks, mb, mp, mk)

    insert_after = -1
    for idx in range(len(toks) - 3):
        if toks[idx] == ('ID', 'using') and toks[idx + 1] == ('ID', 'db') and toks[idx + 2] == ('OP', '='):
            insert_after = idx + 4
            break
    assert insert_after > 0

    global_ids = {v for idx, (k, v) in enumerate(toks) if k == 'ID' and is_global_nonparam[idx] and v not in RESERVED}
    all_ids = {v for k, v in toks if k == 'ID' and v not in RESERVED}
    local_only_ids = all_ids - global_ids
    assert not (global_ids & local_only_ids)

    unit_var_occ = {}
    for idx, (k, v) in enumerate(toks):
        if k == 'ID' and v in local_only_ids:
            u = tok_unit[idx]
            assert u in unit_scopes, f'Missing unit {u} for local var {v}'
            unit_var_occ.setdefault(u, {}).setdefault(v, []).append(idx)

    tok_local_color, color_bucket_occ = tree_split_unit_colors(unit_scopes, unit_var_occ)
    compact_nums = [compact_num(v) if k == 'NUM' else v for k, v in toks]

    stream = build_tagged_stream(toks, insert_after, local_only_ids)

    # Exact post-loop/post-idiom frequencies
    obj_occ = Counter()
    pair_occ = Counter()
    fn_occ = Counter()
    g_occ = Counter()
    for item in stream:
        if item[0] == 'FN':
            fn_occ[item[1]] += 1
        elif item[0] == 'PAIR':
            pair_occ[item[1]] += 1
        elif item[0] == 'ORIG':
            idx = item[1]
            k, v = toks[idx]
            if k == 'ID':
                if idx > insert_after and v in CAND_OBJ_MACROS:
                    obj_occ[v] += 1
                if v in global_ids:
                    g_occ[v] += 1

    # Filter macros that save bytes (or save bytes at 1-char, like 'if')
    cand_items = []
    cand_items.append(('OBJ', 'int', obj_occ['int']))
    cand_items.append(('OBJ', 'if', obj_occ['if']))
    for kw in CAND_OBJ_MACROS:
        if kw in ('int', 'if'):
            continue
        occ = obj_occ[kw]
        if occ * (len(kw) - 2) > len(f'#define XX {kw}\n') + 2:
            cand_items.append(('OBJ', kw, occ))
    for k1, k2 in CAND_PAIR_MACROS:
        ps = f'{k1} {k2}'
        occ = pair_occ[ps]
        if occ >= 14:
            cand_items.append(('OBJ', ps, occ))
    for fn_name in ('F0', 'FA', 'FE', 'FD', 'FR', 'FC', 'AL', 'SZ'):
        if fn_occ[fn_name] > 0:
            cand_items.append(('FN', fn_name, fn_occ[fn_name]))

    # Pin 'int' first, sort remaining candidates by emission frequency descending
    head = [cand_items[0]]
    tail = sorted(cand_items[1:], key=lambda x: (-x[2], x[1]))
    sorted_cands = head + tail

    chars1 = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    chars2_lo = 'abcdefghijklmnopqrstuvwxyz'
    chars2_up = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'
    chars2_tail = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'
    pool1_all = [c for c in chars1 if c not in RESERVED]
    assert len(pool1_all) == 52
    pool_mc2 = [a + b for a in chars2_up for b in chars2_up if (a + b) not in RESERVED]
    pool2 = [a + b for a in chars2_lo for b in chars2_tail if (a + b) not in RESERVED]

    glob_sorted = sorted(global_ids, key=lambda x: (-g_occ[x], x))
    g_occs = [g_occ[g] for g in glob_sorted]
    max_col = max(color_bucket_occ.keys()) + 1 if color_bucket_occ else 0
    l_occs = [color_bucket_occ[c] for c in range(max_col)]

    g_pref = [0]
    for v in g_occs: g_pref.append(g_pref[-1] + v)
    l_pref = [0]
    for v in l_occs: l_pref.append(l_pref[-1] + v)
    g_total_tok = g_pref[-1]
    l_total_tok = l_pref[-1]

    # Pre-sweep (K_M, K_G) analytically
    scores = []
    max_km = min(len(pool1_all), len(sorted_cands))
    for K_M in range(1, max_km + 1):
        # Which macros get 1-char vs 2-char vs dropped ('if' dropped if outside K_M)
        mc_cost = 0
        m1_items = sorted_cands[:K_M]
        m2_items = [x for x in sorted_cands[K_M:] if not (x[0] == 'OBJ' and x[1] == 'if')]
        # Object macro cost at 1-char / 2-char
        for is_k, nm, occ in m1_items:
            if is_k == 'OBJ':
                mc_cost += len(f'#define X {nm}\n') + occ * 1
            else:
                mc_cost += occ * 1  # call name len 1
        for is_k, nm, occ in m2_items:
            if is_k == 'OBJ':
                mc_cost += len(f'#define XX {nm}\n') + occ * 2
            else:
                mc_cost += occ * 2
        if not any(x[0] == 'OBJ' and x[1] == 'if' for x in m1_items):
            mc_cost += obj_occ['if'] * 2  # raw 'if'
        # Check FN macro body overhead (AL's begin/end, int_mc fixed len 1)
        fn_set = {x[1] for x in m1_items + m2_items if x[0] == 'FN'}
        if 'AL' in fn_set:
            beg_l = 2 if any(x[0] == 'OBJ' and x[1] == 'begin' for x in m1_items + m2_items) else 5
            end_l = 2 if any(x[0] == 'OBJ' and x[1] == 'end' for x in m1_items + m2_items) else 3
            mc_cost += beg_l + end_l

        rem1 = len(pool1_all) - K_M
        for K_G in range(0, min(rem1, len(glob_sorted)) + 1):
            K_L = rem1 - K_G
            g_bytes = g_pref[K_G] + 2 * (g_total_tok - g_pref[K_G])
            kl_c = min(K_L, len(l_occs))
            l_bytes = l_pref[kl_c] + 2 * (l_total_tok - l_pref[kl_c])
            scores.append((mc_cost + g_bytes + l_bytes, K_M, K_G))

    scores.sort()

    def materialize(K_M, K_G):
        m1_pool = pool1_all[:K_M]
        active_obj = {}
        active_fn = {}
        used_mc2 = set()
        m1_items = sorted_cands[:K_M]
        m2_items = [x for x in sorted_cands[K_M:] if not (x[0] == 'OBJ' and x[1] == 'if')]
        for i, (kind, nm, _) in enumerate(m1_items):
            mc = m1_pool[i]
            if kind == 'OBJ':
                active_obj[nm] = mc
            else:
                active_fn[nm] = mc
        mc2_idx = 0
        for kind, nm, _ in m2_items:
            while pool_mc2[mc2_idx] in used_mc2:
                mc2_idx += 1
            mc = pool_mc2[mc2_idx]
            mc2_idx += 1
            used_mc2.add(mc)
            if kind == 'OBJ':
                active_obj[nm] = mc
            else:
                active_fn[nm] = mc

        int_mc = active_obj['int']
        beg_mc = active_obj.get('begin', 'begin')
        end_mc = active_obj.get('end', 'end')

        obj_defs = [(nm, active_obj[nm]) for kind, nm, _ in (m1_items + m2_items) if kind == 'OBJ']
        fn_tpls = {
            'F0': (f'{active_fn["F0"]}(ia_,nb_)', f'for({int_mc} ia_=0;ia_<(nb_);++ia_)') if 'F0' in active_fn else None,
            'FA': (f'{active_fn["FA"]}(ia_,ib_,ic_)', f'for({int_mc} ia_=(ib_);ia_<(ic_);++ia_)') if 'FA' in active_fn else None,
            'FE': (f'{active_fn["FE"]}(ia_,ib_,ic_)', f'for({int_mc} ia_=(ib_);ia_<=(ic_);++ia_)') if 'FE' in active_fn else None,
            'FD': (f'{active_fn["FD"]}(ia_,ib_,ic_)', f'for({int_mc} ia_=(ib_);ia_>=(ic_);--ia_)') if 'FD' in active_fn else None,
            'FR': (f'{active_fn["FR"]}(ia_,nb_,ic_)', f'for({int_mc} ia_=0;ia_<(nb_)&&(ic_);++ia_)') if 'FR' in active_fn else None,
            'FC': (f'{active_fn["FC"]}(ia_,ib_,ic_)', f'for({int_mc} ia_=(ib_);(ic_);++ia_)') if 'FC' in active_fn else None,
            'AL': (f'{active_fn["AL"]}(x_)', f'(x_).{beg_mc}(),(x_).{end_mc}()') if 'AL' in active_fn else None,
            'SZ': (f'{active_fn["SZ"]}(x_)', f'(({int_mc})(x_).size())') if 'SZ' in active_fn else None,
        }
        fn_defs = [fn_tpls[k] for k in ('F0', 'FA', 'FE', 'FD', 'FR', 'FC', 'AL', 'SZ') if fn_tpls[k] is not None]

        rem1 = pool1_all[K_M:]
        g_pool = rem1[:K_G] + pool2
        g_map = {name: g_pool[i] for i, name in enumerate(glob_sorted)}
        g_assigned = set(g_map.values())
        l_pool = rem1[K_G:] + [x for x in pool2 if x not in g_assigned]

        s = render_stream(stream, toks, insert_after, compact_nums, g_map, tok_local_color, l_pool, active_obj, active_fn, obj_defs, fn_defs)
        return s, active_obj, active_fn, obj_defs, fn_defs

    best_res = None
    best_tuple = None
    for _, km, kg in scores[:12]:
        s, a_obj, a_fn, o_defs, f_defs = materialize(km, kg)
        if best_res is None or len(s) < len(best_res):
            best_res = s
            best_tuple = (km, kg, a_obj, a_fn, o_defs, f_defs)

    km, kg, a_obj, a_fn, o_defs, f_defs = best_tuple
    return best_res, (km, kg), len(global_ids), len(local_only_ids), (a_obj, a_fn, o_defs, f_defs)

def verify_cpp(text, a_obj, o_defs, f_defs):
    in_line = in_block = False
    dq = sq = esc = False
    stk = []
    pairs = {')': '(', ']': '[', '}': '{'}
    line = 1; col = 0
    for idx, ch in enumerate(text):
        nxt = text[idx + 1] if idx + 1 < len(text) else ''
        if ch == '\n':
            line += 1; col = 0
            in_line = False; esc = False
            continue
        col += 1
        if in_line:
            continue
        if in_block:
            if ch == '*' and nxt == '/':
                in_block = False
            continue
        if dq:
            if esc: esc = False
            elif ch == '\\': esc = True
            elif ch == '"': dq = False
            continue
        if sq:
            if esc: esc = False
            elif ch == '\\': esc = True
            elif ch == "'": sq = False
            continue
        if ch == '/' and nxt == '/':
            in_line = True; continue
        if ch == '/' and nxt == '*':
            in_block = True; continue
        if ch == '"':
            dq = True; continue
        if ch == "'":
            sq = True; continue
        if ch in '([{':
            stk.append((ch, line, col))
        elif ch in ')]}':
            assert stk and stk[-1][0] == pairs[ch], f'Unmatched {ch} at {line}:{col}'
            stk.pop()
    assert not dq and not sq and not in_block and not stk, f'Unclosed construct: dq={dq} sq={sq} blk={in_block} stk={stk}'

    if_d = 0
    for ln in text.splitlines():
        st = ln.strip()
        if st.startswith('#if'): if_d += 1
        elif st.startswith('#endif'):
            if_d -= 1
            assert if_d >= 0
    assert if_d == 0

    rtoks = lex(text)
    seen_defs = {}
    for k, v in rtoks:
        if k == 'PP' and v.startswith('#define ') and not v.startswith('#define NOMINMAX') and not v.startswith('#define WIN32_LEAN_AND_MEAN'):
            body = v[8:].strip()
            sp = body.find(' ')
            lhs, rhs = body[:sp], body[sp + 1:]
            name = lhs.split('(')[0]
            seen_defs[name] = (lhs, rhs)
    for _, mc in o_defs:
        assert mc in seen_defs, f'Missing obj macro {mc}'
    for lhs, _ in f_defs:
        assert lhs.split('(')[0] in seen_defs, f'Missing fn macro {lhs}'
    for req in ['llround', 'pow', 'GetProcessTimes', 'clock_gettime', 'CLOCK_PROCESS_CPUTIME_ID', 'tv_sec', 'tv_nsec', 'main']:
        assert any(t == ('ID', req) for t in rtoks), f'Missing required ID {req}'
    assert any(t[0] == 'PP' and '<cstdlib>' in t[1] for t in rtoks), 'Missing #include <cstdlib>'
    return len(rtoks), len(seen_defs)

if __name__ == '__main__':
    src = open(CLEAN_REF, encoding='utf-8').read()
    out_s, (km, kg), ng, nl, (a_obj, a_fn, o_defs, f_defs) = build_minified(src, use_loops=True)
    utf8_len = len(out_s.encode('utf-8'))
    char_len = len(out_s)
    print(f'Emitted size: {char_len} chars, {utf8_len} UTF-8 bytes (limit 65535), Best (K_M={km}, K_G={kg}), Macros: {len(o_defs)}+{len(f_defs)}')
    assert utf8_len <= 65535 and char_len <= 65535, f'Too large: {char_len}'
    ntoks, ndefs = verify_cpp(out_s, a_obj, o_defs, f_defs)
    open(OUT_CPP, 'w', encoding='utf-8', newline='\n').write(out_s)
    print(f'Wrote {OUT_CPP}')
    print(f'Globals: {ng}, Locals: {nl}, Re-lexed tokens: {ntoks}, Macros: {ndefs}')
