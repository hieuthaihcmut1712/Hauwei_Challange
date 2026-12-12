from collections import Counter

src = open(r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch\clean_ref.cpp', encoding='utf-8').read()

OP3 = {'>>=', '<<=', '->*', '...'}
OP2 = {'<=', '>=', '==', '!=', '&&', '||', '++', '--', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<', '>>', '::', '->', '.*'}

def lex(text):
    res = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in ' \t\r\n': i += 1; continue
        if c == '#':
            j = i
            while j < n and text[j] != '\n':
                if text[j] == '\\' and j + 1 < n and text[j+1] == '\n': j += 2
                else: j += 1
            res.append(('PP', text[i:j])); i = j; continue
        if c == '/' and i + 1 < n and text[i+1] == '/':
            j = text.find('\n', i); i = n if j == -1 else j + 1; continue
        if c == '/' and i + 1 < n and text[i+1] == '*':
            j = text.find('*/', i + 2); i = (j + 2) if j != -1 else n; continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == '\\': j += 2
                elif text[j] == '"': j += 1; break
                else: j += 1
            res.append(('STR', text[i:j])); i = j; continue
        if c == "'":
            j = i + 1
            while j < n:
                if text[j] == '\\': j += 2
                elif text[j] == "'": j += 1; break
                else: j += 1
            res.append(('CHR', text[i:j])); i = j; continue
        if c.isalpha() or c == '_':
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == '_'): j += 1
            res.append(('ID', text[i:j])); i = j; continue
        if c.isdigit() or (c == '.' and i + 1 < n and text[i+1].isdigit()):
            j = i
            while j < n and (text[j].isalnum() or text[j] in '._'):
                if text[j] in 'eE' and j + 1 < n and text[j+1] in '+-': j += 2
                else: j += 1
            res.append(('NUM', text[i:j])); i = j; continue
        if text[i:i+3] in OP3: res.append(('OP', text[i:i+3])); i += 3
        elif text[i:i+2] in OP2: res.append(('OP', text[i:i+2])); i += 2
        else: res.append(('OP', c)); i += 1
    return res

RESERVED = {
    'alignas','alignof','and','and_eq','asm','auto','bitand','bitor','bool','break','case','catch',
    'char','char8_t','char16_t','char32_t','class','compl','concept','const','consteval','constexpr',
    'constinit','const_cast','continue','co_await','co_return','co_yield','decltype','default',
    'delete','do','double','dynamic_cast','else','enum','explicit','export','extern','false','float',
    'for','friend','goto','if','inline','int','long','mutable','namespace','new','noexcept','not',
    'not_eq','nullptr','operator','or','or_eq','private','protected','public','register',
    'reinterpret_cast','requires','return','short','signed','sizeof','static','static_assert',
    'static_cast','struct','switch','template','this','thread_local','throw','true','try','typedef',
    'typeid','typename','union','unsigned','using','virtual','void','volatile','wchar_t','while',
    'xor','xor_eq','main',
    'int8_t','int16_t','int32_t','int64_t','uint8_t','uint16_t','uint32_t','uint64_t','size_t',
    'std','vector','pair','array','chrono','steady_clock','time_point','duration','now','count',
    'min','max','abs','llabs','fabs','llround','log','exp','sqrt','pow','sort','nth_element','fill','iota',
    'rotate','reverse','move','swap','memcpy','memset','fread','printf','stdin','EOF',
    'first','second','size','empty','push_back','emplace_back','reserve','clear','begin','end',
    'data','back','pop_back','assign','resize',
    '__builtin_ctz','__builtin_ctzll','__builtin_popcount',
    'FILETIME','GetCurrentProcess','GetProcessTimes','dwHighDateTime','dwLowDateTime',
    'timespec','clock_gettime','CLOCK_PROCESS_CPUTIME_ID','tv_sec','tv_nsec',
}

MACROS_LIST = [
    ('int', 'J'), ('if', 'I'), ('for', 'H'), ('return', 'V'), ('true', 'Y'), ('false', 'X'), ('vector', 'Z'),
    ('continue', 'CN'), ('break', 'BK'), ('else', 'ES'), ('while', 'WH'), ('const', 'CS'),
    ('static', 'ST'), ('inline', 'IL'), ('constexpr', 'X_'), ('bool', 'B_'), ('void', 'D_'),
    ('auto', 'A_'), ('struct', 'T_'), ('push_back', 'PB'), ('memcpy', 'MC'), ('memset', 'MS'),
    ('min', 'm_'), ('max', 'M_'), ('sizeof', 'SZ'), ('size', 'Zs'), ('first', 'Zf'),
    ('begin', 'Zb'), ('reserve', 'Zr'), ('int8_t', 'I8'), ('uint64_t', 'U_'),
    ('size_t', 'Zt'), ('chrono', 'CH'), ('steady_clock', 'SC'),
    ('__builtin_ctz', 'Z_'), ('__builtin_popcount', 'PC'), ('nth_element', 'NE'),
]

toks = lex(src)
macro_vals = {mc for _, mc in MACROS_LIST}

depth = 0
in_struct = False
struct_depth = -1
paren_depth = 0
unit_id = 0
tok_unit = [-1] * len(toks)
is_global_nonparam = [False] * len(toks)

for idx, (k, v) in enumerate(toks):
    if k == 'OP':
        if v == '{':
            if depth == 0:
                is_st = any(toks[j] == ('ID', 'struct') for j in range(max(0, idx-5), idx))
                if is_st:
                    in_struct = True; struct_depth = 1
                else:
                    unit_id += 1
            elif in_struct and depth == struct_depth:
                unit_id += 1
            depth += 1
        elif v == '}':
            depth -= 1
            if in_struct and depth == 0:
                in_struct = False; struct_depth = -1
        elif v == '(':
            paren_depth += 1
        elif v == ')':
            paren_depth = max(0, paren_depth - 1)

    in_sig_paren = ((depth == 0) or (in_struct and depth == struct_depth)) and paren_depth > 0
    if (depth == 0 or (in_struct and depth == struct_depth)) and not in_sig_paren:
        is_global_nonparam[idx] = True
    if idx > 0 and toks[idx-1][0] == 'OP' and toks[idx-1][1] in ('.', '->', '::'):
        is_global_nonparam[idx] = True
    # Note: constructor initializers like `RNG(...)` at depth 1 inside struct are calls/init, not function params,
    # Wait: `RNG(uint64_t seed = ...)` is a constructor param! While `RNG rng(20260408ULL);` at depth 0 has `NUM` inside `()`.
    # What about `explicit RNG(...)`? `seed` is local to `RNG::RNG`!
    if in_sig_paren:
        # Associate with the upcoming unit (unit_id + 1)
        tok_unit[idx] = unit_id + 1
    elif not is_global_nonparam[idx]:
        tok_unit[idx] = unit_id

# Note: check if any token inside `in_sig_paren` belongs to a forward declaration ending with `;` (not `{`)
# e.g. `bool ruin_recreate(State& st, db gam_ins, db tl);` -> `st, gam_ins, tl` are already handled cleanly if we keep fwd decl param names unused or just remove fwd decl?
# Wait: `ruin_recreate` IS defined later, and inside `ruin_recreate` fwd decl at L1822 it's `(State& st, db gam_ins, db tl);` which has NO body!
# If a fwd decl has parameter names, those parameter names don't even matter, UNLESS `unit_id + 1` in L1822 assigns to `local_search` (L1824)!
# Good catch!! Fix: only assign `tok_unit` in `in_sig_paren` when the upcoming `)` is followed by `const? {`, otherwise mark `is_global_nonparam` or ignore!
# Actually even simpler: scan ahead from `(` to matching `)` and check if `{` follows (after optional `const`)!
# Let's re-compute cleanly:
depth = 0; in_struct = False; struct_depth = -1; paren_depth = 0; unit_id = 0
tok_unit = [-1] * len(toks)
is_global_nonparam = [False] * len(toks)
in_func_params = False
func_param_unit = -1

for idx, (k, v) in enumerate(toks):
    if k == 'OP':
        if v == '{':
            in_func_params = False
            if depth == 0:
                is_st = any(toks[j] == ('ID', 'struct') for j in range(max(0, idx-5), idx))
                if is_st: in_struct = True; struct_depth = 1
                else: unit_id += 1
            elif in_struct and depth == struct_depth:
                unit_id += 1
            depth += 1
        elif v == '}':
            depth -= 1
            if in_struct and depth == 0: in_struct = False; struct_depth = -1
        elif v == '(':
            if ((depth == 0) or (in_struct and depth == struct_depth)) and paren_depth == 0:
                # Look ahead to matching ')'
                pd = 1; j = idx + 1
                while j < len(toks) and pd > 0:
                    if toks[j] == ('OP', '('): pd += 1
                    elif toks[j] == ('OP', ')'): pd -= 1
                    j += 1
                if j < len(toks) and toks[j] == ('ID', 'const'): j += 1
                if j < len(toks) and toks[j] == ('OP', '{'):
                    in_func_params = True
                    func_param_unit = unit_id + 1
            paren_depth += 1
        elif v == ')':
            paren_depth = max(0, paren_depth - 1)
            if paren_depth == 0: in_func_params = False
    if ((depth == 0 or (in_struct and depth == struct_depth)) and not in_func_params):
        is_global_nonparam[idx] = True
    if idx > 0 and toks[idx-1][0] == 'OP' and toks[idx-1][1] in ('.', '->', '::'):
        is_global_nonparam[idx] = True
    if in_func_params:
        tok_unit[idx] = func_param_unit
    elif not is_global_nonparam[idx]:
        tok_unit[idx] = unit_id

global_ids = {v for idx, (k, v) in enumerate(toks) if k == 'ID' and is_global_nonparam[idx] and v not in RESERVED}
all_ids = {v for k, v in toks if k == 'ID' and v not in RESERVED}
local_only_ids = all_ids - global_ids
print("Global IDs:", len(global_ids), "Purely local IDs:", len(local_only_ids))

id_counts = Counter(v for k, v in toks if k == 'ID')
chars1 = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
chars2 = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'
forbidden = RESERVED | macro_vals
pool1 = [c for c in chars1 if c not in forbidden]
pool2 = [a + b for a in chars1 for b in chars2 if (a + b) not in forbidden]
glob_sorted = sorted(global_ids, key=lambda x: -id_counts[x])

def need_space(t1, t2):
    k1, v1 = t1; k2, v2 = t2
    if k1 == 'PP' or k2 == 'PP': return False
    if k1 in ('ID', 'NUM') and k2 in ('ID', 'NUM'): return True
    if v1 == '/' and (v2.startswith('/') or v2.startswith('*')): return True
    if v1 in ('+', '-', '<', '>', '&', '|', ':') and v2[0] == v1[0]: return True
    if v1 in ('+', '-', '*', '/', '%', '<', '>', '=', '!', '&', '|', '^') and v2[0] == '=': return True
    if v1 == '-' and v2[0] == '>': return True
    if k1 == 'NUM' and v2 == '.': return True
    if v1 == '.' and k2 == 'NUM': return True
    return False

macros = dict(MACROS_LIST)
insert_after = -1
for idx in range(len(toks) - 3):
    if toks[idx] == ('ID', 'using') and toks[idx+1] == ('ID', 'db') and toks[idx+2] == ('OP', '='):
        insert_after = idx + 4
        break

best_len = 10**9
best_kg = -1
for K_G in range(15, 42):
    g_pool = pool1[:K_G] + pool2
    g_map = {name: g_pool[i] for i, name in enumerate(glob_sorted)}
    g_assigned = set(g_map.values())
    l_pool = [c for c in pool1[K_G:] if c not in g_assigned] + [x for x in pool2 if x not in g_assigned]
    ulc = {}
    for idx, (k, v) in enumerate(toks):
        if k == 'ID' and v in local_only_ids:
            ulc.setdefault(tok_unit[idx], Counter())[v] += 1
    ul_map = {u: {name: l_pool[i] for i, (name, _) in enumerate(cnts.most_common())} for u, cnts in ulc.items()}
    out = []; cur_len = 0; prev = None
    for idx, (k, v) in enumerate(toks):
        nv = v
        if k == 'ID':
            if v in macros and idx > insert_after: nv = macros[v]
            elif v in g_map: nv = g_map[v]
            elif v in local_only_ids: nv = ul_map[tok_unit[idx]][v]
        tok = (k, nv)
        if k == 'PP':
            if out and not out[-1].endswith('\n'): out.append('\n')
            out.append(nv + '\n'); cur_len = 0; prev = None; continue
        if prev is not None and need_space(prev, tok): out.append(' '); cur_len += 1
        out.append(nv); cur_len += len(nv)
        if idx == insert_after:
            out.append('\n')
            for kw, mc in macros.items(): out.append(f'#define {mc} {kw}\n')
            cur_len = 0; prev = None; continue
        if k == 'OP' and nv in (';', '}') and cur_len >= 1200: out.append('\n'); cur_len = 0; prev = None
        else: prev = tok
    res = ''.join(out)
    if len(res) < best_len:
        best_len = len(res); best_kg = K_G
print(f"Best K_G={best_kg}: {best_len} bytes")
