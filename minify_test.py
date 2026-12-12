from collections import Counter

src = open(r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch\clean_ref.cpp', encoding='utf-8').read()

OP3 = {'>>=', '<<=', '->*', '...'}
OP2 = {'<=', '>=', '==', '!=', '&&', '||', '++', '--', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=','<<', '>>', '::', '->', '.*'}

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
                if text[j] == '\\' and j + 1 < n and text[j+1] == '\n': j += 2
                else: j += 1
            res.append(('PP', text[i:j]))
            i = j
            continue
        if c == '/' and i + 1 < n and text[i+1] == '/':
            j = text.find('\n', i)
            i = n if j == -1 else j + 1
            continue
        if c == '/' and i + 1 < n and text[i+1] == '*':
            j = text.find('*/', i + 2)
            i = (j + 2) if j != -1 else n
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == '\\': j += 2
                elif text[j] == '"': j += 1; break
                else: j += 1
            res.append(('STR', text[i:j]))
            i = j
            continue
        if c == "'":
            j = i + 1
            while j < n:
                if text[j] == '\\': j += 2
                elif text[j] == "'": j += 1; break
                else: j += 1
            res.append(('CHR', text[i:j]))
            i = j
            continue
        if c.isalpha() or c == '_':
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] == '_'): j += 1
            res.append(('ID', text[i:j]))
            i = j
            continue
        if c.isdigit() or (c == '.' and i + 1 < n and text[i+1].isdigit()):
            j = i
            while j < n and (text[j].isalnum() or text[j] in '._'):
                if text[j] in 'eE' and j + 1 < n and text[j+1] in '+-': j += 2
                else: j += 1
            res.append(('NUM', text[i:j]))
            i = j
            continue
        if text[i:i+3] in OP3:
            res.append(('OP', text[i:i+3])); i += 3
        elif text[i:i+2] in OP2:
            res.append(('OP', text[i:i+2])); i += 2
        else:
            res.append(('OP', c)); i += 1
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
    'min','max','abs','llabs','fabs','log','exp','sqrt','pow','sort','nth_element','fill','iota',
    'rotate','reverse','move','swap','memcpy','memset','fread','printf','stdin','EOF',
    'first','second','size','empty','push_back','emplace_back','reserve','clear','begin','end',
    'data','back','pop_back','assign','resize',
    '__builtin_ctz','__builtin_ctzll','__builtin_popcount',
    'FILETIME','GetCurrentProcess','GetProcessTimes','dwHighDateTime','dwLowDateTime',
    'timespec','clock_gettime','CLOCK_PROCESS_CPUTIME_ID','tv_sec','tv_nsec',
    'll','db',
}

MACROS_LIST = [
    ('return', 'V'),
    ('continue', 'CN'),
    ('break', 'BK'),
    ('false', 'X'),
    ('true', 'Y'),
    ('else', 'ES'),
    ('while', 'WH'),
    ('for', 'H'),
    ('const', 'CS'),
    ('static', 'ST'),
    ('inline', 'IL'),
    ('constexpr', 'X_'),
    ('int', 'J'),
    ('bool', 'B_'),
    ('void', 'D_'),
    ('auto', 'A_'),
    ('struct', 'T_'),
    ('vector', 'Z'),
    ('push_back', 'P_'),
    ('memcpy', 'MC'),
    ('memset', 'MS'),
    ('min', 'm_'),
    ('max', 'M_'),
    ('sizeof', 'SZ'),
    ('size', 'Zs'),
    ('first', 'Zf'),
    ('second', 'Z2'),
    ('clear', 'Zc'),
    ('begin', 'Zb'),
    ('end', 'Ze'),
    ('reserve', 'Zr'),
    ('back', 'Z9'),
    ('pop_back', 'Z8'),
    ('empty', 'Z7'),
    ('uint64_t', 'U_'),
    ('int8_t', 'I8'),
    ('uint8_t', 'U8'),
    ('uint16_t', 'U6'),
    ('int16_t', 'I6'),
    ('size_t', 'Zt'),
    ('chrono', 'CH'),
    ('steady_clock', 'SC'),
    ('__builtin_ctz', 'Z_'),
    ('__builtin_ctzll', 'ZL'),
    ('__builtin_popcount', 'PC'),
    ('nth_element', 'NE'),
]

toks = lex(src)
existing = {v for k, v in toks if k == 'ID'}
id_counts = Counter(v for k, v in toks if k == 'ID')

macro_vals = {mc for _, mc in MACROS_LIST}
assert not (macro_vals & existing), f"Collision with existing: {macro_vals & existing}"
assert not (macro_vals & RESERVED), f"Collision with reserved: {macro_vals & RESERVED}"

forbidden = RESERVED | existing | macro_vals
chars1 = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
chars2 = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789'

pool_1 = [c for c in chars1 if c not in forbidden]
pool_2 = [a + b for a in chars1 for b in chars2 if (a + b) not in forbidden]
pool_names = pool_1 + pool_2

to_rename = [name for name, _ in id_counts.most_common() if len(name) >= 3 and name not in RESERVED]
rename_map = {name: pool_names[idx] for idx, name in enumerate(to_rename)}

def need_space(t1, t2):
    k1, v1 = t1
    k2, v2 = t2
    if k1 == 'PP' or k2 == 'PP': return False
    if k1 in ('ID', 'NUM') and k2 in ('ID', 'NUM'): return True
    if v1 == '/' and (v2.startswith('/') or v2.startswith('*')): return True
    if v1 in ('+', '-', '<', '>', '&', '|', ':') and v2[0] == v1[0]: return True
    if v1 in ('+', '-', '*', '/', '%', '<', '>', '=', '!', '&', '|', '^') and v2[0] == '=': return True
    if v1 == '-' and v2[0] == '>': return True
    if k1 == 'NUM' and v2 == '.': return True
    if v1 == '.' and k2 == 'NUM': return True
    return False

def emit(tokens, rmap, macros=None):
    out = []
    cur_line_len = 0
    insert_after = -1
    for idx in range(len(tokens) - 3):
        if tokens[idx] == ('ID', 'using') and tokens[idx+1] == ('ID', 'db') and tokens[idx+2] == ('OP', '='):
            insert_after = idx + 4 # ';' after double;
            break
    prev = None
    for idx, (k, v) in enumerate(tokens):
        nv = v
        if k == 'ID':
            if macros and v in macros and idx > insert_after:
                nv = macros[v]
            elif v in rmap:
                nv = rmap[v]
        tok = (k, nv)
        if k == 'PP':
            if out and not out[-1].endswith('\n'): out.append('\n')
            out.append(nv + '\n')
            cur_line_len = 0; prev = None; continue
        if prev is not None and need_space(prev, tok):
            out.append(' '); cur_line_len += 1
        out.append(nv); cur_line_len += len(nv)
        if idx == insert_after and macros:
            out.append('\n')
            for kw, mc in macros.items():
                out.append(f'#define {mc} {kw}\n')
            cur_line_len = 0; prev = None; continue
        if k == 'OP' and nv in (';', '}') and cur_line_len >= 200:
            out.append('\n'); cur_line_len = 0; prev = None
        else:
            prev = tok
    return ''.join(out)

macros_dict = dict(MACROS_LIST)
res = emit(toks, rename_map, macros_dict)
print("Pool 1-char used:", len(pool_1), "Total renamed:", len(rename_map))
print("With macros bytes:", len(res), "lines:", res.count('\n') + 1)
