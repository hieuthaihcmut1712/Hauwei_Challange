from collections import Counter

code = open(r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch\minify_test4.py', encoding='utf-8').read().split('best_len = ')[0]
ns = {}
exec(code, ns)
toks = ns['toks']; pool1 = ns['pool1']; pool2 = ns['pool2']; glob_sorted = ns['glob_sorted']
local_only_ids = ns['local_only_ids']; tok_unit = ns['tok_unit']; macros = ns['macros']
insert_after = ns['insert_after']; need_space = ns['need_space']

for K_G in [0, 4, 8, 12, 16, 20, 24, 28, 32, 36]:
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
        if k == 'OP' and nv in (';', '}') and cur_len >= 4000:
            out.append('\n'); cur_len = 0; prev = None
        else:
            prev = tok
    s = ''.join(out)
    print(f'K_G={K_G:2d}: {len(s)} bytes (1-char locals={len(pool1)-K_G})')
