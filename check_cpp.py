s = open(r'C:\Users\hieua\icpc2026_a_solution.cpp', encoding='utf-8').read()
lines = s.splitlines()
print('Lines:', len(lines), 'Bytes:', len(s))
stk = []
mp = {')': '(', '}': '{', ']': '['}
in_str = in_chr = in_lc = in_bc = False
i, n = 0, len(s)
while i < n:
    c = s[i]
    nx = s[i + 1] if i + 1 < n else ''
    if in_lc:
        if c == '\n':
            in_lc = False
    elif in_bc:
        if c == '*' and nx == '/':
            in_bc = False
            i += 1
    elif in_str:
        if c == '\\':
            i += 1
        elif c == '"':
            in_str = False
    elif in_chr:
        if c == '\\':
            i += 1
        elif c == "'":
            in_chr = False
    else:
        if c == '/' and nx == '/':
            in_lc = True
            i += 1
        elif c == '/' and nx == '*':
            in_bc = True
            i += 1
        elif c == '"':
            in_str = True
        elif c == "'":
            in_chr = True
        elif c in '({[':
            stk.append((c, s[:i].count('\n') + 1))
        elif c in ')}]':
            assert stk and stk[-1][0] == mp[c], f'Mismatch {c} at line {s[:i].count(chr(10))+1}'
            stk.pop()
    i += 1
assert not stk and not in_str and not in_chr and not in_bc, f'Unclosed {stk}'
print('Delimiter balance OK!')
# Check top-level definitions (brace depth == 0)
depth = 0
in_str = in_chr = in_lc = in_bc = False
top_lines = []
for ln, line in enumerate(lines, 1):
    if depth == 0 and line.strip() and not line.strip().startswith('//') and not line.strip().startswith('#'):
        top_lines.append((ln, line.strip()[:70]))
    j = 0
    while j < len(line):
        c = line[j]
        nx = line[j + 1] if j + 1 < len(line) else ''
        if in_bc:
            if c == '*' and nx == '/': in_bc = False; j += 1
        elif in_str:
            if c == '\\': j += 1
            elif c == '"': in_str = False
        elif in_chr:
            if c == '\\': j += 1
            elif c == "'": in_chr = False
        else:
            if c == '/' and nx == '/': break
            elif c == '/' and nx == '*': in_bc = True; j += 1
            elif c == '"': in_str = True
            elif c == "'": in_chr = True
            elif c == '{': depth += 1
            elif c == '}': depth -= 1
        j += 1
for ln, txt in top_lines:
    print(f'L{ln}: {txt}')
