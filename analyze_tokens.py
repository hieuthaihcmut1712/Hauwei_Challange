import re

src = open(r'C:\Users\hieua\.gemini\antigravity-cli\brain\984173a1-2b24-4c4e-b6da-7fe1b8c27ce3\scratch\clean_ref.cpp', encoding='utf-8').read()

# Strip comments & tokenize preserving preprocessor lines
out_lines = []
i, n = 0, len(src)
tokens = []

# Simple C++ lexer
OP2 = {'>>=','<<=','->*','...','<=','>=','==','!=','&&','||','++','--','+=','-=','*=','/=','%=','&=','|=','^=','<<','>>','::','->','.*'}

def lex(text):
    res = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in ' \t\r':
            i += 1
            continue
        if c == '\n':
            res.append(('NL', '\n'))
            i += 1
            continue
        if c == '#':
            j = i
            while j < n and text[j] != '\n':
                if text[j] == '\\' and j + 1 < n and text[j+1] == '\n':
                    j += 2
                else:
                    j += 1
            res.append(('PP', text[i:j]))
            i = j
            continue
        if c == '/' and i + 1 < n and text[i+1] == '/':
            j = text.find('\n', i)
            if j == -1: j = n
            i = j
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
            while j < n and (text[j].isalnum() or text[j] == '_'):
                j += 1
            res.append(('ID', text[i:j]))
            i = j
            continue
        if c.isdigit() or (c == '.' and i + 1 < n and text[i+1].isdigit()):
            j = i
            while j < n and (text[j].isalnum() or text[j] in '._'):
                if text[j] in 'eE' and j + 1 < n and text[j+1] in '+-':
                    j += 2
                else:
                    j += 1
            res.append(('NUM', text[i:j]))
            i = j
            continue
        matched = None
        for l in (3, 2):
            if text[i:i+l] in OP2:
                matched = text[i:i+l]
                break
        if matched:
            res.append(('OP', matched))
            i += len(matched)
        else:
            res.append(('OP', c))
            i += 1
    return res

toks = lex(src)
from collections import Counter
id_cnt = Counter(v for k, v in toks if k == 'ID')
print("Total tokens:", len(toks))
print("Unique IDs:", len(id_cnt))
for name, cnt in id_cnt.most_common(80):
    print(f"{name:22s}: {cnt:4d} (bytes={cnt*len(name)})")
