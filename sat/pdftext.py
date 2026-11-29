# crude PDF text extractor (FlateDecode streams, Tj/TJ operators; big negative kerns -> space)
# usage: python -I pdftext.py in.pdf out.txt
import re, zlib, sys
d = open(sys.argv[1], 'rb').read(); out = []
for m in re.finditer(rb'stream\r?\n(.*?)endstream', d, re.S):
    try: s = zlib.decompressobj().decompress(m.group(1))
    except Exception: continue
    if b'Tj' not in s and b'TJ' not in s: continue
    parts = []
    for t in re.finditer(rb'\[(.*?)\]\s*TJ|\(((?:\\.|[^\\)])*)\)\s*Tj|(T\*|Td|TD|Tm)', s, re.S):
        if t.group(1) is not None:
            seg = b''
            for u in re.finditer(rb'\(((?:\\.|[^\\)])*)\)|(-?\d+\.?\d*)', t.group(1)):
                if u.group(1) is not None: seg += u.group(1)
                elif float(u.group(2)) < -200: seg += b' '
            parts.append(seg)
        elif t.group(2) is not None: parts.append(t.group(2))
        else: parts.append(b'\n' if t.group(3) in (b'T*', b'TD', b'Tm') else b' ')
    txt = b''.join(parts).decode('latin1')
    txt = re.sub(r'\\(\d{3})', lambda x: chr(int(x.group(1), 8)), txt).replace('\\(', '(').replace('\\)', ')')
    if txt.strip(): out.append(txt)
open(sys.argv[2], 'w', encoding='utf8').write('\n'.join(out)); print(len(out), 'streams')
