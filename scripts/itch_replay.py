# Mirrors MarketMath.US.MarketData.ITCH.DisplayBook.observe and decodeOrderMessage exactly,
# replaying a full TotalView-ITCH 5.0 day; also tallies NOII cycles.
import gzip, sys, collections, struct, json
NS = 10**9
LEN = {b'R':39,b'A':36,b'F':40,b'E':31,b'C':36,b'X':23,b'D':19,b'U':35,b'P':44,b'Q':40,b'B':19}
dirsym = {}; locof = {}; live = {}; retired = set()
fail = collections.Counter(); first_fail = {}; count = collections.Counter()
noii = {c: collections.defaultdict(int) for c in 'OCHA'}; noii_syms = {c:set() for c in 'OCHA'}
crosses = collections.Counter(); seq = 0; truncation = None
def sym(b): return b.rstrip(b' ')
def bad(kind, info):
    fail[kind] += 1
    if kind not in first_fail: first_fail[kind] = (seq, info)
def u(m,o,w): return int.from_bytes(m[o:o+w],'big')
f = gzip.open(sys.argv[1], 'rb', compresslevel=1)
buf = b''
import io
f = io.BufferedReader(f, buffer_size=1<<24)
while True:
    h = f.read(2)
    if len(h) == 0: break
    if len(h) != 2:
        truncation = {"part": "length-prefix", "expected": 2, "actual": len(h)}
        bad('truncated-frame', truncation); break
    (ln,) = struct.unpack('>H', h); m = f.read(ln)
    if len(m) != ln:
        truncation = {"part": "payload", "expected": ln, "actual": len(m)}
        bad('truncated-frame', truncation); break
    seq += 1
    t = m[:1]; count[t] += 1
    loc = u(m,1,2)
    if t == b'I':
        c = chr(m[48]); noii[c][u(m,5,6)//NS] += 1; noii_syms[c].add(m[28:36]); continue
    if t not in LEN: continue
    if len(m) != LEN[t]: bad('malformed-'+t.decode(), len(m)); continue
    if t == b'R':
        s = sym(m[11:19])
        okL = dirsym.get(loc, s) == s; okS = locof.get(s, loc) == loc
        if loc == 0 or s == b'' or not (okL and okS): bad('register', (loc, s)); continue
        dirsym[loc] = s; locof[s] = loc
    elif t in (b'A', b'F'):
        ref = u(m,11,8); side = m[19:20]; sh = u(m,20,4); s = sym(m[24:32])
        if side not in (b'B', b'S'): bad('side', ref); continue
        if dirsym.get(loc) != s or ref in live or ref in retired or sh == 0: bad('add', (ref, loc)); continue
        live[ref] = [loc, sh]
    elif t in (b'E', b'C', b'X'):
        ref = u(m,11,8); sh = u(m,19,4)
        if t == b'C' and m[31:32] not in (b'Y', b'N'): bad('printable', ref); continue
        p = live.get(ref)
        if p is None or p[0] != loc or sh == 0 or p[1] < sh: bad('reduce-'+t.decode(), (ref, sh, p)); continue
        p[1] -= sh
        if p[1] == 0: del live[ref]; retired.add(ref)
    elif t == b'D':
        ref = u(m,11,8); p = live.get(ref)
        if p is None or p[0] != loc: bad('delete', ref); continue
        del live[ref]; retired.add(ref)
    elif t == b'U':
        old = u(m,11,8); new = u(m,19,8); sh = u(m,27,4); p = live.get(old)
        if p is None or p[0] != loc or new in live or new in retired or sh == 0: bad('replace', (old, new)); continue
        del live[old]; retired.add(old); live[new] = [loc, sh]
    elif t == b'P':
        if u(m,11,8) != 0 or m[19:20] != b'B': bad('nondisplayed-shape', None); continue
        if dirsym.get(loc) != sym(m[24:32]): bad('nondisplayed-symbol', loc); continue
    elif t == b'Q':
        if dirsym.get(loc) != sym(m[19:27]): bad('cross-symbol', loc); continue
        crosses[(chr(m[39]), u(m,5,6)//NS)] += 1
res = {"framingComplete": truncation is None, "messages": seq,
       "types": {k.decode(): v for k, v in count.items()}, "failures": dict(fail),
       "firstFailures": {k: str(v) for k, v in first_fail.items()}, "liveAtEnd": len(live), "retired": len(retired),
       "directory": len(dirsym),
       "crossSeconds": {f"{k[0]}@{k[1]}": v for k, v in sorted(crosses.items()) if v > 50}}
if truncation is not None: res["truncation"] = truncation
for c in 'OCA':
    total = len(noii_syms[c])
    res["noii_"+c] = {"symbols": total, "full": [s for s in sorted(noii[c]) if noii[c][s] == total],
                      "partial": [(s, noii[c][s]) for s in sorted(noii[c]) if noii[c][s] != total]}
json.dump(res, open(sys.argv[2], 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if not k.startswith('noii')}, indent=1))
for c in 'OCA': print(c, res["noii_"+c]["symbols"], len(res["noii_"+c]["full"]), res["noii_"+c]["full"][:2], res["noii_"+c]["full"][-2:], res["noii_"+c]["partial"][:6])
if truncation is not None: sys.exit(1)
