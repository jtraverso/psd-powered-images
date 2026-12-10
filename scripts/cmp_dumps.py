"""Compare the Challenge and Solution constant dumps (scripts/Dump_*.lean).
usage: python -I -X utf8 scripts/cmp_dumps.py PACKAGE_ROOT"""
import json, os, sys
root = sys.argv[1]
def load(side):
    d = {}
    for line in open(os.path.join(root, '.lake', f'dump_{side}.tsv'), encoding='utf-8'):
        line = line.replace('PSDPoweredChallenge', 'MOD').replace('PSDPoweredSpec', 'MOD').replace(
            'PSDPoweredSolution', 'MOD')
        n, kind, lp, ty, val = line.rstrip('\n').split('\t')
        d[n] = (kind, lp, ty, val)
    return d
c, s = load('challenge'), load('solution')
comp = json.load(open(os.path.join(root, 'comparator.json'), encoding='utf-8'))
thms = set(comp['theorem_names'])
bad = 0
for n, (kind, lp, ty, val) in c.items():
    if n not in s:
        print('MISSING in Solution:', n, kind); bad += 1; continue
    k2, lp2, ty2, val2 = s[n]
    if (kind, lp, ty) != (k2, lp2, ty2):
        print('TYPE/KIND MISMATCH:', n); bad += 1; continue
    if kind != 'thm' and val != val2:
        print('VALUE MISMATCH:', n); bad += 1
ch_thms = {n for n, v in c.items() if v[0] == 'thm' and not n.split('.')[-1].startswith('_')}
print('challenge constants:', len(c), 'theorems (non-aux):', len(ch_thms))
print('theorems not in comparator.json:', sorted(ch_thms - thms))
print('comparator names not theorems of Challenge:', sorted(thms - ch_thms))
for d in comp.get('definition_names', []):
    if d not in c: print('definition_names entry not in Challenge:', d); bad += 1
print('RESULT', 'OK' if bad == 0 else f'{bad} problems')
