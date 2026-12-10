"""Generate PSDPoweredChallenge.lean (= PSDPoweredSpec.lean definitions + sorried statements)
and PSDPoweredSolution.lean (imports the Spec and the library, bridges and proofs).
usage: python -I -X utf8 scripts/gen_challenge_solution.py PACKAGE_ROOT"""
import os, sys
root = sys.argv[1]
rd = lambda p: open(os.path.join(root, p), encoding='utf-8').read()
spec = rd('PSDPoweredSpec.lean')
thms = rd('scripts/challenge_theorems.lean.txt')
body = rd('scripts/solution_body.lean.txt')
head_end = spec.index('/-!')
doc_end = spec.index('-/', head_end) + 2
header = spec[:spec.index('module')]
spec_doc = spec[head_end:doc_end]
ch_doc = spec_doc.replace(
    '# Powered images of sparse positive semidefinite cones: definitions',
    '# Powered images of sparse positive semidefinite cones: Challenge').replace(
    'The definitions used by the statements of `PSDPoweredChallenge`',
    'The definitions and statements formalized from Paper III').replace(
    'This file is the Challenge without its theorems; every module of\nthe solution imports it, so the Challenge and the Solution share the same constants.',
    'The definitions are those of `PSDPoweredSpec` (verbatim); the\nstatements are proved in `PSDPoweredSolution`.')
assert ch_doc != spec_doc
challenge = spec[:head_end] + ch_doc + spec[doc_end:] + thms
open(os.path.join(root, 'PSDPoweredChallenge.lean'), 'w', encoding='utf-8', newline='\n').write(challenge)
mods = sorted(f[:-5] for f in os.listdir(os.path.join(root, 'PSDPowered')) if f.endswith('.lean'))
need = ['Polyhedrality', 'Theorem41', 'Blocks', 'Theorem61', 'Corollary62', 'Identity81',
        'TriangleTwo', 'TrianglePower', 'Reduction', 'ReductionSup', 'Gadget73', 'TwoPrism',
        'Sound73']
for m in need:
    assert m in mods, m
sol = header + 'module\n\npublic import PSDPoweredSpec\n' + ''.join(
    f'public import PSDPowered.{m}\n' for m in need) + '''
/-!
# Powered images of sparse positive semidefinite cones: Solution

Proofs of the statements of `PSDPoweredChallenge`. The definitions come from `PSDPoweredSpec`
(identical to those of the Challenge); the proofs are thin wrappers over the library
`PSDPowered`, whose definitions have the same bodies (bridged by `rfl`, by an induction for
`TreeLike`, by structure equivalences for `Theta` and `CactusCover`, and by unfolding the
incidence vectors of Edmonds' `MatchingPolytope.matchingVectors`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
''' + body
open(os.path.join(root, 'PSDPoweredSolution.lean'), 'w', encoding='utf-8', newline='\n').write(sol)
print('ok', len(challenge.splitlines()), len(sol.splitlines()))
