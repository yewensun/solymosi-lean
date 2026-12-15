"""Generate the ultrafilter-generalized project 04 proof fragments.

The original MIT source digest is checked first. The Lean kernel checks
every declaration after the transformation. No generated olean is trusted
as a substitute for a proof.
"""
from pathlib import Path
from check_project04 import FORMAL, DEFAULT_PROJECT, check_sources
import sys

project = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else DEFAULT_PROJECT
check_sources(project)
root = project / 'src' / 'P'
out = FORMAL / '.lake' / 'geo'
out.mkdir(parents=True,exist_ok=True)

def get(i,*ranges):
    original=(root / ('M%05d.lean'%i)).read_text().splitlines(True)
    return '\n'.join(''.join(original[a-1:b]) for a,b in ranges)

def generalize(body):
    body=body.replace('ℕ →','Ι →').replace('hyperfilter ℕ','(𝒰 : Filter Ι)')
    for p in ['π','ϖ']:
        body=body.replace('w977758 '+p,'w977758 (𝒰:=𝒰) '+p)
    body=body.replace('namespace w803620.w301416','namespace w803620.w301416\nvariable {Ι : Type} {𝒰 : Ultrafilter Ι}')
    return body

uf=get(85983,(3,72),(77,100),(176,200),(213,236),(328,328),(356,356))
# Only the identity subfamily Z=Y is needed. Allow every index type.
uf=uf.replace('P.totalDegree ≤ n → ','').replace('))),\n      w053006 P.totalDegree] with n p q',')))] with n p')
uf=uf.replace('(le_trans (Finset.sup_mono (support_map_subset _ _)) q) ','')
uf=generalize(uf)
geom=generalize(get(87987,(4,196))).replace('fun _ _ _ p => p) P z','fun _ _ p => p) P z')
start=generalize(get(57379,(5,129)))+'\nend w803620.w301416\n'
for name,imports,body in [
 ('GeoUltra',['Mathlib'],uf),
 ('GeoIdeal',['Mathlib'],get(5427,(3,171))),
 ('GeoLift',['GeoIdeal','GeoUltra'],geom),
 ('GeoLimit',['ArithmeticReplay','GeoLift'],start),
 ('GeoSpecial',['ArithmeticReplay'],get(68301,(3,7),(185,186),(196,196),(198,199),(310,332))),
]:
    (out/(name+'.lean')).write_text(''.join('import '+x+'\n' for x in imports)+
        '-- Adapted from project 04. See external/derive_geometry.py.\n'+body)
