"""Reproduce the exact transfer, symbolic identities, and data comparisons."""
import argparse
import csv
import json
from collections import Counter
from pathlib import Path
import platform
import subprocess
import tempfile

import sympy as s
from profiles import counts, graph, terminal, transitions
from manuscript_audit import check_typeset_tables
from slab import BANDS, STATES, STARTS, extensions

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
u, x = s.symbols('u x')
LETTERS = {v:k for k,v in BANDS.items()}


def require(predicate, message):
    if not predicate:
        raise RuntimeError(message)


def roll_profile(seed, steps):
    layer = Counter({(tuple(BANDS[c] for c in seed), 0): 1})
    for _ in range(steps):
        following = Counter()
        for (profile, hits), ways in layer.items():
            for successor, cost in transitions(profile):
                following[successor, hits+cost] += ways
        layer = following
    answer = Counter()
    for (profile, hits), ways in layer.items():
        word = ''.join(LETTERS[p] for p in profile)
        answer[min(word, word[::-1]), hits] += ways
    return answer


def polynomial_row(count):
    require(all(word in STATES for word,_ in count),'destination outside seven states')
    return [sum(mult*u**t for (word,t),mult in count.items() if word == dest) for dest in STATES]


def matrix_and_vectors():
    rows = []
    for seed in STATES:
        geometric = extensions(seed, 3)
        require(geometric == roll_profile(seed, 3), 'three-column enumeration '+seed)
        rows.append(polynomial_row(geometric))
    first = Counter()
    for seed in STARTS:
        geometric = extensions(seed, 2)
        require(geometric == roll_profile(seed, 2), 'initial enumeration '+seed)
        first.update(geometric)
    terminals = [int(terminal(tuple(BANDS[c] for c in word))) for word in STATES]
    return s.Matrix(rows), s.Matrix([polynomial_row(first)]), s.Matrix(terminals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild-direct', action='store_true', help='recompile C++ and replace direct data')
    args = parser.parse_args()
    DATA.mkdir(exist_ok=True)
    if args.rebuild_direct:
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp)/'exact_cover'
            subprocess.run(['g++','-std=c++20','-O3','-Wall','-Wextra','-pedantic',
                            str(ROOT/'code'/'exact_cover.cpp'),'-o',str(exe)],check=True)
            for file,last,cap in [('direct_full',48,-1),('direct_two_defects',90,2),('direct_tatami',180,0)]:
                result = subprocess.run([str(exe),'0',str(last),str(cap)],check=True,capture_output=True,text=True)
                (DATA/(file+'.jsonl')).write_text(result.stdout)
    M, a, b = matrix_and_vectors()
    printed_rows = check_typeset_tables(ROOT/'paper'/'tatami_width_eight.tex', M, u)
    published_matrix = s.Matrix([
        [u**3,0,2*u,0,2*u**2,0,1], [0,u**2,0,1,0,0,0], [0,0,u**2,0,1,0,0],
        [u,0,1+u**2,0,u+u**3,0,u], [0,1,0,u,0,0,0], [1,0,2*u,0,2*u**2,0,u**2],
        [0,0,0,0,0,1,0]])
    require(M == published_matrix,'printed matrix')
    require(a == s.Matrix([[1,0,2,0,2*u,0,1]]) and b == s.Matrix([1,0,0,1,0,1,0]),'boundary vectors')
    eye = s.eye(7)
    P = M.subs(u,0)
    require(P**12 == eye, 'order of zero-cost permutation')
    B = sum((P**j*M.diff(u).subs(u,0)*P**(11-j) for j in range(12)),s.zeros(7))
    require(B*b == s.Matrix([4,10,4,4,4,4,4]), 'positive first-order coefficient')
    K = eye-x*M
    denominator = K.det(method='domain-ge')
    numerator = K.row_join(b).col_join((-x*a).row_join(s.eye(1))).det(method='domain-ge')
    f0 = 1+x/(1-x)+x**3/(1-x**3)+2*x**4/(1-x**4)
    mathar = (1+2*x+3*x**2+4*x**3+5*x**4+4*x**5+3*x**6)/(1+x+x**2-x**4-x**5-x**6)
    f1 = 4*x**3*(1+x+2*x**2+2*x**3+4*x**4+4*x**5+3*x**6+2*x**7)/((1-x**4)**2*(1+x+x**2))
    unrestricted = (1-x)**2/(1-3*x+x**3-x**4)
    require(s.cancel(f0-mathar) == 0, 'Mathar equation (50)')
    require(s.cancel(numerator.subs(u,0)-f0*denominator.subs(u,0)) == 0, 'zero-defect determinant')
    require(s.cancel(numerator.diff(u).subs(u,0)-f0*denominator.diff(u).subs(u,0)-f1*denominator.subs(u,0)) == 0, 'one-defect determinant')
    require(s.cancel(numerator.subs(u,1)-unrestricted*denominator.subs(u,1)) == 0,'Mathar 2014 unrestricted series')

    # Complete histograms through n=48. At most three new vertices per
    # interface (at most four bands); width extrapolations below use fixed caps.
    full = counts(8,48,3*47)
    two = counts(8,90,2)
    zero = counts(8,180,0)
    stats = {}
    for file,last,cap,rows in [('direct_full',48,None,full),('direct_two_defects',90,2,two),('direct_tatami',180,0,zero)]:
        lines = [json.loads(l) for l in (DATA/(file+'.jsonl')).read_text().splitlines()]
        require([z['length'] for z in lines] == list(range(last+1)), file+' range')
        for item in lines:
            n = item['length']
            hist = item['histogram']
            want = rows[n]
            require(len(hist) <= len(want) and (hist+[0]*(len(want)-len(hist))) == want,file+' all coefficients n='+str(n))
            if n == 0: c0, free = 1,1
            elif n % 3: c0, free = 0,0
            else:
                m=n//3
                c0,free=1+int(m%3==0)+2*int(m%4==0),1+int(m%4==0)
            require(hist[0] == c0 and item['tatami_orbits'] == free,file+' geometric formula n='+str(n))
        stats[file]={'last_length':last,'cap':cap,'complete_tilings_counted':sum(sum(z['histogram']) for z in lines),
                     'separate_cell_label_checks':sum(z['cell_checks'] for z in lines)}
    # Independently read the printed entries of the 2013 table from the saved transcription.
    with (DATA/'mathar_table51_extract.csv').open() as file:
        table = list(csv.DictReader(file))
    for row in table:
        n = int(row['n'])
        for t in range(3):
            require(int(row['t'+str(t)]) == full[n][t], 'published defect data')
        require(int(row['total']) == sum(full[n]), 'published row sum')

    extended = counts(8,900,6)
    with (DATA/'fixed_defects.csv').open('w', newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['length','m']+['t'+str(i) for i in range(7)])
        for m,row in enumerate(extended[::3]): writer.writerow([3*m,m]+row)
    for t in range(7):
        for r in range(1,13):
            values = [extended[3*m][t] for m in range(r,301,12)]
            for _ in range(t):
                values = [v2-v1 for v1,v2 in zip(values,values[1:])]
            leading_difference=(a.subs(u,0)*P**(r-1)*B**t*b)[0]
            require(set(values)=={int(leading_difference)},'degree/leading difference')

    starts,edges=graph(8,None)
    _,z_edges=graph(8,0)
    require(len(edges)==33 and sum(map(len,edges.values()))==53 and
            len(z_edges)==33 and all(len(e)==1 for e in z_edges.values()),'oriented state inventory')
    with (DATA/'transfer_certificate.json').open('w') as f:
        json.dump({'variables':{'x':'three columns', 'u':'four-tile vertices'},'states':STATES,
          'boundary_row':[str(e) for e in a], 'boundary_column':list(map(int,b)),
          'matrix':[[str(e) for e in row] for row in M.tolist()],
          'B':[[int(e) for e in row] for row in B.tolist()],
          'numerator_coefficients_low_to_high_in_x':[str(s.factor(e)) for e in s.Poly(numerator,x).all_coeffs()[::-1]],
          'denominator_coefficients_low_to_high_in_x':[str(s.factor(e)) for e in s.Poly(denominator,x).all_coeffs()[::-1]],
          'zero_cost_cycles_on_oriented_profiles':cycles(starts,z_edges)},f,indent=2)
    report={'status':'PASS','python':platform.python_version(),'sympy':s.__version__,'direct_checks':stats,
            'one_column_rows_read_from_delivered_tex_and_checked':printed_rows,
            'three_column_matrix_read_from_delivered_tex_and_checked':True,
            'all_local_three_column_rows_independently_rederived':7,'unrestricted_oriented_states':33,
            'unrestricted_oriented_edges':53,'extended_fixed_defect_max_length':900,
            'extended_fixed_defect_max_t':6,'published_rows_checked':len(table)}
    (DATA/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


def cycles(starts, edges):
    seen=set()
    result=[]
    for initial in starts:
        if initial in seen: continue
        cycle=[]
        state=initial
        while state not in seen:
            seen.add(state)
            cycle.append(''.join(LETTERS[p] for p in state))
            state=edges[state][0][0]
        require(state==initial,'cycle must return to seed')
        result.append(cycle)
    require(seen == set(edges),'two cycles exhaust graph')
    return result


if __name__ == '__main__':
    main()
