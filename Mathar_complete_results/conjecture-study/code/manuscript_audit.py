"""Compare the literal tables in the delivered TeX file with local geometry."""
import re

import sympy as s
from slab import STATES, extensions


def polynomial(expr, u):
    expr = expr.replace('(', '').replace(')', '').strip()
    if not expr:
        return s.Integer(1)
    value = 0
    for term in expr.split('+'):
        if term.isdecimal():
            value += int(term)
        else:
            match = re.fullmatch(r'(\d*)u(?:\^(\d+))?', term)
            if not match:
                raise ValueError('unrecognized printed monomial '+term)
            scale, degree = match.groups()
            value += int(scale or '1')*u**int(degree or '1')
    return s.expand(value)


def check_typeset_tables(source, matrix, u):
    content = source.read_text()
    # The only pmatrix in the manuscript is the printed three-column transfer.
    part = content.split(r'\begin{pmatrix}', 1)[1].split(r'\end{pmatrix}', 1)[0].strip()
    rows = [[polynomial(entry, u) for entry in row.split('&')] for row in part.split(r'\\')]
    if s.Matrix(rows) != matrix:
        raise ValueError('printed three-column matrix disagrees with geometry')

    appendix = content.split(r'\appendix', 1)[1]
    marker = r'\\wordcode\{([a-e]+)\}'
    weighted = re.compile(r'(\([0-9u^+]+\)|[0-9u^]*)'+marker)
    found = set()
    for line in appendix.splitlines():
        if not line.startswith(r'\wordcode{'):
            continue
        items = line.removesuffix(r'\\').split('&')
        if len(items) != 6:
            raise ValueError('incomplete row in appendix')
        for i in (0, 2, 4):
            word = re.fullmatch(marker, items[i]).group(1)
            printed = {}
            for coeff, dest in weighted.findall(items[i+1]):
                printed[dest] = printed.get(dest, 0) + polynomial(coeff, u)
            geometry = {}
            for (dest, cost), mult in extensions(word, 1).items():
                geometry[dest] = geometry.get(dest, 0) + mult*u**cost
            if word in found or printed != geometry:
                raise ValueError('appendix mismatch at '+word)
            found.add(word)
    if len(found) != 21 or not set(STATES).issubset(found):
        raise ValueError('missing or extra appendix states')
    return len(found)
