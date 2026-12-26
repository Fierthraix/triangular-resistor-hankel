"""Exact finite checks for the Evans–Hendel left boundary.
Python >=3.10, standard library. Run python3 -B check.py.
"""
from fractions import Fraction as Q

def same(a, b):
    if a != b:
        raise ArithmeticError((a, b))

def row_reduce(grid, size):
    # No strip symmetry is used here. An incidence maps the original
    # vertex and the center of its triangle to the outgoing star arm.
    arms = {}
    for (h, i), (a, b, c) in grid.items():
        for z, m in (((h - 1, i - 1), a*b), ((h, i - 1), a*c), ((h, i), b*c)):
            arms.setdefault(z, {})[h, i] = m/(a+b+c)
    def side(vertex, first, second):
        d = arms[vertex]
        u, v = d[first], d[second]
        if len(d) == 2:
            return u+v
        same(len(d), 3)
        return u+v+u*v/(sum(d.values())-u-v)
    out = {}
    for h in range(1, size):
        for i in range(1, h+1):
            t, l, r = (h,i), (h+1,i), (h+1,i+1)
            out[t] = (side((h,i-1), t,l), side((h,i), t,r), side((h+1,i), l,r))
    return out

def finite(limit):
    size = 4*limit-2
    g = {(h, i): (Q(1),)*3 for h in range(1, size+1) for i in range(1,h+1)}
    for s in range(1, limit+1):
        g = row_reduce(g, size)
        size -= 1
        yield g[2*s-1, 1][0]

def strip(limit):
    # Start before any reduction. Append an untouched unit triangle
    # and one extra bulk arm at each step.
    triangles = []
    for _ in range(limit):
        uv = [(a*b/(a+2*b), b*b/(a+2*b))
              for a,b in triangles+[(Q(1),Q(1))]*2]
        triangles = [(2*u+(u*u/uv[i-1][1] if i else 0), 2*v+uv[i+1][0])
                     for i,(u,v) in enumerate(uv[:-1])]
        yield triangles[0][0]

def jacobi(length):
    v = [1]+[0]*length
    for _ in range(length):
        yield v[0]
        v = [13*v[0]+3*v[1]]+[3*v[i-1]+10*v[i]+3*v[i+1]
                                  for i in range(1,length)]+[0]

def bareiss(h):
    # Fraction-free elimination. A zero pivot would fail the check.
    divisor = 1
    for i in range(len(h)-1):
        v = h[i][i]
        if not v:
            raise ArithmeticError("zero pivot")
        for a in range(i+1,len(h)):
            for b in range(i+1,len(h)):
                q, r = divmod(v*h[a][b]-h[a][i]*h[i][b], divisor)
                same(r,0)
                h[a][b] = q
        divisor = v
    return h[-1][-1]

def main():
    l = [None]+list(strip(34))
    same(list(finite(9)), l[1:10])
    same(l[1:5], [Q(2,3), Q(1,2), Q(13,32), Q(89,256)])
    print("Independent 34-row incidence reduction agrees at s = 1,...,9.")
    print("L_1,...,L_8:", " ".join(map(str,l[1:9])))
    m = list(jacobi(128))
    print("m_0,...,m_9:", *m[:10])
    for s in range(2,35):
        same(l[s], Q(m[s-2],2**(4*s-7)))
    print("Strip vs Jacobi agrees on normalized numerators at stages 2 through 34.")
    for size in range(1,7):
        values=list(finite(2*size))
        norm=[values[k-1]*2**(4*k-7) for k in range(2,2*size+1)]
        same(norm, m[:2*size-1])
        matrix=[[int(norm[i+j]) for j in range(size)] for i in range(size)]
        same(bareiss(matrix),9**(size*(size-1)//2))
        if size==3:
            same(values[4],Q(2521,8192))
            same(values[4].numerator,norm[3])
            print("22-row grid, literal order-three input:",norm)
    print("All six direct grid determinants agree at the stated sufficient row counts.")
    for size in range(1,17):
        h = [[m[i+j] for j in range(size)] for i in range(size)]
        det = bareiss(h)
        same(det, 9**(size*(size-1)//2))
        if size <= 4 or size == 16:
            print("N =",size,"det =",det)
    print("All leading Hankel determinants agree for N = 1,...,16.")
    same(l[5].numerator,m[3])
    print("The displayed j=2 matrix has determinant 729, the order-2 matrix has 9.")

if __name__ == "__main__":
    main()
