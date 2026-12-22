"""An exact check of the two finite lifts. Python 3.10+."""
from itertools import permutations
from math import gcd

def planar():
    # Exact Gaussian integer projections. Each of the four ordered binary
    # endpoint types occurs once, in all possible coordinate orders.
    weights = [(463,-211),(-331,1297),(2003,521),(127,-1693),(4013,2789)]
    def mul(a,b):
        x,y = a
        v,w = b
        return (x*v-y*w,x*w+y*v)
    def add(a,b):
        return (a[0]+b[0],a[1]+b[1])
    def direction(a,b):
        x,y = a[0]-b[0],a[1]-b[1]
        d = gcd(x,y)
        assert d
        if x<0 or (x==0 and y<0):
            d = -d
        return x//d, y//d
    for desc, P, cap in [('square',[(0,0),(1,0),(0,1),(1,1)],3),
                         ('progression',[(0,0),(1,0),(2,0),(3,0)],5)]:
        projected = {}
        copies = set()
        slices = {h:set() for h in P}
        for rows in permutations([(0,0),(0,1),(1,0),(1,1)]):
            images = []
            for h in P:
                lifted = tuple(add((u,0),mul((v-u,0),h)) for u,v in rows)+(h,)
                z = (0,0)
                for w,t in zip(weights,lifted):
                    z = add(z,mul(w,t))
                assert projected.setdefault(z,lifted)==lifted
                images.append(z)
                slices[h].add(z)
            a,x = images[:2]
            slope = (x[0]-a[0],x[1]-a[1])
            assert slope != (0,0)
            assert [add(a,mul(slope,h)) for h in P] == images
            copies.add(frozenset(images))
        assert len(copies) == 24 and len(projected) == 60
        assert [len(slices[h]) for h in P] == [6,6,24,24]
        print(desc, "slice sizes", [len(slices[h]) for h in P])
        assert all(len(U & V) <= 1 for U in copies for V in copies if U != V)
        print(desc, "all selected pairs of copies share at most one point")
        if desc == 'square':
            all_squares = set()
            for x in projected:
                for y in projected:
                    if x == y:
                        continue
                    step = mul((y[0]-x[0],y[1]-x[1]),(0,1))
                    a,b = add(x,step),add(y,step)
                    if a in projected and b in projected:
                        all_squares.add(frozenset((x,y,a,b)))
            print(desc, "total squares by exhaustive side enumeration", len(all_squares))
            assert all_squares == copies
        longest = 1
        for a in projected:
            lines = {}
            for b in projected:
                if a != b:
                    key = direction(a,b)
                    lines[key] = lines.get(key,1)+1
                    longest = max(longest,lines[key])
        assert longest < cap
        print(desc, 'host size', len(projected), 'distinct constructed copies', len(copies),
              'most points on a line', longest)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    planar()
