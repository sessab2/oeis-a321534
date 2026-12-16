"""Exact integral check of LempelTranslations.md on a grid, Python 3.9+."""

def table(n, r, s, k):
    # Unit grid cell (x,y) is missed if it lies in neither rectangle.
    # At d=i/n the diagonal sections are constant on each of n intervals.
    # Between adjacent grid lines each section length is linear in d.
    miss = [0]*n
    for x in range(n):
        for y in range(n):
            if not ((x < r and (y-k)%n < s) or ((x-k)%n < r and y < s)):
                miss[(x-y)%n] += 1
    return miss


def scaled_integral(a):
    # Return 6*n^3 Q via exact integration of linear times linear.
    n = len(a)
    m = n//2
    z = a+a
    return sum(z[i]*(2*z[i+m]+z[i+m+1]) +
               z[i+1]*(z[i+m]+2*z[i+m+1]) for i in range(n))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    n = 32
    count = strict = 0
    for r in range(n+1):
        for s in range(n+1):
            best = scaled_integral(table(n,r,s,n//2))
            # Formula (7) of Golomb.md, scaled by 6*n^3.
            u,v = min(r,n-r),min(s,n-s)
            w = max(0,u+v-n//2)
            area = 2*r*s-max(0,2*r-n)*max(0,2*s-n)
            assert n*best == 6*((n*n-area)**2-4*u*u*v*v) + 8*n*w**3
            for k in range(n//2+1):
                q = scaled_integral(table(n,r,s,k))
                assert q >= best
                if k < min(r,s) and max(r,s) < n//2:
                    assert q > best
                    strict += 1
                count += 1
    print("Checked",count,"integral comparisons including",strict,"required strict inequalities.")
