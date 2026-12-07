from math import comb, factorial

def formula(n, a):
    u = pow(n, -1, 17)
    return sum((-u)**j * factorial(j) * comb(a,j) * comb(n-a+j,j)
               for j in range(a+1)) % 17

def evaluation(n, a, j):
    mean = j * pow(n, -1, 17) % 17
    c = [1] + [0]*a
    for i in range(n):
        y = int(i < j) - mean
        for s in range(a, 0, -1):
            c[s] = (c[s] + y*c[s-1]) % 17
    return c[a]

def difference(n, a):
    return sum((-1)**(a-j)*comb(a,j)*evaluation(n,a,j)
               for j in range(a+1)) % 17

cases = [(3,2,6),(4,2,13),(3,3,8),(4,3,13),(4,4,1),
         (2,2,9),(3,3,8),(4,4,1),(5,5,11),(6,6,2),(7,7,16),(9,8,13)]
for n,a,expected in cases:
    assert formula(n,a) == difference(n,a) == expected
