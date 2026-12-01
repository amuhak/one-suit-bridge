from itertools import combinations
def prof(xi, n):
    X=[0]
    for s in xi: X.append(X[-1]+s)
    m,M=min(X),max(X); D={}
    for r in range(1,2*n+1):
        if xi[r-1]<0: D[X[r]]=D.get(X[r],0)+1
    T={k:2*sum(v for c,v in D.items() if c>=k)-n+k for k in range(m,M+1)}
    Hb=max(k for k in range(m,M+1) if T[k]>=0)
    NZ=any(abs(t)<=2 for t in T.values())
    return X,m,M,D,T,Hb,NZ
bad=0;cnt=0
for n in range(1,9):
    for Wt in combinations(range(2*n),n):
        Ws=set(Wt); xi=[-1 if r in Ws else 1 for r in range(2*n)]
        X,m,M,D,T,Hb,NZ=prof(xi,n)
        # hand swap
        Xs,ms,Ms,Ds,Ts,Hbs,NZs=prof([-s for s in xi],n)
        assert all(Ts[k]==-T[-k] for k in Ts)
        for r in range(1,2*n+1):
            Y=xi[r:]+xi[:r]; c=X[r]
            Xy,my,My,Dy,Ty,Hy,NZy=prof(Y,n)
            G=max(j for j in range(m,M+1) if T[j]>=c); V=T[G]-c
            ay=1 if Y[-1]<0 else 0
            ok = (Hy==G-c and ay==(1 if xi[r-1]<0 else 0) and Ty[Hy]==V and (n+Hy-V)%2==0
                  and all(Ty[k]==T[k+c]-c for k in Ty) and Dy.get(Hy,0)==D.get(G,0))
            if G<M: form = V<=2 or V>=2*D[G]-3
            else: form=True
            ok = ok and form==NZy
            cnt+=1; bad+= not ok
print("rotations checked",cnt,"bad",bad)
