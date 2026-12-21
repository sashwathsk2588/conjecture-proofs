from hr import *
t=parse("XXX(XXX)XXXXXXXX")
L=[]
for i in range(200000):
    L.append(len(t)); t=step(t)
print(L[:200])
print([L[i] for i in range(0,200000,5000)])
print(max(L))
