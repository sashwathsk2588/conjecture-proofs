from backsearch import *
t0 = ap(X,X,X,ap(X,ap(X,X),X,ap(X,X),X),X,X,X,'a','b','c')
best,out = search([ap(U,'a','b','c')],30,0)
for k in best:
    if k[0]==t0:
        for t in chain(best,k[0],0): print(size(t), show(t))
