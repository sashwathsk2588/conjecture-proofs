import os
from backsearch import *
HERE=os.path.dirname(os.path.abspath(__file__))
def parse(s):
    toks=s.replace('(',' ( ').replace(')',' ) ').split()
    pos=0
    def p():
        nonlocal pos
        items=[]
        while pos<len(toks) and toks[pos]!=')':
            if toks[pos]=='(':
                pos+=1; items.append(p()); pos+=1
            else:
                items.append(toks[pos]); pos+=1
        r=items[0]
        for a in items[1:]: r=(r,a)
        return r
    return p()
def load():
    out=[]
    for l in open(os.path.join(HERE,'..','logs','enum16_b200k_over.log.sources')):
        i,s=l.split('\t'); out.append(parse(s.strip()))
    return out
if __name__=='__main__':
    ss=load()
    print(len(ss), sorted(set(size(t) for t in ss)))
    mine=ap(X,X,X,ap(X,ap(X,X),X,ap(X,X),X),X,X,X,X,X,X)
    print(mine in ss)
    for t in ss:
        if size(t)==16: print(show(t))
