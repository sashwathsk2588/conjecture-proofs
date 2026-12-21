from nf import *
def dump(M, extra=None):
    names={}
    k=0
    for u in sorted(subterms(M)):
        if NODES[u][1] and u!=M:
            names[u]='n%d'%k; k+=1
    if extra: names.update(extra)
    for u in sorted(names, key=lambda x:(len(names[x]),names[x])):
        if names[u].startswith('n'):
            print(' ',names[u],'=',show(u,{w:names[w] for w in names if w!=u}))
    print('  root =',show(M,names))
    return names
