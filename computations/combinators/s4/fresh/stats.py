import check_s4 as K, json, sys, threading
def run():
    ids=[]
    for hd,ch in K.SD['sigma_nodes']: ids.append(K.mk(hd,tuple(ids[c] for c in ch)))
    Sig=ids[K.SD['sigma_root']]
    L={}
    def leaves(t):
        if t in L: return L[t]
        a=K.NODE[t][1]; r=1+sum(leaves(x) for x in a); L[t]=r; return r
    print('Sigma DAG nodes',len(K.subterms(Sig)),'tree leaves ~ 10^%d'%(len(str(leaves(Sig)))-1))
    ZV=sorted({K.NODE[x][0] for x in K.subterms(Sig) if not K.NODE[x][1] and K.NODE[x][0].startswith('z')},key=lambda s:int(s[1:]))
    print('pattern variables',ZV)
threading.stack_size(1<<29); t=threading.Thread(target=run); t.start(); t.join()
