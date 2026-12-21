from branch import *
class SBEv(BEv):
    def __init__(s,B): super().__init__(B); s.st=[]
    def apply(s,u,b):
        h,args=NODES[u]
        if h!='X' or len(args)<4: return mk(h,args+(b,))
        s.st.append((u,b))
        r=super().apply(u,b)
        s.st.pop()
        return r
ev=Ev(10**6)
src='XX(XXX)(X(XXX)X)(XXX(X(XXX)X)(X(XXX)X))'
U=nf_of(parse(src),ev)
P=nf_of(parse('XXX'),ev); N=nf_of(parse('X(XXX)X'),ev); V=nf_of(parse('XXX(X(XXX)X)(X(XXX)X)'),ev)
a,b,c=var('a'),var('b'),var('c')
s=SBEv(60000)
try: s.app(U,a,b,c)
except Budget: pass
path=''.join(map(str,s.path)); st=s.st
mark='1235623561535335356'
idx=[]; i=path.find(mark)
while i>=0: idx.append(i+len(mark)); i=path.find(mark,i+1)
print(idx[:10])
names={P:'P',N:'N',V:'V',a:'a',b:'b',c:'c'}
for j,i in enumerate(idx[:6]):
    f,v=st[i]
    print('seg',j,'depth',i,'F dag',len(subterms(f)),'arg dag',len(subterms(v)))
    print('   F =',shows(f,names,600))
    print('   B =',shows(v,names,600))
