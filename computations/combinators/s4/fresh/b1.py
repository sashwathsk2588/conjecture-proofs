exec(open('bchain.py').read())
names={P:'P',N:'N',V:'V',a:'a',b:'b',c:'c'}
for k in range(2,8):
    fr=unit_frames(k)
    j,ok,e=fr[0]
    d,base=depth(e['v1']) if ok else (None,None)
    print('seg',k,'len',idx[k+1]-idx[k],'units',len(fr),'all match',all(o for _,o,_ in fr),'first unit at +',j-idx[k],'nest depth',d,'base dag',len(subterms(base)) if base else None)
    if ok:
        nest=e['v1']; o=s.origin.get(nest)
        print('   nest top computed by call', 'none (not a memo result)' if o is None else ('depth-in-chain?', o in st))
        # all levels
        x=nest; lv=0
        while peel(x) is not None:
            o=s.origin.get(x)
            print('    level',lv,'origin', None if o is None else (len(subterms(o[0])),len(subterms(o[1]))), 'first seen node id',x)
            x=peel(x)['HOLE']; lv+=1
