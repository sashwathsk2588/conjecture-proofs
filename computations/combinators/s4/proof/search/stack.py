from names import *
import sys
class SEv(Ev):
    def __init__(s,B):
        super().__init__(B); s.stack=[]
    def apply(s,u,b):
        h,args=NODES[u]
        if h!='X' or len(args)<4: return mk(h,args+(b,))
        s.stack.append((u,b))
        try: r=super().apply(u,b)
        finally: pass
        s.stack.pop()
        return r
