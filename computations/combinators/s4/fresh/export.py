"""Export the data the independent checker needs: Sigma (as a DAG) and digit strings.  Exploration side."""
import os,json
os.environ['KLO']='3'
exec(open("bplan.py").read().split("# L-C")[0])
# DAG export (post-order), nodes: [head, [child indices]]
def export_dag(roots):
    order=[];ix={}
    def go(t):
        st=[(t,False)]
        while st:
            x,done=st.pop()
            if x in ix: continue
            if done:
                ix[x]=len(order); order.append([NODES[x][0],[ix[c] for c in NODES[x][1]]])
            else:
                st.append((x,True))
                for c in NODES[x][1]:
                    if c not in ix: st.append((c,False))
    for r in roots: go(r)
    return order,[ix[r] for r in roots]
nodes,roots=export_dag([Sig])
segs={str(k):path[endpos(k):endpos(k+1)] for k in range(6,11)}
tailstart=frame_with_v1(6,nest[3])[0]
data={'sigma_nodes':nodes,'sigma_root':roots[0],
      'trans':trans,'lc_tail':path[tailstart:endpos(6)],
      'base':path[0:endpos(6)],'segments':segs,
      'note':'Sigma = lgg of end-of-loop frames E_3..E_11 of U a b c; frame term = X c1 c2 c3 c4 b'}
json.dump(data,open('sigma_data.json','w'))
print('exported',len(nodes),'nodes; base digits',len(data['base']),'trans',len(trans),'tail',len(data['lc_tail']))
