"""Build the linked surface formulas, retaining exact byte strings as straight-line programs."""
import argparse, json
from pathlib import Path
import arith as g
from arith import var, nb, wn, N, W, ex, AND, imp, eq, op, encoded, stat, tuplebind
import definitions as p
from assembly import Assembler

GROUND=(('ground_cat',2),('ground_dec',1),('ground_len',1),('ground_quot',2),('ground_d',1),('ground_inst',2),('beta',1),('good',4))

def build(menu):
    if not p.menugood(menu):
        raise ValueError('Invalid ordered menu')
    # Ground functions precede both C and Tr. Only their reachable instructions enter their graphs.
    gs=[]
    roots={}
    for name,n in GROUND:
        machine=g.Machine([name])
        vs=[var() for _ in range(n+1)]
        body=machine.relation(name,[N(x) for x in vs[:-1]],N(vs[-1]))
        wire=encoded(body,vs)
        gs.append(W(wn(wire)))
        roots['G_'+name]=wire
    mc=nb(p.menucode(menu))
    machine_c=g.Machine(['check_C'])
    machine_t=g.Machine(['check_Tr'])
    def checker(mode,u,w,F):
        body=tuplebind(gs,lambda registry:machine_c.relation('check_C',
          [N(nb(mode)),registry,N(op('9',u)),N(w),N(F)],N(nb(1))))
        if mode==1:
            return imp(eq(nb(0),nb(0)),body)
        return body
    def returnform(mode,u,s,t,a,vcode):
        def end(b,c,j,z):
            return AND(eq(b,s),eq(c,t),eq(j,a),tuplebind(gs,lambda registry:machine_t.relation('check_Tr',
                 [N(nb(mode)),N(mc),registry,N(vcode),N(op('9',u)),N(b),N(c),N(z),N(j)],N(nb(1)))))
        return ex(4,end)
    codes=[]
    for pad,title in [(0,'V'),(1,'V_padded')]:
        z,w,F=[var() for _ in range(3)]
        template=checker(pad,z,w,F)
        h=encoded(template,[z,w,F])
        V=encoded(checker(pad,wn(h),w,F),[w,F])
        assert encoded(template,[z,w,F],sub=g.wordnumer(h))==V
        roots['H_'+title]=h
        roots[title]=V
        # d([H]) computes [V]; using this fixed term avoids a second expansion.
        codes.append(op('9',wn(h)))
    for mode,title in [(0,'R_closed'),(1,'R_context'),(2,'R_padded')]:
        z,s,t,a=[var() for _ in range(4)]
        vc=codes[int(mode==2)]
        template=returnform(mode,z,s,t,a,vc)
        h=encoded(template,[z,s,t,a])
        R=encoded(returnform(mode,wn(h),s,t,a,vc),[s,t,a])
        assert encoded(template,[z,s,t,a],sub=g.wordnumer(h))==R
        roots['H_'+title]=h
        roots[title]=R
    return roots

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--menu',default='C,D,E')
    parser.add_argument('--out',required=True)
    opts=parser.parse_args()
    roots=build(tuple(a.encode('ascii') for a in opts.menu.split(',')))
    sizes,fingerprint=g.save_names(opts.out,roots)
    print(json.dumps({'lengths':sizes,'description_sha256':fingerprint},indent=2))
