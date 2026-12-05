"""Conformance checks of the construction. Run from any directory with Python 3.10+."""
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
from unittest.mock import patch

import arith
import definitions as k
import proofwords as pw
from assembly import Assembler

sys.setrecursionlimit(100000)
HERE = Path(__file__).resolve().parent
MENU = (b'C', b'D', b'E')
MC = k.menucode(MENU)
VF = (20, k.v(0), k.v(1))
VNUM = k.wordnum(k.encode(VF))
F = (22,)
AX = (23, F, (23, F, F))

class Unused:
    """Any access to an irrelevant formal argument on a checked path is an error."""
    def __getitem__(self, i): raise AssertionError('Unexpected formula or registry access')
    def __len__(self): raise AssertionError('Unexpected formula or registry access')

def fixtures():
    manuscript = (HERE.parent / 'manuscript.tex').read_text()
    parts = re.findall(r'\\begin\{lstlisting\}\n(.*?)\\end\{lstlisting\}', manuscript, re.S)
    assert len(parts) == 2
    env = {}
    for p in parts: exec(compile(p, 'manuscript fixture', 'exec'), env)
    return env

def source_checks(f):
    count = 0
    for n in (1, 7, 128):
        assert k.ladder(n,MENU) == f['ladder_source'](n,f['menu']).encode()
        assert k.beta(k.wordnum(k.ladder(n,MENU))) == n
        for digits in itertools.product(('D','E'), repeat=8):
            tail = ('ret','E')
            for a in reversed(digits): tail = ('ask',a,('ret','E'),tail)
            root = ('ask','D',('ret','D'),tail)
            s = f['tree_source'](n,'Comb',root)
            w = s.encode()
            _, ref = f['parse_tree'](s,f['menu'])
            code = tuple((0,row[1].encode()) if row[0]=='ret' else
                         (1,int(row[1]),k.other(b'Comb',row[2].encode()),row[3]) for row in ref)
            assert k.parsetree(w,MENU,0) == (b'Comb',code)
            assert k.good(MC,2,n,k.wordnum(w)) and not k.good(MC,1,n,k.wordnum(w))
            assert k.beta(k.wordnum(w)) == n
            count += 1
    for s in (f['spaced'], f['unknown'], 'def p (opp_source) : return C', f['e7'].replace('\n','\r\n')):
        ref = f['parse_literal'](s,f['menu'])
        name = ref[0].encode()
        code = tuple((0,r[1].encode()) if r[0]=='ret' else (1,int(r[1]),r[2].encode(),r[3]) for r in ref[1])
        assert k.parsetree(s.encode(),MENU,1) == (name,code)
    for w in (b'\xff',b'abc\0',f['bad'].encode()):
        assert k.treeview(w,MENU)==() and not k.good(MC,2,7,k.wordnum(w))
    for m in ((b'F',b'C',b'D',b'E'),(b'act_2',b'act_1'),(b'C',)):
        assert k.getmenu(k.menucode(m))==m and k.ladread(k.ladder(19,m))==(19,m)
    for w in (b'',b'007',b'7',b'000 0',b'\xff08',b'a0k128',b'12345678'):
        assert k.teval(k.name(w))==k.wordnum(w)
    assert k.name(b'7')!=k.name(b'007')
    return count

def kernel_checks(f):
    for key, word in [('end','first'),('all_end','second')]:
        target = k.tree(f[key],70,(),b'')
        assert k.decode(f[word],Unused(),Unused(),0)==target
        assert k.check_C(0,(),VNUM,k.wordnum(f[word]),k.wordnum(f[key]))==1
    comp = lambda i,j: pw.comparison(i,j)
    c,lt = comp(0,1)
    assert k.decode(c,VF,(),0)==lt
    assert k.decode(comp(1,0)[0],VF,(),0)==()
    a = pw.ax(0,F,F)
    p = pw.base(AX,pw.wire(a))
    b = pw.weaken(a,AX)
    mp = pw.mp(pw.base(b[0],pw.wire(b)),p,AX)
    assert k.decode(mp,VF,(),0)==AX
    assert k.decode(mp+b'0',VF,(),0)==()
    assert k.decode(mp[:-1],VF,(),0)==()
    generalized=pw.deduct(pw.gen(pw.hyp(AX),0),AX)
    assert k.payload(pw.wire(generalized),generalized[0])
    assert not k.payload(b'M0.0.'+pw.X(k.encode(AX)),AX)
    assert k.scheme(4,(0,(20,k.v(0),k.v(0)),F))==()
    # A free variable in a declaration body must stay free under two use-site binders.
    ds=((70,b'T',(26,(20,k.v(1),(30,0)))),)
    parsed=k.tree(b'66~0.00.',70,ds,b'')
    assert parsed==(26,(26,(26,(20,k.v(3),k.v(1)))))
    assert k.tree(b'~1.1',70,ds,b'')==()
    g, ge = pw.reflexivity()
    assert k.decode(g,Unused(),Unused(),0)==ge
    source, opponent = b'7', b'007'
    aimed = (20,k.name(opponent),k.name(opponent))
    assert k.local(b'a@'+g,source,opponent,Unused(),Unused())==aimed
    assert k.local(b's@'+g,opponent,source,Unused(),Unused())==aimed
    assert k.local(b's@'+g,source,opponent,Unused(),Unused())!=aimed
    assert k.local(b'b@'+g,f['e7'].encode(),source,Unused(),Unused())==(20,k.num(7),k.num(7))
    assert k.local(b'd@'+g,source,opponent,Unused(),Unused())==()
    conj = (24,AX,AX)
    joint = pw.base(conj,pw.wire(pw.and_intro(a,a)))
    assert k.decode(joint,VF,(),0)==conj
    assert k.local(b'p@'+joint,source,opponent,VF,())==AX
    assert k.decode(joint,VF,(),1)==()
    pad = b'0'+pw.X(k.encode(conj))
    padded = pad+b'0'*(1<<len(k.encode(conj)))+joint[len(pad):]
    assert k.decode(padded,VF,(),1)==conj
    # With a small parameter formula, check quotation at every rule, including padded children.
    seq = (23,(20,(1,),(1,)),AX)
    raw = pw.base(seq,pw.wire(pw.weaken(a,k.lower(k.tr(seq[1],())))))
    assert k.local(b'd@'+raw,source,opponent,VF,())==AX
    unconditional = pw.spec(k.num(0),f['second'],AX)
    assert k.decode(unconditional,VF,(),0)==AX
    ex, ee = pw.exact(VF,c,lt)
    assert k.decode(ex,VF,(),0)==ee and k.decode(ex,VF,(),1)==ee
    for literal,parameter in ((True,len(c)),(False,2)):
        q,qe = pw.quoteword(VF,c,lt,2*len(c),literal,parameter)
        assert k.decode(q,VF,(),0)==qe
    q,_=pw.quoteword(VF,c,lt,1,True,len(c)-1)
    assert k.decode(q,VF,(),0)==()
    # The tail constructor executes on a Hilbert proof with a ground antecedent.
    template=AX
    h = (23,(21,k.num(0),k.v(0)),template)
    up = pw.gen(pw.weaken(a,k.lower(k.tr(h[1],()))),0)
    gp = pw.base((26,h),pw.wire(up))
    assert k.decode(pw.tail_word(gp,template,0,7),VF,(),0)==template
    return len(g),hashlib.sha256(g).hexdigest()

def compiler_checks(f):
    a=Assembler(['check_C','check_Tr','good','beta','ground_d','ground_inst','rankword','name'])
    cases=[('good',(MC,2,7,k.wordnum(f['e7'].encode()))),('good',(MC,1,7,0)),
        ('beta',(k.wordnum(f['l7'].encode()),)),('beta',(k.wordnum(b'junk'),)),
        ('check_C',(0,(),VNUM,k.wordnum(f['first']),k.wordnum(f['end']))),
        ('check_C',(0,(),VNUM,k.wordnum(f['first']),k.wordnum(b'2'))),
        ('check_Tr',(0,MC,(),VNUM,VNUM,1,1,0,1)),
        ('ground_d',(VNUM,)),('ground_inst',(VNUM,17)),('rankword',(2,101)),('name',(b'007',))]
    for entry,args in cases:
        assert a.run(entry,*args)==getattr(k,entry)(*args),entry
    for n in (0,1,2,7,12,128,65537):
        assert arith.materialize(arith.natlit(n))==k.encode(k.num(n))
    for w in (b'',b'\x00',b'\xff',b'0123'):
        z=arith.wordnumer(arith.lit(w))
        b=arith.materialize(z)
        assert b==k.encode(k.num(k.wordnum(w)))
        assert arith.stat(z)==(len(b),sum(v.bit_count() for v in b))
    machine=arith.Machine(['ground_len','ground_quot'])
    mask=(1<<machine.h)-1
    for i,row in enumerate(machine.a.code):
        fetched=tuple((machine.p>>(machine.h*(5*i+j)))&mask for j in range(5))
        assert fetched==row
    from string import printable
    alphabet=printable.encode()
    for rank,pair in enumerate(itertools.product(alphabet,repeat=2)):
        assert k.rankword(2,rank+100)==(bytes(pair),)
    import division
    for D in (1,2,3,7,8,20):
        for n in range(129):
            old=division.E(D,0,division.zero,division.zero)
            for rule,args,end in division.prefix_rules(D,n):
                instance=rule
                for term in args:
                    instance=k.instance(instance[1],term)
                assert k.encode(instance)==k.encode((23,old,end))
                old=end
            assert old==division.eq_end(D,k.num(n),k.num(n//D))
    return len(cases)

class Vector(tuple):
    """Exact symbolic image of a nonempty listint code; never inspected as an integer."""

def play_checks(f):
    old_unlist=k.unlist
    def pack(xs): return Vector(xs) if xs else 0
    def unpack(n): return tuple(n) if isinstance(n,Vector) else old_unlist(n)
    ret=[]
    for xs in ((),(0,),(1,2,3),(0,0,0),(4,3,2,1)):
        assert old_unlist(k.listint(xs))==xs
    with patch.object(k,'listint',pack),patch.object(k,'unlist',unpack):
        def run(s,t,mode,mc=MC):
            s,t=map(k.wordnum,(s,t))
            trace=[k.start(s,t)]
            for j in range(1000):
                last=trace[-1]; state=unpack(last)
                if state[0]==5:
                    action=state[3]
                    def check(rows,a):
                        return k.trace_decoded(mode,mc,Unused(),Unused(),Unused(),s,t,pack(rows),a)
                    assert check(trace,action) and not check(trace+[last],action)
                    assert not check(list(reversed(trace)),action) and not check(trace,0)
                    return action
                trace.append(k.transition(mode,mc,Unused(),Unused(),Unused(),last))
            raise AssertionError('No return in fixture')
        for mode in (0,1):
            l=k.ladder(1,MENU)
            for who,pair,expect in [('DU',('C','D'),(3,2)),('EU',('D','E'),(3,3))]:
                t=f['binary_source'](1,who,*pair).encode()
                out=(run(l,t,mode),run(t,l,mode))
                assert out==expect
                ret.append(out)
            s,t=map(k.wordnum,(b'RM:0',b''))
            n=k.start(s,t)
            for _ in range(3): n=k.transition(mode,MC,Unused(),Unused(),Unused(),n)
            assert unpack(n)[0]==6 and k.transition(mode,MC,Unused(),Unused(),Unused(),n)==n
        t=k.wordnum(b'arg')
        # Build a one-instruction register machine returning register 2.
        # Convert instruction and program before entering the opaque machine's numeric reader.
        pack_native=lambda xs: 0 if not xs else (1<<xs[0])*(2*pack_native(xs[1:])+1)
        prog=pack_native((pack_native((2,2)),))
        s=k.wordnum(b'RM:'+str(prog).encode())
        n=k.state(4,s,t,(0,pack((s,t,1))))
        last=unpack(k.transition(0,k.menucode((b'D',b'C',b'E')),Unused(),Unused(),Unused(),n))
        assert last==(5,s,t,2)
    return ret

if __name__=='__main__':
    f=fixtures()
    n=source_checks(f)
    base,sha=kernel_checks(f)
    comps=compiler_checks(f)
    plays=play_checks(f)
    import wirecheck
    name_count=wirecheck.verify(HERE/'cde-names.json.gz')
    print(json.dumps({'fixture_blocks':2,'linked_formulas':name_count,'independent_diagonal_identities':5,'combs':n,'division_instances':6*129,'shortlex_pairs':10000,'compiler_comparisons':comps,
        'universal_reflexivity_bytes':base,'certificate_sha256':sha,'budget_one_outcomes':plays},indent=2))
