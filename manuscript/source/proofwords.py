"""Actual Hilbert payloads for the conformance tests, with capture-free universal introduction."""
import definitions as k

def I(n): return f'{n:b}.'.encode()
def X(b): return b.hex().encode()+b'.'
def base(end,payload): return b'0'+X(k.encode(end))+X(payload)
def spec(term,child,end): return b'2'+X(k.encode(end))+X(k.encode(term))+child
def mp(a,b,end): return b'1'+X(k.encode(end))+a+b
def exact(v,child,end):
    goal=k.many(v,(k.num(k.wordnum(child)),k.num(k.wordnum(k.encode(end)))),0)
    return b'5'+X(k.encode(goal))+child,goal
def quoteword(v,child,phi,n,literal,parameter):
    t=k.num(parameter)
    instruction=(b'0' if literal else b'1')+k.encode(t)
    bound=t if literal else (8,k.num(n),t)
    goal=k.boxend(v,phi,n,bound)
    return b'4'+X(k.encode(goal))+X(k.encode(phi))+X(k.encode(k.num(n)))+X(instruction)+child,goal
def ax(n,*args):
    return (k.scheme(n,args),'A',n,args)
def hyp(f):
    return (f,'H')
def modus(i,p):
    assert i[0][0]==23 and i[0][1]==p[0]
    return (i[0][2],'M',i,p)
def gen(p,v):
    return (k.general(p[0],v),'G',p,v)
def imp(a,b): return (23,a,b)
def same(a):
    aa=imp(a,a)
    return modus(modus(ax(1,a,aa,a),ax(0,a,aa)),ax(0,a,a))
def weaken(p,a):
    return modus(ax(0,p[0],a),p)
def has(p,a):
    if p[1]=="H": return p[0]==a
    if p[1]=="M": return has(p[2],a) or has(p[3],a)
    if p[1]=="G": return has(p[2],a)
    return False
def deduct(p,a):
    if p[0]==a:
        return same(a)
    if not has(p,a): return weaken(p,a)
    if p[1]=='M':
        u,v=p[2],p[3]
        return modus(modus(ax(1,a,v[0],p[0]),deduct(u,a)),deduct(v,a))
    if p[1]=='G':
        child,index=p[2],p[3]
        if k.frees(a,index,0): raise ValueError('Generalization uses a variable free in the premise')
        return modus(ax(4,index,a,child[0]),gen(deduct(child,a),index))
    raise ValueError('Unknown dependent proof rule')
def and_intro(p,q):
    h=imp(p[0],k.neg(q[0]))
    return deduct(modus(modus(hyp(h),p),q),h)
def exists_intro(body,witness,proof):
    # Existential is lowered as neg forall neg. body is under one open binder.
    idx=k.scope(body)+2
    neg_body=k.neg(body)
    opened=k.instance(neg_body,k.v(idx))
    ui=ax(3,idx,opened,witness)
    h=(26,neg_body)
    assert ui[0][1]==h
    return deduct(modus(modus(ui,hyp(h)),proof),h)
def wire(proof):
    rows=[]; memo={}
    def visit(p):
        if id(p) in memo: return memo[id(p)]
        end,cmd,*args=p
        if cmd=='A':
            n,vals=args
            kinds=k.schematypes()[n]
            fields=b''.join(X(f'{a:b}'.encode() if t==86 else k.encode(a)) for t,a in zip(kinds,vals))
            row=b'A'+I(n)+I(len(vals))+fields
        elif cmd=='M': row=b'M'+I(visit(args[0]))+I(visit(args[1]))
        elif cmd=='G': row=b'G'+I(visit(args[0]))+I(args[1])
        else: raise ValueError('Undischarged premise')
        row+=X(k.encode(end))
        memo[id(p)]=len(rows); rows.append(row)
        return len(rows)-1
    visit(proof)
    return b''.join(rows)
def reflexivity():
    x=k.v(0); atom=(20,x,x); end=(26,atom)
    raw=k.tr(atom,())
    a=raw[1]; b=a[1]
    # Witness the two value slots by the free variable x.
    a1=k.instance(a,x)
    b1=a1[1]
    eq=ax(5,x)
    proof=and_intro(eq,and_intro(eq,eq))
    assert proof[0]==k.lower(k.instance(b1,x))
    proof=exists_intro(k.lower(b1),x,proof)
    proof=exists_intro(k.lower(a),x,proof)
    proof=gen(proof,0)
    assert proof[0]==k.lower(k.tr(end,()))
    return base(end,wire(proof)),end

def comparison(i,j):
    x,y=k.num(i),k.num(j)
    end=(21,x,y)
    return b'3'+X(k.encode(end))+X(k.encode(x))+X(k.encode(y)),end

def tail_word(baseproof,template,cutoff,budget):
    """Use a base proof of forall x (cutoff < x -> template(x))."""
    term=k.num(budget)
    goal=k.instance(template,term)
    word,guard=comparison(cutoff,budget)
    condition=(23,guard,goal)
    return mp(spec(term,baseproof,condition),word,goal)
