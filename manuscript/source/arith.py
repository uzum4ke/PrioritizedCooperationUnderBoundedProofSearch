"""Arithmetic graph printer. Named meta-variables disappear in the de Bruijn wire.
The output is an exact acyclic description. Nword is the Horner numeral of a
sentinel-coded word and supports finite slice expansion even for huge outputs.
"""
from functools import lru_cache
from itertools import count
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json, gzip

import assembly

# Nodes are inert: a literal byte string, a concatenation, or the numeral of a child word.
nodes=[]
intern={}
def node(tag,data):
    key=(tag,data)
    if key not in intern:
        intern[key]=len(nodes)
        nodes.append(key)
    return intern[key]
def lit(w): return node('b',w)
def join(*v):
    if len(v)==1: return v[0]
    return node('c',tuple(v))
def wordnumer(w): return node('n',w)
def natlit(n):
    if n==0: return lit(b'1')
    return lit(b'34221'*n.bit_length()+b'1'+b''.join(b'21' if b=='1' else b'1' for b in bin(n)[2:]))
@lru_cache(None)
def stat(i):
    tag,d=nodes[i]
    if tag=='b': return len(d),sum(x.bit_count() for x in d)
    if tag=='c':
        s=[stat(x) for x in d]
        return sum(x for x,y in s),sum(y for x,y in s)
    length,ones=stat(d)
    bitcount=1+8*length
    n1=1+ones
    # All digit leaves contain '1', with an extra '2' for each one-bit.
    return (5*bitcount+1+bitcount+n1,
            sum(x.bit_count() for x in b'34221')*bitcount+
            49 .bit_count()*(1+bitcount)+50 .bit_count()*n1)

def pieces(i):
    tag,d=nodes[i]
    if tag=='b':
        yield d
    elif tag=='c':
        for x in d: yield from pieces(x)
    else:
        m=1+8*stat(d)[0]
        while m:
            take=min(4096,m)
            yield b'34221'*take
            m-=take
        yield b'121'
        mp=[b''.join(b'21' if z=='1' else b'1' for z in f'{b:08b}') for b in range(256)]
        for block in pieces(d):
            if block: yield b''.join(mp[b] for b in block)
def materialize(i): return b''.join(pieces(i))

def save_names(path,roots):
    seen={}
    out=[]
    def add(i):
        if i not in seen:
            t,d=nodes[i]
            if t=='b': arg=d.decode('ascii')
            elif t=='n': arg=add(d)
            else: arg=[add(x) for x in d]
            seen[i]=len(out)
            out.append([t,arg])
        return seen[i]
    root={k:add(v) for k,v in roots.items()}
    doc={'format':'PA-wire-1','nodes':out,'roots':root,'lengths':{k:stat(v)[0] for k,v in roots.items()}}
    data=json.dumps(doc,separators=(',',':')).encode()
    Path(path).write_bytes(gzip.compress(data,mtime=0))
    return doc['lengths'],sha256(data).hexdigest()

# Arithmetic expression builders. All relation bodies use the surface tags with ordinary arithmetic terms.
ids=count()
def var(): return ('v',next(ids))
def nb(n): return ('raw',natlit(n))
def wn(w): return ('raw',wordnumer(w))
def op(tag,*args): return (tag,*args)
def plus(a,b): return op('3',a,b)
def times(a,b): return op('4',a,b)
def su(a): return op('2',a)
def eq(a,b): return op('0',a,b)
def lt(a,b): return op('1',a,b)
def imp(a,b): return op('3',a,b)
def AND(*xs):
    a=xs[-1]
    for v in reversed(xs[:-1]): a=op('4',v,a)
    return a
def OR(*xs):
    if not xs: return op('2')
    a=xs[-1]
    for v in reversed(xs[:-1]): a=op('5',v,a)
    return a
def ne(a,b): return imp(eq(a,b),op('2'))
def quant(tag,n,f):
    vs=[var() for _ in range(n)]
    b=f(*vs)
    for v in reversed(vs): b=(tag,v,b)
    return b
def ex(n,f): return quant('E',n,f)
def allq(n,f): return quant('A',n,f)
def bounded(n,f): return allq(1,lambda i:imp(lt(i,n),f(i)))
def encoded(t,free,sub=None):
    ts=('','', 'T','TT','TT','TT','T','T','TT','T','TT','T','TTTT')
    fs=('TT','TT','','FF','FF','FF','F','F')
    def walk(t,vs,sort,depth):
        k=t[0]
        if k=='raw':
            assert sort=='T'
            return t[1]
        if k=='v':
            assert sort=='T'
            idx=vs.index(t)
            if sub is not None:
                if idx==depth: return sub
                if idx>depth: idx-=1
            return lit(b'0'+format(idx,'b').encode()+b'.')
        if k in ('A','E'):
            assert sort=='F'
            return join(lit(b'6' if k=='A' else b'7'),walk(t[2],(t[1],)+vs,'F',depth+1))
        kinds=(ts if sort=='T' else fs)[int(k,16)]
        assert len(kinds)==len(t)-1 and (sort!='T' or k!='0')
        return join(lit(k.encode()),*(walk(x,vs,s,depth) for x,s in zip(t[1:],kinds)))
    return walk(t,tuple(free),'F',0)

# Pairing is injective because n^2 <= n^2+x < (n+1)^2 for 0<=x<=n.
def pair(x,y):
    n=plus(x,y)
    return plus(times(n,n),x)
def N(x): return times(nb(4),x)
def W(x): return su(N(x))
def append(x,y): return plus(N(pair(x,y)),nb(3))
def tup(*xs):
    a=nb(2)
    for x in xs: a=append(a,x)
    return a
def tuplebind(xs,f):
    def loop(i,a):
        if i==len(xs): return f(a)
        return ex(1,lambda z:AND(eq(z,append(a,xs[i])),loop(i+1,z)))
    return loop(0,nb(2))
def beta(A,B,i,x):
    d=su(times(su(i),B))
    return ex(1,lambda q:AND(eq(A,plus(times(q,d),x)),lt(x,d)))
def atb(A,B,i,f):
    return ex(1,lambda x:AND(beta(A,B,i,x),f(x)))
def powers(b,n,y):
    return ex(2,lambda A,B:AND(beta(A,B,nb(0),nb(1)),beta(A,B,n,y),
       bounded(n,lambda i:atb(A,B,i,lambda x:beta(A,B,su(i),times(x,b))))))
def quot(x,d,q):
    return OR(AND(eq(d,nb(0)),eq(q,nb(0))),ex(1,lambda r:AND(lt(r,d),eq(x,plus(times(q,d),r)))))
def remainder(x,d,r):
    return OR(AND(eq(d,nb(0)),eq(r,nb(0))),ex(1,lambda q:AND(lt(r,d),eq(x,plus(times(q,d),r)))))
def tupview(t,l,A,B):
    return AND(beta(A,B,nb(0),nb(2)),beta(A,B,l,t),
        bounded(l,lambda i:atb(A,B,i,lambda p:ex(1,lambda v:beta(A,B,su(i),append(p,v))))))
def withtuple(t,f):
    return ex(3,lambda n,A,B:AND(tupview(t,n,A,B),f(n,A,B)))
def member(A,B,i,v):
    return atb(A,B,i,lambda p:beta(A,B,su(i),append(p,v)))
def tupat(t,i,v):
    return withtuple(t,lambda n,A,B:OR(AND(lt(i,n),member(A,B,i,v)),
                                     AND(lt(n,su(i)),eq(v,nb(0)))))
def idxmap(z,n,f):
    return ex(2,lambda A,B:AND(tupview(z,n,A,B),
        bounded(n,lambda i:ex(1,lambda v:AND(member(A,B,i,v),f(i,v))))))
def setreg(t,i,v,z):
    return withtuple(t,lambda n,A,B:ex(1,lambda m:AND(
        OR(AND(lt(i,n),eq(m,n)),AND(lt(n,su(i)),eq(m,su(i)))),
        idxmap(z,m,lambda j,b:OR(AND(eq(i,j),eq(b,v)),
            AND(ne(i,j),OR(AND(lt(j,n),member(A,B,j,b)),AND(lt(n,su(j)),eq(b,nb(0))))))))))
def wordview(s,l,p):
    # p=256^l and the leading base-256 digit is exactly 1.
    return AND(powers(nb(256),l,p),lt(su(s),su(plus(p,p))),lt(p,su(s)))
def withword(t,f):
    return ex(3,lambda w,l,p:AND(eq(t,W(w)),wordview(w,l,p),f(w,l,p)))
def byteat(w,n,i,b):
    return ex(3,lambda j,p,q:AND(eq(n,su(plus(i,j))),powers(nb(256),j,p),quot(w,p,q),remainder(q,nb(256),b)))
def minterm(a,b,z):
    return OR(AND(lt(a,su(b)),eq(a,z)),AND(lt(b,a),eq(b,z)))
def clip(n,a,b,f):
    return ex(3,lambda i,j,m:AND(minterm(n,a,i),minterm(n,b,j),
        OR(AND(lt(i,su(j)),eq(j,plus(i,m))),AND(lt(j,i),eq(m,nb(0)))),f(i,m)))
def arithmetic(op,x,y,z,h):
    zero=nb(0)
    if op=='MOV': return eq(h,x)
    if op=='TUP': return eq(h,nb(2))
    if op=='EXT': return eq(h,append(x,y))
    if op=='EQ': return OR(AND(eq(x,y),eq(h,N(nb(1)))),AND(ne(x,y),eq(h,zero)))
    if op=='NOT': return OR(AND(eq(x,zero),eq(h,N(nb(1)))),AND(ne(x,zero),eq(h,zero)))
    if op in ('ADD','MUL','SUB','DIV','REM','LT'):
        def calc(a,b,c):
            if op=='ADD': return eq(c,plus(a,b))
            if op=='MUL': return eq(c,times(a,b))
            if op=='DIV': return quot(a,b,c)
            if op=='REM': return remainder(a,b,c)
            if op=='LT': return OR(AND(lt(a,b),eq(c,nb(1))),AND(lt(b,su(a)),eq(c,zero)))
            return OR(eq(a,plus(b,c)),AND(lt(a,b),eq(c,zero)))
        return ex(3,lambda a,b,c:AND(eq(x,N(a)),eq(y,N(b)),eq(h,N(c)),calc(a,b,c)))
    if op=='SIZE':
        return OR(withword(x,lambda w,l,p:eq(h,N(l))),withtuple(x,lambda n,A,B:eq(h,N(n))))
    if op=='AT':
        return ex(1,lambda i:AND(eq(y,N(i)),OR(tupat(x,i,h),withword(x,lambda w,l,p:OR(
              AND(lt(l,su(i)),eq(h,zero)),ex(1,lambda b:AND(byteat(w,l,i,b),eq(h,N(b)))))))))
    if op=='CAT':
        a=withword(x,lambda w,n,p:withword(y,lambda u,m,q:ex(1,lambda data:AND(
            eq(u,plus(q,data)),eq(h,W(plus(times(w,q),data)))))))
        b=withtuple(x,lambda n,A,B:withtuple(y,lambda m,C,D:idxmap(h,plus(n,m),lambda i,v:OR(
            AND(lt(i,n),member(A,B,i,v)),ex(1,lambda j:AND(eq(i,plus(n,j)),member(C,D,j,v)))))))
        return OR(a,b)
    if op=='PUT':
        return ex(1,lambda i:AND(eq(y,N(i)),withtuple(x,lambda n,A,B:OR(AND(lt(n,su(i)),eq(h,x)),
            AND(lt(i,n),idxmap(h,n,lambda j,v:OR(AND(eq(i,j),eq(v,z)),AND(ne(i,j),member(A,B,j,v)))))))))
    if op=='CUT':
        words=withword(x,lambda w,n,p:ex(2,lambda a,b:AND(eq(y,N(a)),eq(z,N(b)),clip(n,a,b,lambda i,m:
            withword(h,lambda u,l,q:AND(eq(l,m),bounded(m,lambda j:ex(1,lambda v:AND(byteat(w,n,plus(i,j),v),byteat(u,m,j,v))))))))))
        seq=withtuple(x,lambda n,A,B:ex(2,lambda a,b:AND(eq(y,N(a)),eq(z,N(b)),clip(n,a,b,lambda i,m:
            idxmap(h,m,lambda j,v:member(A,B,plus(i,j),v))))))
        return OR(words,seq)
    if op=='BYTE':
        return ex(1,lambda a:AND(eq(x,N(a)),OR(AND(lt(a,nb(256)),eq(h,W(plus(nb(256),a)))),
            AND(lt(nb(255),a),eq(h,W(nb(1)))))))
    if op=='WN': return ex(1,lambda a:AND(eq(x,W(a)),eq(h,N(a))))
    if op in ('NW','VALID'):
        def value(a):
            valid=ex(2,lambda l,p:wordview(a,l,p))
            if op=='VALID':
                return OR(AND(valid,eq(h,N(nb(1)))),AND(imp(valid,opfalse()),eq(h,zero)))
            return OR(AND(valid,eq(h,W(a))),AND(imp(valid,opfalse()),eq(h,W(nb(1)))))
        return ex(1,lambda a:AND(eq(x,N(a)),value(a)))
    if op=='POW':
        return ex(2,lambda a,b:AND(eq(x,N(a)),eq(h,N(b)),powers(nb(2),a,b)))
    if op=='BITS':
        return ex(2,lambda a,n:AND(eq(x,N(a)),eq(h,N(n)),OR(AND(eq(a,zero),eq(n,zero)),
              ex(2,lambda m,p:AND(eq(n,su(m)),powers(nb(2),m,p),lt(p,su(a)),lt(a,plus(p,p)))))))
    raise ValueError(op)
def opfalse(): return op('2')

class Machine:
    def __init__(self, roots):
        self.a=assembly.Assembler(roots)
        self.h=max(v.bit_length() for r in self.a.code for v in r)
        # Assemble from high address to low in blocks; the first field occupies the low bits.
        block=0; acc=[]
        data=[x for row in self.a.code for x in row]
        for i in range(0,len(data),64):
            chunk=data[i:i+64]
            acc.append(sum(x<<(self.h*j) for j,x in enumerate(chunk)).to_bytes(8*self.h,'little'))
        self.p=int.from_bytes(b''.join(acc),'little')
        self.pwire=big_num(self.p)
    def lookup(self,p,pc,fn):
        length=len(self.a.code)
        h=self.h
        def extract(v,i,fs):
            if i==5: return fn(*fs)
            return ex(2,lambda q,r:AND(eq(v,plus(times(nb(1<<h),q),r)),lt(r,nb(1<<h)),extract(q,i+1,fs+[r])))
        return AND(lt(pc,nb(length)),ex(2,lambda power,block:AND(powers(nb(2),times(pc,nb(5*h)),power),
               quot(p,power,block),extract(block,0,[]))))
    def relation(self,entry,args,y):
        def step(p,pc,regs,stk,np,nr,ns):
            def onrow(o,d,a,b,c):
                def opc(k): return eq(o,nb(assembly.OPS.index(k)))
                simple=[]
                for name in assembly.OPS:
                    if name not in ('J','Z','RET','CALL','K'):
                        simple.append((name,opc(name)))
                const=OR(*(AND(eq(a,nb(i)),eq(vout,nb(4*q) if isinstance(q,int) else W(nb(int.from_bytes(b'\1'+q,'big'))))) for i,q in enumerate(self.a.pool)))
                local=ex(3,lambda x,y,z:AND(tupat(regs,a,x),tupat(regs,b,y),tupat(regs,c,z),
                    OR(*(AND(test,arithmetic(name,x,y,z,vout)) for name,test in simple))))
                normal=AND(eq(np,su(pc)),eq(stk,ns),setreg(regs,d,vout,nr),OR(AND(opc('K'),const),local))
                jump=AND(eq(nr,regs),eq(ns,stk),OR(AND(opc('J'),eq(np,d)),
                     AND(opc('Z'),ex(1,lambda v:AND(tupat(regs,d,v),OR(AND(eq(v,nb(0)),eq(np,a)),AND(ne(v,nb(0)),eq(np,su(pc)))))))))
                call=AND(opc('CALL'),eq(np,a),tupat(regs,b,nr),eq(ns,su(pair(stk,pair(su(pc),pair(regs,d))))))
                ret=AND(opc('RET'),tupat(regs,d,vout),OR(AND(eq(stk,nb(0)),eq(np,nb(len(self.a.code))),eq(nr,vout),eq(ns,nb(0))),
                    ex(2,lambda saved,dest:AND(eq(stk,su(pair(ns,pair(np,pair(saved,dest))))),setreg(saved,dest,vout,nr)))))
                return OR(normal,jump,call,ret)
            vout=var()
            return ('E',vout,self.lookup(p,pc,onrow))
        def run(p,env):
            def tableau(n,A,B):
                def entryat(i,offset,v): return beta(A,B,plus(times(nb(3),i),nb(offset)),v)
                def edge(i):
                    return ex(6,lambda a,b,c,d,e,f:AND(entryat(i,0,a),entryat(i,1,b),entryat(i,2,c),
                        entryat(su(i),0,d),entryat(su(i),1,e),entryat(su(i),2,f),step(p,a,b,c,d,e,f)))
                return AND(entryat(nb(0),0,nb(self.a.entries[entry])),entryat(nb(0),1,env),entryat(nb(0),2,nb(0)),
                    bounded(n,edge),entryat(n,0,nb(len(self.a.code))),entryat(n,1,y),entryat(n,2,nb(0)))
            return ex(3,tableau)
        return ex(1,lambda p:AND(eq(p,('raw',self.pwire)),tuplebind(args,lambda env:run(p,env))))

def big_num(n):
    if n.bit_length()<4096: return natlit(n)
    bs=n.bit_length()
    # The compiler inserts the exact canonical numeral, chunked for sharing.
    prefix=lit(b'34221'*1024)
    chunks=[prefix]*(bs//1024)+[lit(b'34221'*(bs%1024)+b'1')]
    raw=n.to_bytes((bs+7)//8,'big')
    maps=[b''.join(b'21' if z=='1' else b'1' for z in f'{b:08b}') for b in range(256)]
    chunks.append(lit(b''.join(b'21' if z=='1' else b'1' for z in bin(raw[0])[2:])))
    for i in range(1,len(raw),512):
        chunks.append(lit(b''.join(maps[b] for b in raw[i:i+512])))
    return join(*chunks)
