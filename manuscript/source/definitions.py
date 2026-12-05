"""Frozen first-order programs. The reference compiler reads function definitions only.
Values are natural numbers, byte strings, and finite tuples. A failed parse returns ().
Every natural-number subtraction in this file is truncated by the source language.
"""
from runtime import size, at, cut, cat, put, onebyte, wordnum, numword, validword, exp2, bits, div, rem, minus

def additem(xs, x):
    return cat(xs,(x,))

def oneof(x,xs):
    for i in range(size(xs)):
        if at(xs,i)==x:
            return 1
    return 0

def reverse(xs):
    out=()
    for i in range(size(xs)):
        out=additem(out,at(xs,minus(size(xs),i+1)))
    return out

def sep(w,p,b):
    for i in range(minus(size(w),p)):
        if at(w,p+i)==b:
            return p+i
    return size(w)

def digitname(n,base):
    out=b""
    alphabet=b"0123456789abcdef"
    while n>0:
        out=cat(onebyte(at(alphabet,rem(n,base))),out)
        n=div(n,base)
    if size(out)==0:
        return b"0"
    return out

def digit(c):
    if 48<=c and c<=57:
        return minus(c,48)
    if 97<=c and c<=102:
        return minus(c,87)
    return 16

def decimal(w):
    n=0
    if size(w)==0:
        return ()
    for i in range(size(w)):
        d=digit(at(w,i))
        if d>=10:
            return ()
        n=10*n+d
    return (n,)

def numfield(w):
    if size(w)==0 or (size(w)>1 and at(w,0)==48):
        return ()
    n=0
    for i in range(size(w)):
        d=digit(at(w,i))
        if d>=2:
            return ()
        n=2*n+d
    return (n,)

def field(w,p,kind):
    q=sep(w,p,46)
    if q==size(w):
        return ()
    chunk=cut(w,p,q)
    if kind==0:
        n=numfield(chunk)
        if n==():
            return ()
        return (q+1,at(n,0))
    if rem(size(chunk),2)!=0:
        return ()
    out=b""
    for i in range(div(size(chunk),2)):
        a=digit(at(chunk,2*i))
        b=digit(at(chunk,2*i+1))
        if a>=16 or b>=16:
            return ()
        out=cat(out,onebyte(16*a+b))
    return (q+1,out)

def tags():
    return b"0123456789abc"

def shape(n):
    forms=(b"",b"",b"T",b"TT",b"TT",b"TT",b"T",b"T",b"TT",b"T",b"TT",b"T",b"TTTT")
    if n<13:
        return at(forms,n)
    return at((b"TT",b"TT",b"",b"FF",b"FF",b"FF",b"F",b"F"),minus(n,20))

def v(i):
    return (0,i)

def num(n):
    t=(1,)
    for j in range(bits(n)):
        b=rem(div(n,exp2(minus(bits(n),j+1))),2)
        d=(1,)
        if b==1:
            d=(2,(1,))
        t=(3,(4,(2,(2,(1,))),t),d)
    return t

def numer(t):
    n=0
    place=1
    while t!=(1,):
        if at(t,0)!=3 or at(at(t,1),0)!=4 or at(at(t,1),1)!=(2,(2,(1,))):
            return ()
        d=at(t,2)
        if d==(2,(1,)):
            n=n+place
        elif d!=(1,):
            return ()
        if at(at(t,1),2)==(1,) and d==(1,):
            return ()
        t=at(at(t,1),2)
        place=2*place
    return (n,)

def encode(t):
    n=at(t,0)
    if n==0:
        return cat(b"0",cat(digitname(at(t,1),2),b"."))
    if n==30 or n==31:
        return cat(b"?",cat(digitname(at(t,1),2),b"."))
    j=n
    if n>=20:
        j=minus(n,20)
    out=onebyte(at(tags(),j))
    for k in range(minus(size(t),1)):
        out=cat(out,encode(at(t,k+1)))
    return out

def shift(t,by,depth):
    n=at(t,0)
    if n==0:
        i=at(t,1)
        if i>=depth:
            return v(i+by)
        return t
    if n>=30:
        return t
    out=(n,)
    for j in range(minus(size(t),1)):
        out=additem(out,shift(at(t,j+1),by,depth+(n==26 or n==27)))
    return out

def plug(t,args,depth):
    n=at(t,0)
    if n>=30:
        return shift(at(args,at(t,1)),depth,0)
    if n==0:
        return t
    out=(n,)
    for j in range(minus(size(t),1)):
        out=additem(out,plug(at(t,j+1),args,depth+(n==26 or n==27)))
    return out

def read(w,p,sort,ds,params,depth):
    if p>=size(w):
        return ()
    c=at(w,p)
    p=p+1
    if c==63 or c==126:
        k=field(w,p,0)
        if k==():
            return ()
        p=at(k,0)
        j=at(k,1)
        if c==63:
            if j>=size(params) or at(params,j)!=sort:
                return ()
            return (p,(30+(sort==70),j))
        if j>=size(ds):
            return ()
        decl=at(ds,j)
        if at(decl,0)!=sort:
            return ()
        args=()
        for i in range(size(at(decl,1))):
            z=read(w,p,at(at(decl,1),i),ds,params,depth)
            if z==():
                return ()
            p=at(z,0)
            args=additem(args,at(z,1))
        return (p,plug(shift(at(decl,2),depth,0),args,0))
    j=digit(c)
    if (sort==70 and j>=8) or (sort==84 and j>=13):
        return ()
    n=j+20*(sort==70)
    if n==0:
        k=field(w,p,0)
        if k==():
            return ()
        return (at(k,0),v(at(k,1)))
    out=(n,)
    kinds=shape(n)
    for i in range(size(kinds)):
        child=read(w,p,at(kinds,i),ds,params,depth+(n==26 or n==27))
        if child==():
            return ()
        p=at(child,0)
        out=additem(out,at(child,1))
    return (p,out)

def tree(w,sort,ds,params):
    a=read(w,0,sort,ds,params,0)
    if a==() or at(a,0)!=size(w):
        return ()
    return at(a,1)

def scope(t):
    n=at(t,0)
    if n==0:
        return at(t,1)+1
    m=0
    for i in range(minus(size(t),1)):
        a=scope(at(t,i+1))
        if a>m:
            m=a
    return minus(m,(n==26 or n==27))

def subst(t,index,term,mode,depth):
    # 0: replace variable without closing its slot. 1: remove slot.
    # 2: abstract selected free variable into a new surrounding binder.
    n=at(t,0)
    if n==0:
        q=at(t,1)
        if q<depth:
            return t
        if q==depth+index:
            if mode==2:
                return v(depth)
            return shift(term,depth,0)
        if mode==2:
            return v(q+1)
        if mode==1 and q>depth+index:
            return v(minus(q,1))
        return t
    out=(n,)
    for i in range(minus(size(t),1)):
        out=additem(out,subst(at(t,i+1),index,term,mode,depth+(n==26 or n==27)))
    return out

def frees(t,i,depth):
    n=at(t,0)
    if n==0:
        return at(t,1)==i+depth
    for j in range(minus(size(t),1)):
        if frees(at(t,j+1),i,depth+(n==26 or n==27)):
            return 1
    return 0

def general(t,i):
    return (26,subst(t,i,(1,),2,0))

def instance(t,arg):
    return subst(t,0,arg,1,0)

def many(t,args,depth):
    # Simultaneous free-slot substitution. Output retains the surrounding binders.
    n=at(t,0)
    if n==0:
        i=at(t,1)
        if i<depth:
            return t
        if minus(i,depth)<size(args):
            return shift(at(args,minus(i,depth)),depth,0)
        return v(minus(i,size(args)))
    out=(n,)
    for j in range(minus(size(t),1)):
        out=additem(out,many(at(t,j+1),args,depth+(n==26 or n==27)))
    return out

def instcode(code,k):
    if not validword(code):
        return 0
    t=tree(numword(code),70,(),b"")
    if t==():
        return 0
    return wordnum(encode(instance(t,num(k))))

def neg(p):
    return (23,p,(22,))

def conj(p,q):
    return neg((23,p,neg(q)))

def lower(t):
    n=at(t,0)
    if n==0:
        return t
    c=(n,)
    for j in range(minus(size(t),1)):
        c=additem(c,lower(at(t,j+1)))
    if n==21:
        a=shift(at(c,1),1,0)
        b=shift(at(c,2),1,0)
        return neg((26,neg((20,(3,a,(2,v(0))),b))))
    if n==24:
        return conj(at(c,1),at(c,2))
    if n==25:
        return (23,neg(at(c,1)),at(c,2))
    if n==27:
        return neg((26,neg(at(c,1))))
    return c

def ordinary(t):
    n=at(t,0)
    if n==0:
        return 1
    if not (n<5 or n==20 or n==22 or n==23 or n==26):
        return 0
    for k in range(minus(size(t),1)):
        if not ordinary(at(t,k+1)):
            return 0
    return 1

def existn(n,t):
    for i in range(n):
        t=(27,t)
    return t

def graph(t,gs):
    # Open value graph: slot 0 is the output; old term variables start at 1.
    n=at(t,0)
    if n==0:
        return (20,v(0),v(at(t,1)+1))
    if n==1:
        return (20,v(0),(1,))
    m=minus(size(t),1)
    args=()
    for i in range(m):
        args=additem(args,v(minus(m,i+1)))
    if n<5:
        body=(20,v(m),cat((n,),args))
    else:
        body=many(tree(at(gs,minus(n,5)),70,(),b""),additem(args,v(m)),0)
    for j in range(m):
        i=minus(m,j+1)
        # Open a child's output slot after moving every original input past all m witnesses and the parent output.
        g=shift(graph(at(t,i+1),gs),m+1,1)
        body=(24,instance(g,at(args,i)),body)
    return existn(m,body)

def tr(t,gs):
    n=at(t,0)
    if n==20 or n==21:
        a=shift(graph(at(t,1),gs),2,1)
        b=shift(graph(at(t,2),gs),2,1)
        return existn(2,(24,instance(a,v(1)),(24,instance(b,v(0)),(n,v(1),v(0)))))
    out=(n,)
    for i in range(minus(size(t),1)):
        out=additem(out,tr(at(t,i+1),gs))
    return out

def schematypes():
    return (b"FF",b"FFF",b"FF",b"VFT",b"VFF",b"T",b"VFTT",b"TT",b"T",b"T",b"TT",b"T",b"TT",b"VF")

def scheme(k,args):
    z=(1,)
    p=at(args,0)
    q=at(args,1)
    r=at(args,2)
    if k==0:
        return (23,p,(23,q,p))
    if k==1:
        return (23,(23,p,(23,q,r)),(23,(23,p,q),(23,p,r)))
    if k==2:
        return (23,(23,neg(q),neg(p)),(23,p,q))
    if k==3:
        return (23,general(q,p),subst(q,p,r,0,0))
    if k==4:
        if frees(q,p,0):
            return ()
        return (23,general((23,q,r),p),(23,q,general(r,p)))
    if k==5:
        return (20,p,p)
    if k==6:
        t=at(args,3)
        return (23,(20,r,t),(23,subst(q,p,r,0,0),subst(q,p,t,0,0)))
    if k==7:
        return (23,(20,(2,p),(2,q)),(20,p,q))
    if k==8:
        return neg((20,(2,p),z))
    if k==9:
        return (20,(3,p,z),p)
    if k==10:
        return (20,(3,p,(2,q)),(2,(3,p,q)))
    if k==11:
        return (20,(4,p,z),z)
    if k==12:
        return (20,(4,p,(2,q)),(3,(4,p,q),p))
    return (23,conj(subst(q,p,z,0,0),general((23,q,subst(q,p,(2,v(p)),0,0)),p)),general(q,p))

def payload(w,target):
    ds=()
    lines=()
    p=0
    while p<size(w):
        kind=at(w,p)
        p=p+1
        if kind==68:
            sort=at(w,p)
            if sort!=70 and sort!=84:
                return 0
            a=field(w,p+1,1)
            if a==():
                return 0
            sig=at(a,1)
            for j in range(size(sig)):
                if at(sig,j)!=70 and at(sig,j)!=84:
                    return 0
            b=field(w,at(a,0),1)
            if b==():
                return 0
            t=tree(at(b,1),sort,ds,sig)
            if t==():
                return 0
            ds=additem(ds,(sort,sig,t))
            p=at(b,0)
        else:
            a=field(w,p,0)
            if a==():
                return 0
            b=field(w,at(a,0),0)
            if b==():
                return 0
            j=at(a,1)
            h=at(b,1)
            p=at(b,0)
            if kind==65:
                if j>=14 or size(at(schematypes(),j))!=h:
                    return 0
                sig=at(schematypes(),j)
                args=()
                for i in range(h):
                    e=field(w,p,1)
                    if e==():
                        return 0
                    p=at(e,0)
                    if at(sig,i)==86:
                        val=numfield(at(e,1))
                        if val==():
                            return 0
                        t=at(val,0)
                    else:
                        t=tree(at(e,1),at(sig,i),ds,b"")
                        if t==() or not ordinary(t):
                            return 0
                    args=additem(args,t)
                expected=scheme(j,args)
            elif kind==77:
                if j>=size(lines) or h>=size(lines):
                    return 0
                imp=at(lines,j)
                if at(imp,0)!=23 or at(imp,1)!=at(lines,h):
                    return 0
                expected=at(imp,2)
            elif kind==71:
                if j>=size(lines):
                    return 0
                expected=general(at(lines,j),h)
            else:
                return 0
            e=field(w,p,1)
            if e==() or expected==():
                return 0
            p=at(e,0)
            actual=tree(at(e,1),70,ds,b"")
            if actual!=expected or not ordinary(actual):
                return 0
            lines=additem(lines,actual)
    return size(lines)>0 and at(lines,minus(size(lines),1))==target

def boxend(vf,phi,k,limit):
    t=limit
    test=(21,(7,v(0)),(2,shift(t,1,0)))
    code=(10,num(wordnum(encode(phi))),shift(num(k),1,0))
    return (27,(24,test,many(vf,(v(0),code),0)))

def cert(w,p,vf,gs,pad):
    start=p
    tag=at(w,p)
    if p>=size(w) or tag<48 or tag>53:
        return ()
    z=field(w,p+1,1)
    if z==():
        return ()
    p=at(z,0)
    raw=at(z,1)
    end=tree(raw,70,(),b"")
    if end==() or scope(end)>0:
        return ()
    if pad and at(end,0)==24:
        count=exp2(size(raw))
        if p+count>size(w):
            return ()
        for i in range(count):
            if at(w,p+i)!=48:
                return ()
        p=p+count
    if tag==48:
        a=field(w,p,1)
        if a==() or not payload(at(a,1),lower(tr(end,gs))):
            return ()
        return (at(a,0),end)
    if tag==49:
        a=cert(w,p,vf,gs,pad)
        if a==() or at(at(a,1),0)!=23 or at(at(a,1),2)!=end:
            return ()
        b=cert(w,at(a,0),vf,gs,pad)
        if b==() or at(b,1)!=at(at(a,1),1):
            return ()
        return (at(b,0),end)
    if tag==53:
        a=cert(w,p,vf,gs,pad)
        if a==():
            return ()
        want=many(vf,(num(wordnum(cut(w,p,at(a,0)))),num(wordnum(encode(at(a,1))))),0)
        if end!=want:
            return ()
        return (at(a,0),end)
    a=field(w,p,1)
    if a==():
        return ()
    p=at(a,0)
    if tag==50:
        term=tree(at(a,1),84,(),b"")
        if term==() or scope(term)>0:
            return ()
        b=cert(w,p,vf,gs,pad)
        if b==() or at(at(b,1),0)!=26 or instance(at(at(b,1),1),term)!=end:
            return ()
        return (at(b,0),end)
    b=field(w,p,1)
    if b==():
        return ()
    p=at(b,0)
    if tag==51:
        x=tree(at(a,1),84,(),b"")
        y=tree(at(b,1),84,(),b"")
        if x==() or y==():
            return ()
        m=numer(x)
        n=numer(y)
        if m==() or n==() or at(m,0)>=at(n,0) or end!=(21,x,y):
            return ()
        return (p,end)
    phi=tree(at(a,1),70,(),b"")
    t=tree(at(b,1),84,(),b"")
    if phi==() or scope(phi)>1 or t==():
        return ()
    kn=numer(t)
    if kn==():
        return ()
    k=at(kn,0)
    c=field(w,p,1)
    if c==():
        return ()
    p=at(c,0)
    ib=at(c,1)
    ins=at(ib,0)
    t=tree(cut(ib,1,size(ib)),84,(),b"")
    if t==() or (ins!=48 and ins!=49):
        return ()
    m=numer(t)
    if m==():
        return ()
    bound=at(m,0)
    term=t
    if ins==49:
        if bound==0:
            return ()
        term=(8,num(k),t)
        bound=div(k,bound)
    child=cert(w,p,vf,gs,pad)
    if child==() or minus(at(child,0),p)>bound or at(child,1)!=instance(phi,num(k)):
        return ()
    if boxend(vf,phi,k,term)!=end:
        return ()
    return (at(child,0),end)

def decode(w,vf,gs,pad):
    a=cert(w,0,vf,gs,pad)
    if a==() or at(a,0)!=size(w):
        return ()
    return at(a,1)

def split(w,c):
    out=()
    p=0
    for i in range(size(w)):
        if at(w,i)==c:
            out=additem(out,cut(w,p,i))
            p=i+1
    return additem(out,cut(w,p,size(w)))

def alpha(c):
    return (65<=c and c<=90) or (97<=c and c<=122) or c==95

def identend(w,p):
    if p>=size(w) or not alpha(at(w,p)):
        return p
    p=p+1
    while p<size(w) and (alpha(at(w,p)) or digit(at(w,p))<10):
        p=p+1
    return p

def ident(w):
    return size(w)>0 and identend(w,0)==size(w)

def validid(w,menu):
    reserved=b"False None True and as assert async await break class continue def del elif else except finally for from global if import in is lambda nonlocal not or pass raise return try while with yield opp opp_source proof_search"
    return ident(w) and not oneof(w,split(reserved,32)) and not oneof(w,menu)

def white(w,p):
    while p<size(w) and (at(w,p)==32 or at(w,p)==9):
        p=p+1
    return p

def prefix(w,p,s):
    return cut(w,p,p+size(s))==s

def blanks(w,p):
    return p==size(w) or prefix(w,p,b"#")

def validtext(w):
    p=0
    while p<size(w):
        c=at(w,p)
        p=p+1
        if c==0:
            return 0
        if c>=128:
            n=0
            lo=128
            hi=191
            if 194<=c and c<=223:
                n=1
            elif 224<=c and c<=239:
                n=2
                if c==224:
                    lo=160
                if c==237:
                    hi=159
            elif 240<=c and c<=244:
                n=3
                if c==240:
                    lo=144
                if c==244:
                    hi=143
            else:
                return 0
            for j in range(n):
                if p>=size(w) or at(w,p)<lo or at(w,p)>hi:
                    return 0
                p=p+1
                lo=128
                hi=191
    return 1

def numbertag(a):
    if not prefix(a,0,b"act_"):
        return 0
    w=cut(a,4,size(a))
    n=decimal(w)
    if n==() or at(n,0)==0 or digitname(at(n,0),10)!=w:
        return 0
    return at(n,0)

def menugood(m):
    if size(m)==0:
        return 0
    bench=size(m)<=4
    for i in range(size(m)):
        a=at(m,i)
        if oneof(a,cut(m,0,i)):
            return 0
        if not oneof(a,cut((b"C",b"D",b"E",b"F"),0,size(m))):
            bench=0
    if bench:
        return 1
    for i in range(size(m)):
        n=numbertag(at(m,i))
        if n==0 or n>size(m):
            return 0
    return 1

def menucode(m):
    # Delimit immutable identifier tokens with LF; no token contains LF.
    w=b""
    for i in range(size(m)):
        w=cat(w,cat(at(m,i),b"\n"))
    return wordnum(w)

def getmenu(n):
    if not validword(n):
        return ()
    a=split(numword(n),10)
    if at(a,minus(size(a),1))!=b"":
        return ()
    m=cut(a,0,minus(size(a),1))
    if not menugood(m):
        return ()
    return m

def aid(a):
    if a==b"C":
        return 1
    if a==b"D":
        return 2
    if a==b"E":
        return 3
    if a==b"F":
        return 4
    return numbertag(a)

def ladder(k,m):
    out=b"def L_k(opp_source):\n    menu = ("
    for i in range(size(m)):
        if i>0:
            out=cat(out,b", ")
        out=cat(out,cat(b"'",cat(at(m,i),b"'")))
    if size(m)==1:
        out=cat(out,b",")
    out=cat(out,b")\n    possible = ret(opp_source, menu)\n    for a in menu[:-1]:\n        if a in possible:\n            if search(")
    return cat(out,cat(digitname(k,10),b", opp_source, joint('L_k', a)):\n                return a\n    return menu[-1]\n"))

def ladread(w):
    rows=split(w,10)
    if size(rows)!=9:
        return ()
    row=at(rows,1)
    if not prefix(row,0,b"    menu = (") or at(row,minus(size(row),1))!=41:
        return ()
    m=()
    p=12
    while p<minus(size(row),1):
        if at(row,p)!=39:
            return ()
        q=sep(row,p+1,39)
        if q==size(row):
            return ()
        m=additem(m,cut(row,p+1,q))
        p=q+1
        if prefix(row,p,b", "):
            p=p+2
        elif prefix(row,p,b","):
            p=p+1
    if not menugood(m):
        return ()
    line=at(rows,5)
    pre=b"            if search("
    if not prefix(line,0,pre):
        return ()
    z=decimal(cut(line,size(pre),sep(line,size(pre),44)))
    if z==() or ladder(at(z,0),m)!=w:
        return ()
    return (at(z,0),m)

def other(name,a):
    return cat(b"opp(",cat(name,cat(b".source) == ",a)))

def own(name,a):
    return cat(name,cat(b"(opp.source) == ",a))

def jointstr(name,a):
    return cat(b"(",cat(own(name,a),cat(b") and (",cat(other(name,a),b")"))))

def spaces(n):
    w=b""
    for i in range(n):
        w=cat(w,b" ")
    return w

def headname(w):
    if not prefix(w,0,b"def "):
        return b""
    p=identend(w,4)
    if cut(w,p,size(w))!=b"(opp_source):":
        return b""
    return cut(w,4,p)

def canonask(w,name):
    pre=b"if proof_search("
    if not prefix(w,0,pre):
        return ()
    q=sep(w,size(pre),44)
    digits=cut(w,size(pre),q)
    n=decimal(digits)
    if n==() or digitname(at(n,0),10)!=digits:
        return ()
    mid=cat(b', opp_source, "opp(',cat(name,b'.source) == '))
    k=q+size(mid)
    if not prefix(w,q,mid) or k+3>size(w) or cut(w,minus(size(w),3),size(w))!=b'"):':
        return ()
    a=cut(w,k,minus(size(w),3))
    if not ident(a):
        return ()
    return (at(n,0),a)

def beta(s):
    if not validword(s):
        return 0
    w=numword(s)
    l=ladread(w)
    if l!=():
        return at(l,0)
    rows=split(w,10)
    if size(rows)<2 or not validtext(w):
        return 0
    n=headname(at(rows,0))
    if not validid(n,()) or not prefix(at(rows,1),0,b"    "):
        return 0
    q=canonask(cut(at(rows,1),4,size(at(rows,1))),n)
    if q==():
        return 0
    return at(q,0)

def rawleaf(w,m):
    if not prefix(w,0,b"return") or white(w,6)==6:
        return b""
    p=white(w,6)
    q=identend(w,p)
    a=cut(w,p,q)
    if not oneof(a,m) or not blanks(w,white(w,q)):
        return b""
    return a

def token(w,p,s):
    p=white(w,p)
    if not prefix(w,p,s):
        return ()
    return (white(w,p+size(s)),)

def rawguard(w):
    if not prefix(w,0,b"if") or white(w,2)==2:
        return ()
    a=token(w,2,b"proof_search")
    if a==():
        return ()
    a=token(w,at(a,0),b"(")
    if a==():
        return ()
    p=at(a,0)
    q=p
    while q<size(w) and digit(at(w,q))<10:
        q=q+1
    n=decimal(cut(w,p,q))
    if n==():
        return ()
    p=q
    for i in range(3):
        a=token(w,p,at((b",",b"opp_source",b","),i))
        if a==():
            return ()
        p=at(a,0)
    mark=at(w,p)
    if mark!=34 and mark!=39:
        return ()
    q=p+1
    while q<size(w) and at(w,q)!=mark:
        if at(w,q)==92:
            q=q+1
        q=q+1
    if q>=size(w):
        return ()
    h=cut(w,p+1,q)
    a=token(w,q+1,b")")
    if a==():
        return ()
    a=token(w,at(a,0),b":")
    if a==():
        return ()
    return (at(n,0),h,cut(w,at(a,0),size(w)))

def normrows(w,m,raw):
    if not validtext(w):
        return ()
    if raw:
        out=b""
        for i in range(size(w)):
            if at(w,i)!=13 or at(w,i+1)!=10:
                out=cat(out,onebyte(at(w,i)))
        w=out
    rows=split(w,10)
    if not raw and (size(rows)<3 or at(rows,minus(size(rows),1))!=b""):
        return ()
    name=b""
    ops=()
    lev=(0,)
    for i in range(size(rows)):
        line=at(rows,i)
        p=white(line,0)
        s=cut(line,p,size(line))
        if raw and blanks(s,0):
            continue
        if not raw and i+1==size(rows):
            break
        if name==b"":
            if p!=0:
                return ()
            if not raw:
                name=headname(s)
                end=size(s)
            else:
                if not prefix(s,0,b"def") or white(s,3)==3:
                    return ()
                a=white(s,3)
                b=identend(s,a)
                name=cut(s,a,b)
                end=b
                for j in range(4):
                    tok=token(s,end,at((b"(",b"opp_source",b")",b":"),j))
                    if tok==():
                        return ()
                    end=at(tok,0)
            if not validid(name,m):
                return ()
            if raw and not blanks(s,end):
                a=rawleaf(cut(s,end,size(s)),m)
                if a==b"":
                    return ()
                ops=additem(ops,(1,0,a))
            continue
        if raw:
            col=0
            for j in range(p):
                if at(line,j)==9:
                    col=8*(div(col,8)+1)
                else:
                    col=col+1
            if col==0:
                return ()
            if col>at(lev,minus(size(lev),1)):
                lev=additem(lev,col)
            else:
                while col<at(lev,minus(size(lev),1)):
                    lev=cut(lev,0,minus(size(lev),1))
                if col!=at(lev,minus(size(lev),1)):
                    return ()
            depth=minus(size(lev),1)
            a=rawleaf(s,m)
            if a!=b"":
                ops=additem(ops,(depth,0,a))
                continue
            g=rawguard(s)
            if g!=():
                ops=additem(ops,(depth,1,at(g,0),at(g,1)))
                tail=at(g,2)
            else:
                if not prefix(s,0,b"else"):
                    return ()
                hit=token(s,4,b":")
                if hit==():
                    return ()
                tail=cut(s,at(hit,0),size(s))
                ops=additem(ops,(depth,2))
            if not blanks(tail,0):
                a=rawleaf(tail,m)
                if a==b"":
                    return ()
                ops=additem(ops,(depth+1,0,a))
        else:
            depth=div(p,4)
            if cut(line,0,p)!=spaces(4*depth):
                return ()
            if prefix(s,0,b"return ") and oneof(cut(s,7,size(s)),m):
                ops=additem(ops,(depth,0,cut(s,7,size(s))))
            elif s==b"else:":
                ops=additem(ops,(depth,2))
            else:
                g=canonask(s,name)
                if g==() or not oneof(at(g,1),m):
                    return ()
                ops=additem(ops,(depth,1,at(g,0),other(name,at(g,1))))
    if name==b"":
        return ()
    return (name,ops)

def parsetree(w,m,raw):
    d=normrows(w,m,raw)
    if d==():
        return ()
    ops=at(d,1)
    todo=((1,0),)
    code=()
    for i in range(size(ops)):
        op=at(ops,i)
        if todo==():
            return ()
        job=at(todo,minus(size(todo),1))
        todo=cut(todo,0,minus(size(todo),1))
        level=at(job,0)
        if at(op,0)!=level:
            return ()
        kind=at(op,1)
        if at(job,1)>0:
            if kind!=2:
                return ()
            j=minus(at(job,1),1)
            code=put(code,j,additem(at(code,j),size(code)))
            todo=additem(todo,(level+1,0))
        elif kind==0:
            code=additem(code,(0,at(op,2)))
        elif kind==1:
            j=size(code)
            code=additem(code,(1,at(op,2),at(op,3)))
            todo=additem(additem(todo,(level,j+1)),(level+1,0))
        else:
            return ()
    if todo!=():
        return ()
    return (at(d,0),code)

def treeview(w,m):
    p=parsetree(w,m,0)
    if p==():
        p=parsetree(w,m,1)
    return p

def good(mc,i,k,t):
    m=getmenu(mc)
    if i==0 or i>=size(m) or not validword(t):
        return 0
    p=parsetree(numword(t),m,0)
    if p==():
        return 0
    c=at(p,1)
    a=at(m,minus(i,1))
    h=at(c,0)
    if at(h,0)!=1 or at(h,1)!=k or at(h,2)!=other(at(p,0),a) or at(h,3)!=2 or at(c,1)!=(0,a):
        return 0
    for j in range(size(c)):
        s=at(c,j)
        if at(s,0)==1 and at(s,1)!=k:
            return 0
        if j>=2 and at(s,0)==0 and not oneof(at(s,1),cut(m,i,size(m))):
            return 0
    return 1

def name(w):
    p=0
    t=num(1)
    while p<size(w):
        isd=digit(at(w,p))<10
        q=p+1
        while q<size(w) and (digit(at(w,q))<10)==isd:
            q=q+1
        a=cut(w,p,q)
        if isd and (size(a)==1 or at(a,0)!=48):
            u=(6,num(at(decimal(a),0)))
        else:
            u=num(wordnum(a))
        t=(5,t,u)
        p=q
    return t

def teval(t):
    n=at(t,0)
    if n==1:
        return 0
    xs=()
    for j in range(minus(size(t),1)):
        xs=additem(xs,teval(at(t,j+1)))
    a=at(xs,0)
    b=at(xs,1)
    if n==2:
        return a+1
    if n==3:
        return a+b
    if n==4:
        return a*b
    if n==5:
        if not validword(a) or not validword(b):
            return 0
        return wordnum(cat(numword(a),numword(b)))
    if n==6:
        return wordnum(digitname(a,10))
    if n==7:
        return size(numword(a))
    if n==8:
        return div(a,b)
    if n==9:
        return instcode(a,a)
    if n==10:
        return instcode(a,b)
    if n==11:
        return beta(a)
    return good(a,b,at(xs,2),at(xs,3))

def local(w,s,t,vf,gs):
    j=sep(w,0,64)
    if j==size(w):
        return ()
    e=decode(cut(w,j+1,size(w)),vf,gs,0)
    if e==():
        return ()
    for h in range(j):
        ins=at(w,minus(j,h+1))
        if ins==115 or ins==97 or ins==98:
            if at(e,0)!=26:
                return ()
            if ins==115:
                u=name(s)
            elif ins==97:
                u=name(t)
            else:
                u=num(beta(wordnum(s)))
            e=instance(at(e,1),u)
        elif ins==100:
            if at(e,0)!=23:
                return ()
            test=at(e,1)
            tag=at(test,0)
            if tag!=20 and tag!=21:
                return ()
            a=teval(at(test,1))
            b=teval(at(test,2))
            if (tag==20 and a!=b) or (tag==21 and a>=b):
                return ()
            e=at(e,2)
        elif ins==112:
            if at(e,0)!=24:
                return ()
            e=at(e,1)
        else:
            return ()
    return e

def listint(xs):
    n=0
    for i in range(size(xs)):
        n=exp2(at(xs,minus(size(xs),i+1)))*(2*n+1)
    return n

def unlist(n):
    out=()
    while n>0:
        j=0
        while rem(n,2)==0:
            j=j+1
            n=div(n,2)
        out=additem(out,j)
        n=div(n,2)
    return out

def start(s,t):
    return listint((0,s,t))

def state(tag,s,t,xs):
    return listint(cat((tag,s,t),xs))

def eventgoal(rf,s,t,q,who,m):
    for i in range(size(m)):
        a=at(m,i)
        target=num(aid(a))
        if q==own(who,a) or q==other(who,a) or q==jointstr(who,a):
            x=name(numword(s))
            y=name(numword(t))
            first=many(rf,(x,y,target),0)
            last=many(rf,(y,x,target),0)
            if q==own(who,a):
                return first
            if q==other(who,a):
                return last
            return (24,first,last)
    return ()

def rankword(k,j):
    word=b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    word=cat(word,b"!\x22#$%&'()*+,-./:;<=>?@[\\]^_`{|}~ \t\n\r\x0b\x0c")
    if k==0:
        if j==0:
            return (b"",)
        return ()
    p=100
    n=1
    while n<=k and j>=p:
        j=minus(j,p)
        n=n+1
        p=100*p
    if n>k:
        return ()
    w=b""
    for i in range(n):
        w=cat(onebyte(at(word,rem(j,100))),w)
        j=div(j,100)
    return (w,)

def check_C(pad,gs,vcode,w,f):
    if not validword(vcode) or not validword(w) or not validword(f):
        return 0
    vf=tree(numword(vcode),70,(),b"")
    if vf==() or scope(vf)>2:
        return 0
    e=decode(numword(w),vf,gs,pad)
    return e!=() and encode(e)==numword(f)

def transition(mode,mc,gs,vf,rf,n):
    u=unlist(n)
    if size(u)<3:
        return 0
    tag=at(u,0)
    s=at(u,1)
    t=at(u,2)
    if not validword(s) or not validword(t):
        return 0
    w=numword(s)
    arg=numword(t)
    m=getmenu(mc)
    if m==():
        return 0
    sink=state(6,s,t,())
    if tag==5 or tag==6:
        return n
    if tag==0 and size(u)==3:
        l=ladread(w)
        if l!=() and size(at(l,1))==size(m):
            ok=1
            for j in range(size(m)):
                if not oneof(at(m,j),at(l,1)):
                    ok=0
            if ok:
                return state(1,s,t,(0,))
        if treeview(w,m)!=():
            return state(2,s,t,(0,))
        if prefix(w,0,b"RM:"):
            b=cut(w,3,size(w))
            d=decimal(b)
            if d!=() and digitname(at(d,0),10)==b:
                return state(4,s,t,(0,listint((s,t))))
        return sink
    if tag==1 and size(u)==4:
        l=ladread(w)
        if l==():
            return sink
        order=at(l,1)
        i=at(u,3)
        if i>=size(order):
            return sink
        a=at(order,i)
        y=state(5,s,t,(aid(a),))
        if i+1==size(order):
            return y
        fail=state(1,s,t,(i+1,))
        p=treeview(arg,order)
        if p!=():
            code=at(p,1)
            ok=0
            for j in range(size(code)):
                if at(code,j)==(0,a):
                    ok=1
            if not ok:
                return fail
        return state(3,s,t,(wordnum(jointstr(b"L_k",a)),at(l,0),0,y,fail,wordnum(b"L_k")))
    if tag==2 and size(u)==4:
        p=treeview(w,m)
        i=at(u,3)
        if p==() or i>=size(at(p,1)):
            return sink
        op=at(at(p,1),i)
        if at(op,0)==0:
            return state(5,s,t,(aid(at(op,1)),))
        y=state(2,s,t,(i+1,))
        fail=state(2,s,t,(at(op,3),))
        return state(3,s,t,(wordnum(at(op,2)),at(op,1),0,y,fail,wordnum(at(p,0))))
    if tag==3 and size(u)==9:
        j=at(u,5)
        k=at(u,4)
        wj=rankword(k,j)
        if wj==():
            return at(u,7)
        goal=()
        if size(at(wj,0))>=3:
            goal=eventgoal(rf,s,t,numword(at(u,3)),numword(at(u,8)),m)
        ok=0
        if goal!=():
            if mode==1:
                ok=local(at(wj,0),w,arg,vf,gs)==goal
            else:
                ok=decode(at(wj,0),vf,gs,(mode==2))==goal
        if ok:
            return at(u,6)
        return state(3,s,t,(at(u,3),k,j+1,at(u,6),at(u,7),at(u,8)))
    if tag==4 and size(u)==5:
        d=decimal(cut(w,3,size(w)))
        if d==():
            return sink
        prog=unlist(at(d,0))
        pc=at(u,3)
        if pc>=size(prog):
            return sink
        cmd=unlist(at(prog,pc))
        mem=unlist(at(u,4))
        i=at(cmd,1)
        value=at(mem,i)
        if size(cmd)==2 and at(cmd,0)==2:
            if value>0 and value<=size(m):
                return state(5,s,t,(aid(at(m,minus(value,1))),))
            return sink
        if size(cmd)==4 and at(cmd,0)==1 and value==0:
            return state(4,s,t,(at(cmd,2),at(u,4)))
        if size(cmd)==3 and at(cmd,0)==0:
            addr=at(cmd,2)
            val=value+1
        elif size(cmd)==4 and at(cmd,0)==1:
            addr=at(cmd,3)
            val=minus(value,1)
        else:
            return sink
        while size(mem)<=i:
            mem=additem(mem,0)
        return state(4,s,t,(addr,listint(put(mem,i,val))))
    return sink

def check_Tr(mode,mc,gs,vfcode,vcode,s,t,z,a):
    if not validword(vfcode) or not validword(vcode) or not validword(s) or not validword(t) or getmenu(mc)==():
        return 0
    vf=tree(numword(vfcode),70,(),b"")
    rf=tree(numword(vcode),70,(),b"")
    if vf==() or rf==() or scope(vf)>2 or scope(rf)>3:
        return 0
    return trace_decoded(mode,mc,gs,vf,rf,s,t,z,a)

def trace_decoded(mode,mc,gs,vf,rf,s,t,z,a):
    rows=unlist(z)
    if rows==() or at(rows,0)!=start(s,t) or a==0 or a>size(getmenu(mc)):
        return 0
    for j in range(minus(size(rows),1)):
        c=at(rows,j)
        if at(unlist(c),0)==5 or transition(mode,mc,gs,vf,rf,c)!=at(rows,j+1):
            return 0
    return at(rows,minus(size(rows),1))==state(5,s,t,(a,))

# Each ground-symbol graph has ordinary input slots in argument order, followed by its output.
# These entry points take raw arithmetic naturals.
def ground_cat(a,b):
    if not validword(a) or not validword(b):
        return 0
    return wordnum(cat(numword(a),numword(b)))

def ground_dec(a):
    return wordnum(digitname(a,10))

def ground_len(a):
    return size(numword(a))

def ground_quot(a,b):
    return div(a,b)

def ground_d(a):
    return instcode(a,a)

def ground_inst(a,b):
    return instcode(a,b)
