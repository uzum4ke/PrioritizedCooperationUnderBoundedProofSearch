"""Literal-end proof construction for division by a fixed positive integer."""
import itertools
import definitions as k
import proofwords as w

zero=(1,)
one=(2,zero)
two=(2,one)
def E(D,r,p,v): return (20,p,(3,(4,k.num(D),v),k.num(r)))
def A(bit,p): return (3,(4,two,p),one if bit else zero)
def eq_end(D,p,v): return (20,v,(8,p,k.num(D)))
def words_of_length(n):
    yield from map(bytes,itertools.product(b'0123456789abcdef.DTFAMG',repeat=n))
def first_base(end,registry):
    target=k.lower(k.tr(end,registry))
    for length in itertools.count():
        for payload in words_of_length(length):
            if k.payload(payload,target): return w.base(end,payload)
def find_tail(template,registry):
    """Dovetail (cutoff, proof payload) for a tail already proved to exist."""
    for degree in itertools.count():
        for cutoff in range(degree+1):
            end=(26,(23,(21,k.num(cutoff),k.v(0)),template))
            target=k.lower(k.tr(end,registry))
            for payload in words_of_length(degree-cutoff):
                if k.payload(payload,target): return cutoff,w.base(end,payload)
def prefix_rules(D,n):
    if type(D) is not int or D<=0 or type(n) is not int or n<0:
        raise ValueError('Positive divisor and natural input required')
    p=q=r=0
    for digit in (bin(n)[2:] if n else ''):
        b=int(digit)
        j,new_r=divmod(2*r+b,D)
        if q==0 and j==0:
            x=k.v(0)
            rule=(26,(23,E(D,r,x,zero),E(D,new_r,A(b,x),zero)))
            args=(k.num(p),)
        else:
            x,y=k.v(1),k.v(0)
            rule=(26,(26,(23,E(D,r,x,y),E(D,new_r,A(b,x),A(j,y)))))
            args=(k.num(p),k.num(q))
        p,q,r=2*p+b,2*q+j,new_r
        yield rule,args,E(D,r,k.num(p),k.num(q))
    x,y=k.v(1),k.v(0)
    rule=(26,(26,(23,E(D,r,x,y),eq_end(D,x,y))))
    yield rule,(k.num(p),k.num(q)),eq_end(D,k.num(n),k.num(n//D))

def build(D,n,base):
    """base prints the fixed, proved PA templates; first_base supplies a total implementation on them."""
    past=E(D,0,zero,zero)
    proof=base(past)
    cache={past:proof}
    for rule,args,end in prefix_rules(D,n):
        if rule not in cache: cache[rule]=base(rule)
        child=cache[rule]
        current=rule
        for term in args:
            current=k.instance(current[1],term)
            child=w.spec(term,child,current)
        assert current==(23,past,end)
        proof=w.mp(child,proof,end)
        past=end
    return proof
