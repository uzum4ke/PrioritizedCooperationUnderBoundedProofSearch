"""Independent typed parse of the linked wires, with each compressed closed numeral read atomically."""
from collections import Counter
import gzip
import json
from pathlib import Path

TERM=(b'',b'',b'T',b'TT',b'TT',b'TT',b'T',b'T',b'TT',b'T',b'TT',b'T',b'TTTT')
FORM=(b'TT',b'TT',b'',b'FF',b'FF',b'FF',b'F',b'F')
T,F=map(ord,'TF')
MARKER=254

def slot_number(i):
    return b'0'+format(i,'b').encode()+b'.'

def literal_numeral(i):
    return bytes((MARKER,))+i.to_bytes(4,'big')

def skeleton(nodes,root):
    result=bytearray()
    todo=[root]
    while todo:
        j=todo.pop()
        tag,data=nodes[j]
        if tag=='b': result.extend(data.encode('ascii'))
        elif tag=='c': todo.extend(reversed(data))
        elif tag=='n': result.extend(literal_numeral(data))
        else: raise ValueError(tag)
    return result

def parse(word,replacement=None):
    """Compute the free-slot occurrences and optionally remove the first slot."""
    slots=Counter()
    out=bytearray()
    positions=[(F,0)]
    i=0
    while positions:
        sort,depth=positions.pop()
        if i==len(word): raise ValueError('Truncated expression')
        start=i
        c=word[i]
        i+=1
        if c==MARKER:
            if sort!=T or i+4>len(word): raise ValueError('Closed numeral outside a term position')
            i+=4
        elif c==48 and sort==T:
            e=word.index(46,i)
            digits=word[i:e]
            if not digits or (len(digits)>1 and digits[0]==48) or any(ch not in (48,49) for ch in digits):
                raise ValueError('Bad variable index')
            v=int(digits,2)
            i=e+1
            if v>=depth:
                slots[v-depth]+=1
                if replacement is not None:
                    out.extend(replacement if v==depth else slot_number(v-1))
                    continue
        else:
            n=b'0123456789abc'.find(bytes((c,)))
            tags=TERM if sort==T else FORM
            if n<0 or n>=len(tags): raise ValueError('Invalid constructor')
            childdepth=depth+int(sort==F and n in (6,7))
            positions.extend((kind,childdepth) for kind in reversed(tags[n]))
        if replacement is not None: out.extend(word[start:i])
    if i!=len(word): raise ValueError('Bytes after complete formula')
    return slots,out

def verify(path):
    doc=json.loads(gzip.decompress(path.read_bytes()))
    nodes,roots=doc['nodes'],doc['roots']
    sizes=(('ground_cat',2),('ground_dec',1),('ground_len',1),('ground_quot',2),
           ('ground_d',1),('ground_inst',2),('beta',1),('good',4))
    for key,n in sizes:
        free,_=parse(skeleton(nodes,roots['G_'+key]))
        assert set(free)==set(range(n+1)),key
    for key in ('V','V_padded','R_closed','R_context','R_padded'):
        start=roots['H_'+key]
        source=skeleton(nodes,start)
        target=skeleton(nodes,roots[key])
        before,changed=parse(source,literal_numeral(start))
        after,_=parse(target)
        n=2 if key.startswith('V') else 3
        assert set(before)==set(range(n+1)) and set(after)==set(range(n))
        assert changed==target,key
        if key.startswith('R_'): assert after=={0:1,1:1,2:1}
    return len(roots)

if __name__=='__main__':
    print(verify(Path(__file__).with_name('cde-names.json.gz')))
