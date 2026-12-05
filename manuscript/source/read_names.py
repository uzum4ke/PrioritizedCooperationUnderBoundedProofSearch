"""Inspect and stream an exact linked formula. The default only checks and lists lengths."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

import arith

def load(path,receipt=None):
    data=gzip.decompress(path.read_bytes())
    doc=json.loads(data)
    if doc['format']!='PA-wire-1': raise ValueError('Unexpected archive format')
    ids=[]
    for index,(tag,content) in enumerate(doc['nodes']):
        def get(i):
            if type(i) is not int or not 0<=i<index: raise ValueError('Invalid backward edge')
            return ids[i]
        if tag=='b': value=arith.lit(content.encode('ascii'))
        elif tag=='c': value=arith.join(*(get(i) for i in content))
        elif tag=='n': value=arith.wordnumer(get(content))
        else: raise ValueError('Unknown node')
        ids.append(value)
    roots={n:ids[i] for n,i in doc['roots'].items()}
    lengths={n:arith.stat(i)[0] for n,i in roots.items()}
    if lengths!=doc['lengths']: raise ValueError('Length mismatch')
    digest=hashlib.sha256(data).hexdigest()
    if receipt is not None and {'lengths':lengths,'description_sha256':digest}!=json.loads(receipt.read_text()):
        raise ValueError('Receipt mismatch')
    return roots,lengths,digest

if __name__=='__main__':
    p=argparse.ArgumentParser()
    base=Path(__file__).resolve().parent
    p.add_argument('--file',type=Path,default=base/'cde-names.json.gz')
    p.add_argument('--receipt',type=Path)
    p.add_argument('--name')
    p.add_argument('--prefix',type=int,default=80)
    p.add_argument('--expand-to',type=Path,help='Write the entire formula. Check its reported size first.')
    args=p.parse_args()
    receipt=args.receipt
    if not receipt and args.file==base/'cde-names.json.gz': receipt=base/'link-receipt.json'
    roots,lengths,digest=load(args.file,receipt)
    if not args.name:
        print(json.dumps({'lengths':lengths,'description_sha256':digest},indent=2))
    elif args.expand_to:
        with args.expand_to.open('xb') as out:
            for block in arith.pieces(roots[args.name]): out.write(block)
    else:
        if args.prefix<0: p.error('Prefix length must be nonnegative')
        result=bytearray()
        for block in arith.pieces(roots[args.name]):
            result.extend(block[:args.prefix-len(result)])
            if len(result)==args.prefix: break
        print(result.decode('ascii'))
