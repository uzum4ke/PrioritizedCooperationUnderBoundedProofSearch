"""Compile the finite first-order language to the register instructions printed in the supplement."""
import ast
from pathlib import Path

from runtime import *

SOURCE = Path(__file__).with_name('definitions.py')
OPS = ('K','MOV','TUP','EXT','SIZE','AT','CUT','CAT','PUT','BYTE','WN','NW','VALID','POW','BITS','DIV','REM','SUB','ADD','MUL','EQ','LT','Z','J','CALL','RET','NOT')
PRIM = dict(zip(('size','at','cut','cat','put','onebyte','wordnum','numword','validword','exp2','bits','div','rem','minus'),OPS[4:18]))
PRIM_ARITY = dict(zip(OPS[4:18],(1,2,3,2,3,1,1,1,1,1,1,2,2,2)))
NATIVE = dict(zip(OPS[4:18],(size,at,cut,cat,put,onebyte,wordnum,numword,validword,exp2,bits,div,rem,minus)))

def definitions():
    return {f.name:f for f in ast.parse(SOURCE.read_bytes()).body if isinstance(f,ast.FunctionDef)}

class Assembler:
    def __init__(self, roots):
        self.funcs=definitions()
        todo=list(roots)
        used=set()
        while todo:
            f=todo.pop()
            if f not in used:
                used.add(f)
                todo.extend(n.func.id for n in ast.walk(self.funcs[f]) if isinstance(n,ast.Call) and n.func.id in self.funcs)
        self.code=[]
        self.pool=[]
        self.entries={}
        self.arities={}
        self.patches=[]
        for f,fn in self.funcs.items():
            if f not in used:
                continue
            self.entries[f]=len(self.code)
            self.arities[f]=len(fn.args.args)
            self.regs={a.arg:i for i,a in enumerate(fn.args.args)}
            self.next=len(self.regs)
            self.loops=[]
            self.stmts(fn.body)
        for pc,f in self.patches:
            self.code[pc][2]=self.entries[f]
        self.code=[tuple([OPS.index(r[0])]+r[1:]+[0]*(4-len(r[1:]))) for r in self.code]
    def fresh(self):
        k=self.next
        self.next+=1
        return k
    def reg(self,key):
        if key not in self.regs:
            self.regs[key]=self.fresh()
        return self.regs[key]
    def emit(self,*fields):
        self.code.append(list(fields))
        return len(self.code)-1
    def op(self,op,*xs):
        d=self.fresh()
        self.emit(op,d,*xs)
        return d
    def const(self,x):
        if x not in self.pool:
            self.pool.append(x)
        return self.op('K',self.pool.index(x))
    def tuple(self,rs):
        out=self.op('TUP')
        for r in rs:
            self.emit('EXT',out,out,r)
        return out
    def exp(self,e):
        if isinstance(e,ast.Name):
            return self.reg(e.id)
        if isinstance(e,ast.Constant):
            return self.const(e.value)
        if isinstance(e,ast.Tuple):
            return self.tuple([self.exp(x) for x in e.elts])
        if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.Not):
            return self.op('NOT',self.exp(e.operand))
        if isinstance(e,ast.BoolOp):
            dest=self.fresh()
            end=[]
            for val in e.values[:-1]:
                r=self.exp(val)
                self.emit('MOV',dest,r)
                cond=r if isinstance(e.op,ast.And) else self.op('NOT',r)
                end.append(self.emit('Z',cond,0))
            self.emit('MOV',dest,self.exp(e.values[-1]))
            for j in end:
                self.code[j][2]=len(self.code)
            return dest
        if isinstance(e,ast.BinOp):
            return self.op({ast.Add:'ADD',ast.Mult:'MUL',ast.Sub:'SUB'}[type(e.op)],self.exp(e.left),self.exp(e.right))
        if isinstance(e,ast.Compare) and len(e.ops)==1:
            a,b=self.exp(e.left),self.exp(e.comparators[0])
            o=e.ops[0]
            if isinstance(o,(ast.Eq,ast.NotEq)):
                r=self.op('EQ',a,b)
            elif isinstance(o,(ast.Lt,ast.GtE)):
                r=self.op('LT',a,b)
            elif isinstance(o,(ast.Gt,ast.LtE)):
                r=self.op('LT',b,a)
            else:
                raise ValueError(o)
            return self.op('NOT',r) if isinstance(o,(ast.NotEq,ast.GtE,ast.LtE)) else r
        if isinstance(e,ast.Call):
            name=e.func.id
            rs=[self.exp(x) for x in e.args]
            if name in PRIM:
                return self.op(PRIM[name],*rs)
            av=self.tuple(rs)
            d=self.fresh()
            self.patches.append((self.emit('CALL',d,0,av),name))
            return d
        raise ValueError(ast.dump(e))
    def stmts(self,ss):
        for s in ss:
            if isinstance(s,ast.Assign):
                val=self.exp(s.value)
                self.emit('MOV',self.reg(s.targets[0].id),val)
            elif isinstance(s,ast.Return):
                self.emit('RET',self.exp(s.value))
            elif isinstance(s,ast.If):
                j=self.emit('Z',self.exp(s.test),0)
                self.stmts(s.body)
                skip=self.emit('J',0)
                self.code[j][2]=len(self.code)
                self.stmts(s.orelse)
                self.code[skip][1]=len(self.code)
            elif isinstance(s,(ast.For,ast.While)):
                isfor=isinstance(s,ast.For)
                if isfor:
                    assert s.iter.func.id=='range' and len(s.iter.args)==1
                    length=self.exp(s.iter.args[0])
                    endreg=self.fresh()
                    self.emit('MOV',endreg,length)
                    counter=self.fresh()
                    self.emit('MOV',counter,self.const(0))
                loop=len(self.code)
                cond=self.op('LT',counter,endreg) if isfor else self.exp(s.test)
                exitj=self.emit('Z',cond,0)
                if isfor:
                    self.emit('MOV',self.reg(s.target.id),counter)
                br,co=[],[]
                self.loops.append((br,co))
                self.stmts(s.body)
                self.loops.pop()
                for j in co:
                    self.code[j][1]=len(self.code)
                if isfor:
                    self.emit('ADD',counter,counter,self.const(1))
                self.emit('J',loop)
                self.code[exitj][2]=len(self.code)
                for j in br:
                    self.code[j][1]=len(self.code)
            elif isinstance(s,ast.Break):
                self.loops[-1][0].append(self.emit('J',0))
            elif isinstance(s,ast.Continue):
                self.loops[-1][1].append(self.emit('J',0))
            else:
                raise ValueError(ast.dump(s))
    def run(self,f,*args):
        def get(rs,j):
            return rs[j] if j<len(rs) else 0
        def setreg(rs,j,x):
            if j>=len(rs):
                rs.extend([0]*(j+1-len(rs)))
            rs[j]=x
        pc=self.entries[f]
        rg=list(args)
        stack=[]
        while True:
            op,d,a,b,h=self.code[pc]
            op=OPS[op]
            pc+=1
            if op=='J':
                pc=d
            elif op=='Z':
                if not get(rg,d): pc=a
            elif op=='CALL':
                stack.append((pc,rg,d))
                rg=list(get(rg,b))
                pc=a
            elif op=='RET':
                result=get(rg,d)
                if not stack: return result
                pc,rg,d=stack.pop()
                setreg(rg,d,result)
            else:
                x,y,z=get(rg,a),get(rg,b),get(rg,h)
                if op=='K': val=self.pool[a]
                elif op=='MOV': val=x
                elif op=='TUP': val=()
                elif op=='EXT': val=x+(y,)
                elif op=='ADD': val=x+y
                elif op=='MUL': val=x*y
                elif op=='EQ': val=int(x==y)
                elif op=='LT': val=int(x<y)
                elif op=='NOT': val=int(not x)
                else: val=NATIVE[op](*(x,y,z)[:PRIM_ARITY[op]])
                setreg(rg,d,val)
