"""Ground value operations of the first-order reference language."""
def size(x):
    return len(x)

def at(x, i):
    return x[i] if i < len(x) else 0

def cut(x, a, b):
    return x[a:b]

def cat(x, y):
    return x + y

def put(x, i, y):
    return x[:i] + (y,) + x[i+1:] if i < len(x) else x

def onebyte(n):
    return bytes([n]) if n < 256 else b""

def wordnum(w):
    return int.from_bytes(b"\x01" + w, "big")

def numword(n):
    if n and (n.bit_length()-1) % 8 == 0:
        return n.to_bytes((n.bit_length()+7)//8, "big")[1:]
    return b""

def validword(n):
    return int(n > 0 and (n.bit_length()-1) % 8 == 0)

def exp2(n):
    return 1 << n

def bits(n):
    return n.bit_length()

def div(a,b):
    return a//b if b else 0

def rem(a,b):
    return a%b if b else 0

def minus(a,b):
    return max(0,a-b)
