"""Decimal YCD payload primitive. Header and exact digit range must be validated separately."""
import struct
def decode_words(payload):
    if len(payload)%8: raise ValueError("unaligned payload")
    for (n,) in struct.iter_unpack("<Q",payload):
        if n>=10**19: raise ValueError("invalid decimal word")
        yield f"{n:019d}"
def selftest():
    values=[0,1,1415926535897932384,10**19-1]
    assert list(decode_words(struct.pack("<4Q",*values)))==[str(n).zfill(19) for n in values]
    for bad in [b"x",struct.pack("<Q",10**19)]:
        try: list(decode_words(bad))
        except ValueError: continue
        raise AssertionError("invalid payload accepted")
if __name__=="__main__": selftest(); print("PASS synthetic payload only")
