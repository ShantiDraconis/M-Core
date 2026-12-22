import hashlib,json,unicodedata
def identify(corpus,artifact,position,sign):
    if not corpus or not artifact or not sign or position<0: raise ValueError("invalid observation")
    record={"corpus":corpus,"artifact":artifact,"position":position,"sign":sign}
    record["id"]=hashlib.sha256(json.dumps(record,ensure_ascii=False,sort_keys=True).encode()).hexdigest()
    record["codepoints"]=[f"U+{ord(c):04X}" for c in sign]
    record["meaning_status"]="UNESTABLISHED"
    return record
def selftest():
    a=identify("synthetic","test",0,"𐘀")
    assert a==identify("synthetic","test",0,"𐘀")
    assert a["id"]!=identify("synthetic","test",1,"𐘀")["id"]
    assert int("1100",2)==int("110",3)==int("C",16)==12
    return {"identity_tests":2,"numeral_test":1,"historical_translations_verified":0,"status":"PASS"}
if __name__=="__main__": print(json.dumps(selftest()))
