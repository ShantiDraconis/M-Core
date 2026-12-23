#!/usr/bin/env python3
"""C1 fail-closed gate between compressed .ycd source and canonical digits."""
from __future__ import annotations
import hashlib,json,re
from pathlib import Path
HEX64=re.compile(r'^[0-9a-f]{64}$'); SCHEMA='pi314t-decoder-evidence-v2'

def sha256_file(path: str|Path, chunk:int=16*1024*1024)->str:
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  while b:=f.read(chunk): h.update(b)
 return h.hexdigest()

def inspect_decimal(path:str|Path,chunk:int=16*1024*1024)->dict:
 h=hashlib.sha256(); digits=0
 with Path(path).open('rb') as f:
  while b:=f.read(chunk):
   h.update(b)
   for x in b:
    if 48<=x<=57: digits+=1
    elif x not in (9,10,13,32): raise ValueError('decoded stream contains non-decimal byte')
 if digits<=0: raise ValueError('decoded stream contains no digits')
 return {'sha256':h.hexdigest(),'digits':digits}

def validate_decoder_evidence(e:dict,source_key:str)->dict:
 rs=e.get('range_start'); re_=e.get('range_end'); dd=e.get('decoded_digits')
 checks={
  'schema':e.get('schema')==SCHEMA,'source_key':e.get('source_key')==source_key,
  'compressed_source':source_key.lower().endswith('.ycd'),
  'decoder_name':isinstance(e.get('decoder_name'),str) and bool(e.get('decoder_name','').strip()),
  'decoder_version':isinstance(e.get('decoder_version'),str) and bool(e.get('decoder_version','').strip()),
  'source_sha256':isinstance(e.get('source_sha256'),str) and bool(HEX64.fullmatch(e.get('source_sha256',''))),
  'decoded_sha256':isinstance(e.get('decoded_sha256'),str) and bool(HEX64.fullmatch(e.get('decoded_sha256',''))),
  'decoded_digits':type(dd) is int and dd>0,
  'range_start':type(rs) is int and rs>=1,
  'range_end':type(re_) is int and type(rs) is int and re_>=rs,
  'range_length':type(rs) is int and type(re_) is int and type(dd) is int and re_-rs+1==dd,
  'decoder_command':isinstance(e.get('command'),str) and bool(e.get('command','').strip()),
 }
 status='GREEN' if all(checks.values()) else 'RED'
 return {'schema':'pi314t-decoder-validation-v2','source_key':source_key,'checks':checks,'status':status,'frozen':status=='GREEN'}

def require_decoded_input(source_key:str,decoded_path:str|Path,evidence:dict,source_path:str|Path|None=None)->dict:
 r=validate_decoder_evidence(evidence,source_key)
 if r['status']!='GREEN': raise ValueError('decoder evidence is not structurally GREEN')
 if source_path is not None and sha256_file(source_path)!=evidence['source_sha256']:
  raise ValueError('compressed source SHA-256 differs from C1 evidence')
 actual=inspect_decimal(decoded_path)
 if actual['sha256']!=evidence['decoded_sha256']: raise ValueError('decoded stream SHA-256 differs from C1 evidence')
 if actual['digits']!=evidence['decoded_digits']: raise ValueError('decoded digit count differs from C1 evidence')
 return {**r,'derived':{'decoded_sha256':actual['sha256'],'decoded_digits':actual['digits'],'source_sha256_checked':source_path is not None}}
