#!/usr/bin/env python3
"""C1 fail-closed gate between compressed source objects and decimal extraction.

Raw y-cruncher .ycd objects are never accepted as decoded decimal streams.
A decoder must produce a separate decimal stream and provenance metadata before
C2 counting is allowed.
"""
from __future__ import annotations
import hashlib, json, re
from pathlib import Path

HEX64=re.compile(r'^[0-9a-f]{64}$')
SCHEMA='pi314t-decoder-evidence-v1'


def sha256_file(path: str|Path, chunk: int=16*1024*1024) -> str:
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        while True:
            b=f.read(chunk)
            if not b: break
            h.update(b)
    return h.hexdigest()


def validate_decoder_evidence(e: dict, source_key: str) -> dict:
    checks={
      'schema': e.get('schema')==SCHEMA,
      'source_key': e.get('source_key')==source_key,
      'compressed_source': source_key.lower().endswith('.ycd'),
      'decoder_name': isinstance(e.get('decoder_name'),str) and bool(e.get('decoder_name','').strip()),
      'decoder_version': isinstance(e.get('decoder_version'),str) and bool(e.get('decoder_version','').strip()),
      'source_sha256': isinstance(e.get('source_sha256'),str) and bool(HEX64.fullmatch(e.get('source_sha256',''))),
      'decoded_sha256': isinstance(e.get('decoded_sha256'),str) and bool(HEX64.fullmatch(e.get('decoded_sha256',''))),
      'decoded_digits': isinstance(e.get('decoded_digits'),int) and e.get('decoded_digits',0)>0,
      'range_start': isinstance(e.get('range_start'),int) and e.get('range_start',-1)>=0,
      'range_end': isinstance(e.get('range_end'),int) and e.get('range_end',-1)>=e.get('range_start',0),
      'command': isinstance(e.get('command'),str) and bool(e.get('command','').strip()),
      'verified': e.get('verified') is True,
    }
    status='GREEN' if all(checks.values()) else 'RED'
    return {'schema':'pi314t-decoder-validation-v1','source_key':source_key,'checks':checks,'status':status,'frozen':status=='GREEN'}


def require_decoded_input(source_key: str, decoded_path: str|Path, evidence: dict) -> dict:
    if not source_key.lower().endswith('.ycd'):
        raise ValueError('C1 expects a manifest-pinned .ycd source')
    r=validate_decoder_evidence(evidence,source_key)
    if r['status']!='GREEN': raise ValueError('decoder evidence is not GREEN')
    actual=sha256_file(decoded_path)
    if actual!=evidence['decoded_sha256']:
        raise ValueError('decoded stream SHA-256 differs from C1 evidence')
    return r
