"""Semantic certificate index for cross-lane reuse."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Set

from .core import EvidenceRef, ResearchRegistry


@dataclass
class CertificateRecord:
    semantic_type: str
    lane: str
    obligation: str
    evidence: List[EvidenceRef] = field(default_factory=list)
    tags: Set[str] = field(default_factory=set)


class CertificateIndex:
    def __init__(self) -> None:
        self._records: Dict[str, List[CertificateRecord]] = {}

    def add(self, record: CertificateRecord) -> None:
        self._records.setdefault(record.semantic_type, []).append(record)

    def find(self, semantic_type: str) -> List[CertificateRecord]:
        return list(self._records.get(semantic_type, []))

    def all_types(self) -> List[str]:
        return sorted(self._records)


def build_certificate_index(registry: ResearchRegistry) -> CertificateIndex:
    index = CertificateIndex()
    for lane in registry.lanes():
        for key, item in lane.obligations.items():
            if not item.materially_closed or not item.evidence:
                continue
            index.add(CertificateRecord(
                semantic_type=key,
                lane=lane.name,
                obligation=key,
                evidence=list(item.evidence),
                tags={item.kind.value, item.state.value},
            ))
    return index


def reuse_candidates(registry: ResearchRegistry, required_type: str) -> List[dict]:
    index = build_certificate_index(registry)
    return [
        {
            "semantic_type": r.semantic_type,
            "lane": r.lane,
            "obligation": r.obligation,
            "evidence": [
                {
                    "repo": e.repo,
                    "sha": e.sha,
                    "path": e.path,
                    "run_id": e.run_id,
                }
                for e in r.evidence
            ],
            "tags": sorted(r.tags),
        }
        for r in index.find(required_type)
    ]
