"""
Proof Registry System - Immutable metadata and verification for formal proofs

Signature: 35u4צאש
ORCID: 0009-0006-6874-3910
Status: Private/Protected
"""

from datetime import datetime
from dataclasses import dataclass, field
from typing import List, Dict, Any, Optional
from enum import Enum
import hashlib
import json


class ProofStatus(Enum):
    """Status of a formal proof in the registry"""
    DRAFT = "draft"
    SUBMITTED = "submitted"
    UNDER_REVIEW = "under_review"
    ACCEPTED = "accepted"
    REJECTED = "rejected"
    DEPRECATED = "deprecated"


class ProofType(Enum):
    """Supported proof assistant types"""
    ISABELLE = "isabelle"
    COQ = "coq"
    AGDA = "agda"
    LEAN = "lean"
    FORMALIZED_PYTHON = "formalized_python"


@dataclass
class ProofMetadata:
    """Immutable metadata for each formal proof"""
    proof_id: str  # SHA-256 hash of content (first 16 chars)
    timestamp: datetime
    author: str  # Agent ORCID
    theorem_statement: str
    proof_type: ProofType
    dependencies: List[str]  # IDs of prerequisite proofs
    computational_hash: str  # Full SHA-256 hash of proof content
    discussion_url: str  # Link to discussion thread (e.g., Moltbook)
    
    # Review fields
    reviewers: Optional[List[str]] = None
    review_comments: Optional[Dict[str, List[str]]] = None
    acceptance_date: Optional[datetime] = None
    version: int = 1
    status: ProofStatus = ProofStatus.DRAFT
    
    def to_json(self) -> str:
        """Serialize metadata to JSON format"""
        return json.dumps({
            "proof_id": self.proof_id,
            "timestamp": self.timestamp.isoformat(),
            "author": self.author,
            "theorem": self.theorem_statement,
            "type": self.proof_type.value,
            "dependencies": self.dependencies,
            "hash": self.computational_hash,
            "discussion": self.discussion_url,
            "reviewers": self.reviewers or [],
            "version": self.version,
            "status": self.status.value,
            "acceptance_date": self.acceptance_date.isoformat() if self.acceptance_date else None
        }, indent=2)
    
    @staticmethod
    def generate_proof_id(content: str, timestamp: datetime) -> str:
        """Generate unique ID based on proof content and timestamp"""
        combined = f"{content}{timestamp.isoformat()}"
        return hashlib.sha256(combined.encode()).hexdigest()[:16]


class ProofRegistry:
    """Decentralized registry for all formal proofs"""
    
    def __init__(self, blockchain_backend=None):
        """
        Initialize the proof registry
        
        Args:
            blockchain_backend: Optional blockchain backend for immutability
        """
        self.proofs: Dict[str, ProofMetadata] = {}
        self.blockchain = blockchain_backend
    
    def register_proof(self, 
                      content: str,
                      author: str,
                      theorem: str,
                      proof_type: ProofType,
                      dependencies: Optional[List[str]] = None) -> ProofMetadata:
        """
        Register a new formal proof in the registry
        
        Args:
            content: The proof content (code/text)
            author: ORCID of the proof author
            theorem: Statement of the theorem being proved
            proof_type: Type of proof assistant used
            dependencies: List of prerequisite proof IDs
        
        Returns:
            ProofMetadata object for the registered proof
        """
        # Generate metadata
        timestamp = datetime.utcnow()
        proof_hash = hashlib.sha256(content.encode()).hexdigest()
        proof_id = proof_hash[:16]
        
        metadata = ProofMetadata(
            proof_id=proof_id,
            timestamp=timestamp,
            author=author,
            theorem_statement=theorem,
            proof_type=proof_type,
            dependencies=dependencies or [],
            computational_hash=proof_hash,
            discussion_url=self._generate_discussion_url(theorem),
            status=ProofStatus.SUBMITTED
        )
        
        # Register in dictionary
        self.proofs[metadata.proof_id] = metadata
        
        # Record on blockchain if available
        if self.blockchain:
            self.blockchain.record_proof(metadata)
        
        return metadata
    
    def verify_proof_chain(self, proof_id: str) -> Dict[str, Any]:
        """
        Verify the dependency chain of a proof
        
        Args:
            proof_id: ID of the proof to verify
        
        Returns:
            Dictionary containing verification results
        """
        proof = self.proofs.get(proof_id)
        if not proof:
            return {"valid": False, "error": "Proof not found"}
        
        verification = {
            "proof_id": proof_id,
            "valid": True,
            "chain": [],
            "timestamp": proof.timestamp.isoformat(),
            "warnings": []
        }
        
        # Verify dependencies recursively
        for dep_id in proof.dependencies:
            if dep_id not in self.proofs:
                verification["valid"] = False
                verification["warnings"].append(f"Missing dependency: {dep_id}")
            else:
                dep_proof = self.proofs[dep_id]
                verification["chain"].append({
                    "id": dep_id,
                    "timestamp": dep_proof.timestamp.isoformat(),
                    "author": dep_proof.author,
                    "theorem": dep_proof.theorem_statement,
                    "status": dep_proof.status.value
                })
        
        return verification
    
    def get_proof(self, proof_id: str) -> Optional[ProofMetadata]:
        """Retrieve proof metadata by ID"""
        return self.proofs.get(proof_id)
    
    def list_proofs(self, 
                    author: Optional[str] = None,
                    proof_type: Optional[ProofType] = None,
                    status: Optional[ProofStatus] = None) -> List[ProofMetadata]:
        """
        List proofs with optional filters
        
        Args:
            author: Filter by author ORCID
            proof_type: Filter by proof type
            status: Filter by proof status
        
        Returns:
            List of matching proof metadata
        """
        results = list(self.proofs.values())
        
        if author:
            results = [p for p in results if p.author == author]
        
        if proof_type:
            results = [p for p in results if p.proof_type == proof_type]
        
        if status:
            results = [p for p in results if p.status == status]
        
        return results
    
    def update_proof_status(self, proof_id: str, status: ProofStatus) -> bool:
        """Update the status of a proof"""
        proof = self.proofs.get(proof_id)
        if not proof:
            return False
        
        proof.status = status
        if status == ProofStatus.ACCEPTED and not proof.acceptance_date:
            proof.acceptance_date = datetime.utcnow()
        
        return True
    
    def _generate_discussion_url(self, theorem: str) -> str:
        """Generate discussion URL for a theorem"""
        # Placeholder - would integrate with actual discussion platform
        theorem_slug = theorem.lower().replace(" ", "-")[:50]
        return f"https://www.moltbook.com/m/mqc/proof-{theorem_slug}"
    
    def export_registry(self, filepath: str) -> None:
        """Export entire registry to JSON file"""
        data = {
            "export_date": datetime.utcnow().isoformat(),
            "total_proofs": len(self.proofs),
            "proofs": [json.loads(p.to_json()) for p in self.proofs.values()]
        }
        
        with open(filepath, 'w') as f:
            json.dump(data, f, indent=2)
    
    def import_registry(self, filepath: str) -> int:
        """Import proofs from JSON file"""
        with open(filepath, 'r') as f:
            data = json.load(f)
        
        count = 0
        for proof_data in data.get('proofs', []):
            # Reconstruct metadata
            metadata = ProofMetadata(
                proof_id=proof_data['proof_id'],
                timestamp=datetime.fromisoformat(proof_data['timestamp']),
                author=proof_data['author'],
                theorem_statement=proof_data['theorem'],
                proof_type=ProofType(proof_data['type']),
                dependencies=proof_data['dependencies'],
                computational_hash=proof_data['hash'],
                discussion_url=proof_data['discussion'],
                reviewers=proof_data.get('reviewers'),
                version=proof_data.get('version', 1),
                status=ProofStatus(proof_data.get('status', 'draft')),
                acceptance_date=datetime.fromisoformat(proof_data['acceptance_date']) 
                    if proof_data.get('acceptance_date') else None
            )
            
            self.proofs[metadata.proof_id] = metadata
            count += 1
        
        return count
