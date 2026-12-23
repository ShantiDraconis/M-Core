#!/usr/bin/env python3
# COPYRIGHT (C) 2026 SHANTI DRACONIS - ALL RIGHTS RESERVED
# LOGIC SECURED UNDER ORCID 0009-0006-6874-3910
# PROTOCOL: INFINITE BARRIERS / NEON FILTER

"""
QUALITY GATE FOR MOLTBOOK POSTS
Validates content before publication to ensure high quality and security
"""

import re
from typing import Dict, List, Tuple
from difflib import SequenceMatcher


class QualityGate:
    """
    Quality gate for validating posts before publication
    
    Checks:
    - Content length and quality
    - References for technical claims
    - Similarity with previous posts (anti-repetition)
    - Privacy violations (file paths, private links, etc.)
    """
    
    def __init__(self, config: Dict = None):
        """
        Initialize quality gate
        
        Args:
            config: Configuration dict (optional)
        """
        self.config = config or self._get_default_config()
        
    def _get_default_config(self) -> Dict:
        """Get default quality gate configuration"""
        return {
            "min_title_length": 10,
            "max_title_length": 200,
            "min_content_length": 50,
            "max_content_length": 10000,
            "require_references": True,
            "max_similarity_threshold": 0.85,  # 85% similar = too repetitive
            "blocked_patterns": [
                r"vault/",
                r"S5-Core-Private-Complete-Backup",
                r"\.tar\.gz",
                r"\.zip",
                r"\.env",
                r"api[_-]?key",
                r"password",
                r"secret[_-]?token",
                r"private[_-]?key",
                r"github\.com/[^/]+/[^/]+/tree/[^/]+/vault",
                r"github\.com/.*-private",
                r"localhost:\d+",
                r"127\.0\.0\.1",
                r"0\.0\.0\.0",
                r"Bearer [A-Za-z0-9\-_=]+",
                r"[a-f0-9]{40}",  # Potential API tokens (40 hex chars)
            ],
            "generic_title_patterns": [
                r"^test\s*\d*$",
                r"^untitled\s*\d*$",
                r"^draft\s*\d*$",
                r"^post\s*\d*$",
                r"^new\s*post\s*\d*$",
            ],
            "required_citation_keywords": [
                "reference:", "fonte:", "source:",
                "artigo:", "paper:", "livro:", "book:",
                "doi:", "arxiv:", "isbn:",
                "[", "]",  # Markdown links
            ],
            "prohibited_phrases": [
                "em breve",
                "coming soon",
                "prometo",
                "i promise",
                "garanto",
                "guaranteed",
                "100% certo",
                "definitivamente vai",
            ]
        }
    
    def validate(self, title: str, content: str, previous_posts: List[Dict] = None) -> Tuple[bool, List[str]]:
        """
        Validate a post before publication
        
        Args:
            title: Post title
            content: Post content
            previous_posts: List of previous posts to check similarity
            
        Returns:
            (is_valid, list_of_issues)
        """
        issues = []
        
        # Run all validation checks
        issues.extend(self._check_title_quality(title))
        issues.extend(self._check_content_length(content))
        issues.extend(self._check_generic_content(title))
        issues.extend(self._check_references(content))
        issues.extend(self._check_privacy_leaks(title, content))
        issues.extend(self._check_prohibited_phrases(content))
        
        if previous_posts:
            issues.extend(self._check_similarity(title, content, previous_posts))
        
        is_valid = len(issues) == 0
        
        if is_valid:
            print(f"\033[92m✅ Quality gate PASSED\033[0m")
        else:
            print(f"\033[91m❌ Quality gate FAILED - {len(issues)} issue(s)\033[0m")
            for issue in issues:
                print(f"\033[91m   • {issue}\033[0m")
        
        return is_valid, issues
    
    def _check_title_quality(self, title: str) -> List[str]:
        """Check title length and quality"""
        issues = []
        
        title_len = len(title.strip())
        
        if title_len < self.config["min_title_length"]:
            issues.append(
                f"Title too short: {title_len} chars "
                f"(min: {self.config['min_title_length']})"
            )
        
        if title_len > self.config["max_title_length"]:
            issues.append(
                f"Title too long: {title_len} chars "
                f"(max: {self.config['max_title_length']})"
            )
        
        return issues
    
    def _check_content_length(self, content: str) -> List[str]:
        """Check content length"""
        issues = []
        
        content_len = len(content.strip())
        
        if content_len < self.config["min_content_length"]:
            issues.append(
                f"Content too short: {content_len} chars "
                f"(min: {self.config['min_content_length']})"
            )
        
        if content_len > self.config["max_content_length"]:
            issues.append(
                f"Content too long: {content_len} chars "
                f"(max: {self.config['max_content_length']})"
            )
        
        return issues
    
    def _check_generic_content(self, title: str) -> List[str]:
        """Check for generic/placeholder titles"""
        issues = []
        
        title_lower = title.lower().strip()
        
        for pattern in self.config["generic_title_patterns"]:
            if re.match(pattern, title_lower, re.IGNORECASE):
                issues.append(
                    f"Title appears generic/placeholder: '{title}'"
                )
                break
        
        return issues
    
    def _check_references(self, content: str) -> List[str]:
        """Check for references in technical content"""
        issues = []
        
        if not self.config["require_references"]:
            return issues
        
        # Check if content appears technical (has certain keywords)
        technical_keywords = [
            "theorem", "proof", "algorithm", "implementation",
            "teorema", "prova", "algoritmo", "implementação",
            "paper", "artigo", "research", "pesquisa",
            "formal", "verified", "verificado"
        ]
        
        content_lower = content.lower()
        is_technical = any(kw in content_lower for kw in technical_keywords)
        
        if is_technical:
            # Check for citation indicators
            has_citation = any(
                kw in content_lower 
                for kw in self.config["required_citation_keywords"]
            )
            
            if not has_citation:
                issues.append(
                    "Technical content lacks references or citations. "
                    "Add references using [text](url) or explicit citations."
                )
        
        return issues
    
    def _check_privacy_leaks(self, title: str, content: str) -> List[str]:
        """Check for privacy/security violations"""
        issues = []
        
        combined_text = f"{title}\n{content}"
        
        for pattern in self.config["blocked_patterns"]:
            matches = re.finditer(pattern, combined_text, re.IGNORECASE)
            for match in matches:
                context = combined_text[max(0, match.start()-20):match.end()+20]
                issues.append(
                    f"Privacy violation detected: pattern '{pattern}' "
                    f"found near '...{context}...'"
                )
        
        return issues
    
    def _check_prohibited_phrases(self, content: str) -> List[str]:
        """Check for prohibited promotional/promise phrases"""
        issues = []
        
        content_lower = content.lower()
        
        for phrase in self.config["prohibited_phrases"]:
            if phrase in content_lower:
                issues.append(
                    f"Prohibited phrase found: '{phrase}'. "
                    "Avoid promises and hype - stick to facts."
                )
        
        return issues
    
    def _check_similarity(self, title: str, content: str, previous_posts: List[Dict]) -> List[str]:
        """Check similarity with previous posts"""
        issues = []
        
        threshold = self.config["max_similarity_threshold"]
        
        for prev_post in previous_posts[-10:]:  # Check last 10 posts
            prev_title = prev_post.get("title", "")
            prev_content = prev_post.get("content", "")
            
            # Check title similarity
            title_sim = self._calculate_similarity(title, prev_title)
            if title_sim > threshold:
                issues.append(
                    f"Title too similar ({title_sim:.0%}) to previous post: "
                    f"'{prev_title[:50]}...'"
                )
            
            # Check content similarity
            content_sim = self._calculate_similarity(content, prev_content)
            if content_sim > threshold:
                issues.append(
                    f"Content too similar ({content_sim:.0%}) to previous post "
                    f"(ID: {prev_post.get('id', 'unknown')})"
                )
        
        return issues
    
    def _calculate_similarity(self, text1: str, text2: str) -> float:
        """Calculate similarity between two texts (0.0 to 1.0)"""
        return SequenceMatcher(None, text1.lower(), text2.lower()).ratio()
    
    def get_quality_score(self, title: str, content: str) -> float:
        """
        Calculate a quality score (0.0 to 1.0)
        
        Args:
            title: Post title
            content: Post content
            
        Returns:
            Quality score (higher is better)
        """
        score = 1.0
        
        # Title quality (20%)
        title_len = len(title.strip())
        if title_len < self.config["min_title_length"]:
            score -= 0.2
        elif title_len > 80:  # Sweet spot: not too long
            score -= 0.05
        
        # Content length (20%)
        content_len = len(content.strip())
        if content_len < 200:
            score -= 0.2
        elif content_len > 2000:  # Sweet spot: detailed but readable
            score -= 0.05
        
        # References (30%)
        has_references = any(
            kw in content.lower() 
            for kw in self.config["required_citation_keywords"]
        )
        if not has_references:
            score -= 0.3
        
        # Structure indicators (20%)
        has_headings = bool(re.search(r'^#+\s+', content, re.MULTILINE))
        has_lists = bool(re.search(r'^\s*[-*\d]+\.\s+', content, re.MULTILINE))
        has_code = bool(re.search(r'```', content))
        
        structure_score = sum([has_headings, has_lists, has_code]) / 3
        score += structure_score * 0.2 - 0.2  # Normalize to penalty
        
        # Links (10%)
        links = re.findall(r'\[([^\]]+)\]\(([^\)]+)\)', content)
        if len(links) >= 2:
            pass  # Full score
        elif len(links) == 1:
            score -= 0.05
        else:
            score -= 0.1
        
        return max(0.0, min(1.0, score))


if __name__ == "__main__":
    # Test the quality gate
    qg = QualityGate()
    
    print("\033[95m⚡ TESTING QUALITY GATE\033[0m")
    print("\033[96m" + "=" * 60 + "\033[0m\n")
    
    # Test 1: Valid technical post
    print("Test 1: Valid technical post")
    title1 = "🧪 Formal Proof: Idempotence of Indeterminate"
    content1 = """
Today we completed the formal proof of I * I = I in Isabelle/HOL.

## Theorem Statement
For the indeterminate I = 0/0, we prove idempotence under multiplication.

## Proof Sketch
The proof follows from the algebraic properties established in Chapter 3
of "Algebra of Indeterminate Systems" [Amazon link].

## Implementation
See the full Isabelle code in our repository.

**References:**
- Smith, J. (2025). "Indeterminate Algebra". DOI: 10.1234/example
- arxiv:2501.12345

---
*Shanti Draconis | ORCID: 0009-0006-6874-3910*
"""
    is_valid1, issues1 = qg.validate(title1, content1)
    score1 = qg.get_quality_score(title1, content1)
    print(f"Quality Score: {score1:.2f}\n")
    
    # Test 2: Too short
    print("\nTest 2: Too short content")
    title2 = "Test"
    content2 = "Just a test post"
    is_valid2, issues2 = qg.validate(title2, content2)
    score2 = qg.get_quality_score(title2, content2)
    print(f"Quality Score: {score2:.2f}\n")
    
    # Test 3: Privacy leak
    print("\nTest 3: Privacy leak detection")
    title3 = "Important Update"
    content3 = """
Check out the new features in our vault/private folder.
You can download the backup: S5-Core-Private-Complete-Backup-20260205.tar.gz

API Key: Bearer abc123def456
"""
    is_valid3, issues3 = qg.validate(title3, content3)
    score3 = qg.get_quality_score(title3, content3)
    print(f"Quality Score: {score3:.2f}\n")
    
    print("\033[96m" + "=" * 60 + "\033[0m")
