"""
Unit tests for the os_core registry module.
"""

import sys
from pathlib import Path

# Add src to path
sys.path.insert(0, str(Path(__file__).parent.parent.parent / 'src'))

import pytest
from os_core.framework import Framework, Bridge
from os_core.registry import FrameworkRegistry, ProblemCategory, FrameworkEntry


@pytest.fixture
def registry():
    """Create a fresh registry for each test."""
    return FrameworkRegistry()


@pytest.fixture
def sample_framework():
    """Create a sample framework for testing."""
    return Framework(
        name="test_problem",
        description="A test problem",
        X_type=int,
        Local_type=int,
        Global_type=int,
        loc=lambda x: x,
        inv=lambda x: x
    )


class TestFrameworkRegistry:
    """Tests for FrameworkRegistry."""
    
    def test_register_framework(self, registry, sample_framework):
        """Should register a framework."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Test conjecture"
        )
        
        assert "test_problem" in registry
        assert len(registry) == 1
    
    def test_get_framework(self, registry, sample_framework):
        """Should retrieve a registered framework."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.COMPLEXITY,
            clay_conjecture="Test"
        )
        
        entry = registry.get("test_problem")
        assert entry is not None
        assert entry.framework.name == "test_problem"
    
    def test_get_nonexistent(self, registry):
        """Should return None for nonexistent framework."""
        assert registry.get("nonexistent") is None
    
    def test_list_all(self, registry, sample_framework):
        """Should list all registered frameworks."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Test"
        )
        
        framework2 = Framework(
            name="problem2",
            description="Second problem",
            X_type=float,
            Local_type=float,
            Global_type=float,
            loc=lambda x: x,
            inv=lambda x: x
        )
        registry.register(
            framework=framework2,
            category=ProblemCategory.GEOMETRIC,
            clay_conjecture="Test 2"
        )
        
        names = registry.list_all()
        assert len(names) == 2
        assert "test_problem" in names
        assert "problem2" in names
    
    def test_list_by_category(self, registry, sample_framework):
        """Should list frameworks by category."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Test"
        )
        
        framework2 = Framework(
            name="problem2",
            description="Second",
            X_type=int,
            Local_type=int,
            Global_type=int,
            loc=lambda x: x,
            inv=lambda x: x
        )
        registry.register(
            framework=framework2,
            category=ProblemCategory.COMPLEXITY,
            clay_conjecture="Test 2"
        )
        
        spectral = registry.list_by_category(ProblemCategory.SPECTRAL)
        assert len(spectral) == 1
        assert "test_problem" in spectral
    
    def test_list_solved_unsolved(self, registry):
        """Should list solved and unsolved separately."""
        solved = Framework(
            name="solved_problem",
            description="Solved",
            X_type=int,
            Local_type=int,
            Global_type=int,
            loc=lambda x: x,
            inv=lambda x: x
        )
        unsolved = Framework(
            name="unsolved_problem",
            description="Unsolved",
            X_type=int,
            Local_type=int,
            Global_type=int,
            loc=lambda x: x,
            inv=lambda x: x
        )
        
        registry.register(
            framework=solved,
            category=ProblemCategory.GEOMETRIC,
            clay_conjecture="Solved one",
            is_solved=True,
            solver="Someone",
            year_solved=2003
        )
        registry.register(
            framework=unsolved,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Unsolved one"
        )
        
        assert len(registry.list_solved()) == 1
        assert len(registry.list_unsolved()) == 1
        assert "solved_problem" in registry.list_solved()
        assert "unsolved_problem" in registry.list_unsolved()
    
    def test_add_bridge(self, registry, sample_framework):
        """Should add bridge to a framework."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Test"
        )
        
        bridge = Bridge(name="test_bridge", phi=lambda x: x)
        result = registry.add_bridge("test_problem", bridge)
        
        assert result is True
        bridges = registry.get_bridges("test_problem")
        assert len(bridges) == 1
        assert bridges[0].name == "test_bridge"
    
    def test_add_bridge_nonexistent(self, registry):
        """Should return False when adding bridge to nonexistent framework."""
        bridge = Bridge(name="test_bridge", phi=lambda x: x)
        result = registry.add_bridge("nonexistent", bridge)
        
        assert result is False
    
    def test_unregister(self, registry, sample_framework):
        """Should unregister a framework."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Test"
        )
        
        assert "test_problem" in registry
        result = registry.unregister("test_problem")
        assert result is True
        assert "test_problem" not in registry
    
    def test_get_statistics(self, registry, sample_framework):
        """Should return correct statistics."""
        registry.register(
            framework=sample_framework,
            category=ProblemCategory.SPECTRAL,
            clay_conjecture="Test"
        )
        
        stats = registry.get_statistics()
        assert stats["total"] == 1
        assert stats["unsolved"] == 1
        assert stats["solved"] == 0


if __name__ == '__main__':
    pytest.main([__file__, '-v'])
