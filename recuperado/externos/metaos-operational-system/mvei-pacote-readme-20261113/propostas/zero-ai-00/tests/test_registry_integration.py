"""
Tests for registry integration functionality.
"""

import sys
import os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '../src')))

from core.registry_integration import (
    RegistryReader,
    RegistryWriter,
    RegistryIntegration
)


def test_registry_reader_initialization():
    """Test that RegistryReader can be initialized."""
    reader = RegistryReader()
    assert reader is not None


def test_registry_reader_locate():
    """Test that RegistryReader can attempt to locate registry."""
    reader = RegistryReader()
    # May return None if registry not found, which is OK for placeholder
    result = reader.locate_registry()
    # Verify the method returns either a Path object or None
    from pathlib import Path
    assert result is None or isinstance(result, Path)


def test_registry_reader_service_catalog():
    """Test that RegistryReader can read service catalog."""
    reader = RegistryReader()
    catalog = reader.read_service_catalog()
    
    assert isinstance(catalog, dict)
    assert "status" in catalog or "services" in catalog


def test_registry_writer_initialization():
    """Test that RegistryWriter can be initialized."""
    writer = RegistryWriter()
    assert writer is not None


def test_registry_writer_register_capability():
    """Test that RegistryWriter can register capabilities."""
    writer = RegistryWriter()
    result = writer.register_agent_capability(
        "test_agent",
        ["capability1", "capability2"],
        {"version": "1.0"}
    )
    # Placeholder implementation returns True
    assert result is True


def test_registry_integration():
    """Test the combined RegistryIntegration class."""
    integration = RegistryIntegration()
    assert integration.reader is not None
    assert integration.writer is not None


def test_registry_sync():
    """Test registry synchronization."""
    integration = RegistryIntegration()
    result = integration.sync_with_registry()
    
    assert isinstance(result, dict)
    assert "services_discovered" in result
    assert "status_updated" in result


def test_discover_dependencies():
    """Test dependency discovery."""
    integration = RegistryIntegration()
    deps = integration.discover_dependencies()
    
    assert isinstance(deps, list)
    # Placeholder returns at least the core dependencies
    assert len(deps) >= 2


if __name__ == "__main__":
    # Run basic tests
    print("Running registry integration tests...")
    
    test_registry_reader_initialization()
    print("✓ RegistryReader initialization")
    
    test_registry_reader_locate()
    print("✓ RegistryReader locate")
    
    test_registry_reader_service_catalog()
    print("✓ RegistryReader service catalog")
    
    test_registry_writer_initialization()
    print("✓ RegistryWriter initialization")
    
    test_registry_writer_register_capability()
    print("✓ RegistryWriter register capability")
    
    test_registry_integration()
    print("✓ RegistryIntegration")
    
    test_registry_sync()
    print("✓ Registry sync")
    
    test_discover_dependencies()
    print("✓ Discover dependencies")
    
    print("\nAll registry tests passed!")
