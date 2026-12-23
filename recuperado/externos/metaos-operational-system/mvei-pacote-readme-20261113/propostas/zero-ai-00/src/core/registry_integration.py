"""
Registry integration for Zero AI 00.

This module provides functionality to read and interact with the Universe-0-0
hub registry, allowing Zero AI 00 to discover services, read configurations,
and integrate with the broader ecosystem.
"""

import json
import os
from pathlib import Path
from typing import Any, Dict, List, Optional


class RegistryReader:
    """
    Reads and parses registry files from the hub-registry.
    
    This class provides methods to:
    - Read service catalog files
    - Parse metadata and configurations
    - Discover available ecosystem components
    """
    
    def __init__(self, registry_path: Optional[str] = None):
        """
        Initialize the registry reader.
        
        Args:
            registry_path: Path to the hub-registry directory.
                          If None, will look for it in common locations.
        """
        self.registry_path = registry_path
        self._cache: Dict[str, Any] = {}
        
    def locate_registry(self) -> Optional[Path]:
        """
        Attempt to locate the hub-registry directory.
        
        Returns:
            Path to registry if found, None otherwise
        """
        if self.registry_path:
            return Path(self.registry_path)
        
        # Check common locations
        possible_paths = [
            Path("../hub-registry"),
            Path("../../hub-registry"),
            Path.home() / "hub-registry",
            Path("/opt/universe-0-0/hub-registry"),
        ]
        
        for path in possible_paths:
            if path.exists() and path.is_dir():
                return path
        
        return None
    
    def read_service_catalog(self, catalog_name: str = "services.json") -> Dict[str, Any]:
        """
        Read the service catalog from the registry.
        
        Args:
            catalog_name: Name of the catalog file to read
            
        Returns:
            Dictionary containing service catalog data
        """
        # Placeholder implementation
        registry_path = self.locate_registry()
        
        if not registry_path:
            return {
                "status": "registry_not_found",
                "message": "Hub registry not located. Using placeholder data.",
                "services": []
            }
        
        catalog_file = registry_path / catalog_name
        
        if not catalog_file.exists():
            return {
                "status": "catalog_not_found",
                "message": f"Catalog file {catalog_name} not found in registry.",
                "services": []
            }
        
        try:
            with open(catalog_file, 'r') as f:
                return json.load(f)
        except Exception as e:
            return {
                "status": "error",
                "message": f"Error reading catalog: {str(e)}",
                "services": []
            }
    
    def get_service_metadata(self, service_name: str) -> Optional[Dict[str, Any]]:
        """
        Get metadata for a specific service.
        
        Args:
            service_name: Name of the service
            
        Returns:
            Service metadata dictionary, or None if not found
        """
        # Placeholder implementation
        catalog = self.read_service_catalog()
        
        if "services" in catalog:
            for service in catalog["services"]:
                if service.get("name") == service_name:
                    return service
        
        return None
    
    def list_available_services(self) -> List[str]:
        """
        List all available services in the registry.
        
        Returns:
            List of service names
        """
        # Placeholder implementation
        catalog = self.read_service_catalog()
        
        if "services" in catalog:
            return [service.get("name", "unknown") for service in catalog["services"]]
        
        return []


class RegistryWriter:
    """
    Writes data back to the registry.
    
    This class allows Zero AI 00 to:
    - Register its capabilities
    - Update status information
    - Publish AI-generated insights
    """
    
    def __init__(self, registry_path: Optional[str] = None):
        """
        Initialize the registry writer.
        
        Args:
            registry_path: Path to the hub-registry directory
        """
        self.registry_path = registry_path
        
    def register_agent_capability(
        self, 
        agent_name: str, 
        capabilities: List[str],
        metadata: Optional[Dict[str, Any]] = None
    ) -> bool:
        """
        Register an agent's capabilities in the registry.
        
        Args:
            agent_name: Name of the agent
            capabilities: List of capability descriptions
            metadata: Optional additional metadata
            
        Returns:
            True if registration successful, False otherwise
        """
        # Placeholder implementation
        # In a real implementation, this would write to a registry file
        
        registration_data = {
            "agent": agent_name,
            "capabilities": capabilities,
            "metadata": metadata or {},
            "registered_by": "zero-ai-00"
        }
        
        # TODO: Write to registry file in JSON format
        # Implementation will write to {registry_path}/agents/{agent_name}.json
        # For now, just return True to indicate placeholder success
        return True
    
    def update_status(self, status_data: Dict[str, Any]) -> bool:
        """
        Update Zero AI 00 status in the registry.
        
        Args:
            status_data: Dictionary containing status information
            
        Returns:
            True if update successful, False otherwise
        """
        # Placeholder implementation
        # Would update a status file in the registry
        return True


class RegistryIntegration:
    """
    High-level integration with the hub-registry.
    
    Combines reading and writing functionality for complete registry integration.
    """
    
    def __init__(self, registry_path: Optional[str] = None):
        """
        Initialize the registry integration.
        
        Args:
            registry_path: Path to the hub-registry directory
        """
        self.reader = RegistryReader(registry_path)
        self.writer = RegistryWriter(registry_path)
        
    def sync_with_registry(self) -> Dict[str, Any]:
        """
        Synchronize with the registry: read configuration and write status.
        
        Returns:
            Dictionary containing sync results
        """
        # Read from registry
        services = self.reader.list_available_services()
        
        # Update our status
        status_updated = self.writer.update_status({
            "component": "zero-ai-00",
            "status": "active",
            "available_services": services
        })
        
        return {
            "services_discovered": len(services),
            "status_updated": status_updated,
            "services": services
        }
    
    def discover_dependencies(self) -> List[str]:
        """
        Discover services that Zero AI 00 depends on.
        
        Returns:
            List of dependency service names
        """
        # Placeholder: Would read from registry to find dependencies
        return [
            "universe-0-0-core",
            "hub-registry"
        ]
    
    def publish_insights(self, insights: List[Dict[str, Any]]) -> bool:
        """
        Publish AI-generated insights to the registry.
        
        Args:
            insights: List of insight dictionaries
            
        Returns:
            True if publish successful, False otherwise
        """
        # Placeholder implementation
        # Would write insights to a registry file for other services to consume
        return True
