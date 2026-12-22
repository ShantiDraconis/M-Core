"""
LG-Math-OS Component Registry

This module provides a registry for tracking framework instances, bridges,
and other components of the Local-Global Mathematical Operating System.
"""

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Any, Type
from enum import Enum
import json
from datetime import datetime


class ComponentType(Enum):
    """Types of components that can be registered."""
    FRAMEWORK = "framework"
    BRIDGE = "bridge"
    OPERATOR = "operator"
    CONJECTURE = "conjecture"
    THEOREM = "theorem"
    DATA = "data"


@dataclass
class ComponentInfo:
    """Information about a registered component."""
    name: str
    component_type: ComponentType
    description: str
    version: str = "1.0.0"
    created_at: str = field(default_factory=lambda: datetime.now().isoformat())
    metadata: Dict[str, Any] = field(default_factory=dict)
    
    def to_dict(self) -> dict:
        """Convert to dictionary representation."""
        return {
            "name": self.name,
            "type": self.component_type.value,
            "description": self.description,
            "version": self.version,
            "created_at": self.created_at,
            "metadata": self.metadata
        }


class Registry:
    """
    Central registry for LG-Math-OS components.
    
    Tracks all registered frameworks, bridges, operators, and other
    components used in the system.
    """
    
    def __init__(self):
        """Initialize an empty registry."""
        self._components: Dict[str, ComponentInfo] = {}
        self._instances: Dict[str, Any] = {}
        self._type_index: Dict[ComponentType, List[str]] = {
            ct: [] for ct in ComponentType
        }
    
    def register(
        self,
        name: str,
        component_type: ComponentType,
        description: str,
        instance: Optional[Any] = None,
        **metadata
    ) -> ComponentInfo:
        """
        Register a component in the registry.
        
        Args:
            name: Unique name for the component
            component_type: Type of the component
            description: Human-readable description
            instance: Optional actual instance of the component
            **metadata: Additional metadata
            
        Returns:
            ComponentInfo for the registered component
            
        Raises:
            ValueError: If a component with this name already exists
        """
        if name in self._components:
            raise ValueError(f"Component '{name}' already registered")
        
        info = ComponentInfo(
            name=name,
            component_type=component_type,
            description=description,
            metadata=metadata
        )
        
        self._components[name] = info
        self._type_index[component_type].append(name)
        
        if instance is not None:
            self._instances[name] = instance
        
        return info
    
    def get(self, name: str) -> Optional[ComponentInfo]:
        """
        Get component information by name.
        
        Args:
            name: Component name
            
        Returns:
            ComponentInfo or None if not found
        """
        return self._components.get(name)
    
    def get_instance(self, name: str) -> Optional[Any]:
        """
        Get the actual instance of a component.
        
        Args:
            name: Component name
            
        Returns:
            The component instance or None if not found/no instance
        """
        return self._instances.get(name)
    
    def list_by_type(self, component_type: ComponentType) -> List[str]:
        """
        List all components of a given type.
        
        Args:
            component_type: Type to filter by
            
        Returns:
            List of component names
        """
        return self._type_index[component_type].copy()
    
    def list_all(self) -> List[str]:
        """
        List all registered component names.
        
        Returns:
            List of all component names
        """
        return list(self._components.keys())
    
    def unregister(self, name: str) -> bool:
        """
        Remove a component from the registry.
        
        Args:
            name: Component name
            
        Returns:
            True if removed, False if not found
        """
        if name not in self._components:
            return False
        
        info = self._components.pop(name)
        self._type_index[info.component_type].remove(name)
        self._instances.pop(name, None)
        
        return True
    
    def summary(self) -> str:
        """
        Generate a summary of the registry contents.
        
        Returns:
            Human-readable summary string
        """
        lines = ["LG-Math-OS Component Registry", "=" * 40]
        
        for ct in ComponentType:
            names = self._type_index[ct]
            if names:
                lines.append(f"\n{ct.value.upper()}S ({len(names)}):")
                for name in names:
                    info = self._components[name]
                    lines.append(f"  • {name}: {info.description[:50]}...")
        
        lines.append(f"\nTotal components: {len(self._components)}")
        return "\n".join(lines)
    
    def to_json(self) -> str:
        """
        Export registry to JSON.
        
        Returns:
            JSON string representation
        """
        data = {
            "components": {
                name: info.to_dict() 
                for name, info in self._components.items()
            }
        }
        return json.dumps(data, indent=2)
    
    @classmethod
    def from_json(cls, json_str: str) -> "Registry":
        """
        Create a registry from JSON.
        
        Args:
            json_str: JSON string representation
            
        Returns:
            New Registry instance
        """
        data = json.loads(json_str)
        registry = cls()
        
        for name, info_dict in data.get("components", {}).items():
            registry.register(
                name=name,
                component_type=ComponentType(info_dict["type"]),
                description=info_dict["description"],
                version=info_dict.get("version", "1.0.0"),
                **info_dict.get("metadata", {})
            )
        
        return registry


# Global registry instance
_global_registry = Registry()


def get_global_registry() -> Registry:
    """Get the global component registry."""
    return _global_registry


def register_framework(name: str, description: str, instance=None, **metadata):
    """Convenience function to register a framework."""
    return _global_registry.register(
        name, ComponentType.FRAMEWORK, description, instance, **metadata
    )


def register_bridge(name: str, description: str, instance=None, **metadata):
    """Convenience function to register a bridge."""
    return _global_registry.register(
        name, ComponentType.BRIDGE, description, instance, **metadata
    )


if __name__ == "__main__":
    # Demo
    print("LG-Math-OS Registry Demo")
    print("=" * 40)
    
    # Register some example components
    register_framework(
        "RH_Framework",
        "Riemann Hypothesis local-global framework",
        domain="analytic_number_theory"
    )
    
    register_framework(
        "PvsNP_Framework",
        "P vs NP complexity framework",
        domain="computational_complexity"
    )
    
    register_bridge(
        "RH_PvsNP_Bridge",
        "Candidate bridge between RH and P vs NP frameworks",
        source="RH_Framework",
        target="PvsNP_Framework"
    )
    
    print(_global_registry.summary())
