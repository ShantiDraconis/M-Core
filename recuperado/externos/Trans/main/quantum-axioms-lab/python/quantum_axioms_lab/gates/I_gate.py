"""Definition of a symbolic I-gate for Qiskit.

This is a placeholder: here you can encode I as a phase,
conditional operation, or composite gate.
"""

from __future__ import annotations

from qiskit.circuit import Gate, QuantumCircuit, QuantumRegister


class IGate(Gate):
    """Symbolic I-gate for I = 0/0 (placeholder)."""

    def __init__(self) -> None:
        super().__init__("I_symb", 1, [])

    def _define(self) -> None:
        """Define decomposition in terms of standard gates (placeholder)."""
        q = QuantumRegister(1, "q")
        qc = QuantumCircuit(q, name="I_symb")
        # TODO: choose a concrete decomposition (e.g., phase / identity variant)
        # For now, act as identity.
        self.definition = [(Gate("id", 1, []), [q[0]], [])]


def apply_I_gate(circuit: QuantumCircuit, qubit: int) -> QuantumCircuit:
    """Convenience helper to append an IGate to a circuit."""
    circuit.append(IGate(), [qubit])
    return circuit
