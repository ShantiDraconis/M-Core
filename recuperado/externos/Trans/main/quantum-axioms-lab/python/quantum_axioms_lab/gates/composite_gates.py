"""Composite gates combining I-gate with standard gates."""

from __future__ import annotations

from qiskit import QuantumCircuit

from quantum_axioms_lab.gates.I_gate import apply_I_gate


def H_then_I(circ: QuantumCircuit, qubit: int) -> QuantumCircuit:
    """Apply H then I on a single qubit (placeholder pattern)."""
    circ.h(qubit)
    apply_I_gate(circ, qubit)
    return circ
