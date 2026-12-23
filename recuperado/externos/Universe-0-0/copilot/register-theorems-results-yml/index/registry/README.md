# 📚 Universe-0-0 Registry System

## Overview

The Registry System is the central index for all mathematical results, agents, problems, and axioms in the Universal Mathematical Operating System. It ensures that every theorem, proof, and result is properly tracked, reviewed, and connected to the broader mathematical framework.

## Directory Structure

```
index/registry/
├── README.md           # This documentation
├── problems.yml        # The six Millennium Problems
├── agents.yml          # 14 specialized reviewer agents
├── results.yml         # Master index of all theorems/results
├── cross-review.yml    # Cross-domain review relationships
└── axioms.yml          # Complete axiom system (T₀/₀)
```

## Registry Files

### 1. `problems.yml` - Millennium Problems Registry

Defines the six Millennium Problems tracked by Universe-0-0:

| ID | Problem | Category | Status |
|----|---------|----------|--------|
| RH | Riemann Hypothesis | Number Theory | Open |
| NS | Navier-Stokes | PDEs | Open |
| BSD | Birch and Swinnerton-Dyer | Algebraic Geometry | Open |
| YM | Yang-Mills | Quantum Field Theory | Open |
| HODGE | Hodge Conjecture | Algebraic Geometry | Open |
| PvsNP | P versus NP | Computational Complexity | Open |

**Schema includes:**
- Formal mathematical statements
- Key mathematical objects
- Connections to other problems
- Guardian agents
- Axioms required (classical and symbolic)
- Key references

### 2. `agents.yml` - Mathematical Agents Registry

Defines 14 specialized AI reviewer agents:

**Problem-Specific Guardians (Priority 1):**
- `agent-RH` - Riemann Hypothesis Guardian
- `agent-NS` - Navier-Stokes Guardian
- `agent-BSD` - BSD Conjecture Guardian
- `agent-YM` - Yang-Mills Guardian
- `agent-HODGE` - Hodge Conjecture Guardian
- `agent-COMPLEXITY` - P vs NP Guardian

**Cross-Domain Experts (Priority 2):**
- `agent-ANALYTIC` - Analytic Methods Expert
- `agent-PDE` - PDE Methods Expert
- `agent-ALGEBRAIC` - Algebraic Geometry Expert
- `agent-TOPOLOGY` - Topology Expert
- `agent-PHYSICS` - Mathematical Physics Expert
- `agent-COMPUTATION` - Computational Methods Expert

**Symbolic Framework Agents (Priority 1):**
- `agent-SBFE` - SBFE Framework Expert (oversees all)
- `agent-I-CONSTANT` - I-Constant Expert (oversees all)

**Schema includes:**
- Capabilities and review criteria
- Verification methods (formal, numerical, analytical)
- Axioms expertise
- Communication protocols

### 3. `results.yml` - Theorems Registry

The **heart** of the system. Every mathematical result MUST be registered here.

**Schema:**
```yaml
- id: PROBLEM-SHORT-NAME       # Unique identifier
  problem: RH/NS/BSD/YM/HODGE/PvsNP
  mode: classical | symbolic
  title: "Descriptive title"
  status: draft | proved | checked | published
  description: "What this result establishes"
  repositories:
    - name: Universe-0-0
      path: "path/to/files"
      branch: main
  agents: [agent-1, agent-2]
  created: YYYY-MM-DD
  updated: YYYY-MM-DD
```

**Golden Rule:** Every result created with Copilot MUST get an ID and entry in `results.yml`.

### 4. `cross-review.yml` - Cross-Review Registry

Defines which agents must review results from other problem domains.

**Features:**
- Mathematical justification for each cross-review
- Specific review focus areas
- Priority levels (1 = required, 2 = recommended, 3 = optional)
- Review protocols and sequences
- Consensus requirements

**Example relationships:**
- RH ↔ BSD (L-function connections)
- NS ↔ YM (Field equation parallels)
- BSD ↔ HODGE (Algebraic geometry overlap)
- RH ↔ PvsNP (Derandomization implications)

### 5. `axioms.yml` - Axioms Registry

Complete axiom system T₀/₀ organized by category:

**Foundation Axioms (A0.x):**
- A0.1: Existence of ℝ
- A0.2: Existence of ℂ
- A0.3: Existence of ζ

**I-Constant Axioms (A1-A6):**
- A1: Existence of I
- A2: Externality (I ∉ ℂ)
- A3: Commutativity
- A4: Idempotence (I² = I)
- A5: Collapse Fixation (Δ(I) = I)
- A6: Phase Structure (I ∈ [0,1])

**Collapse Axioms:**
- RH-Collapse: Anomalous zero → I = 1
- NS-Collapse: Blow-up → I → 1
- Coherence: I ≠ 1 in coherent phase

**Geometric Axioms (G1-G3):**
- G1: Metric Existence
- G2: Cone Correspondence
- G3: Smooth Limit

## Validation

### Running the Registry Checker

```bash
python scripts/check-registry.py
```

This validates:
- All problem IDs in results.yml exist in problems.yml
- All agent IDs exist in agents.yml
- Cross-review references are valid
- Guardian agents exist

### CI Integration

The `validate-registry` GitHub workflow automatically checks registry consistency on every PR.

## Usage Guidelines

### Adding a New Result

1. Create your theorem/proof in the appropriate `articles/` directory
2. Add an entry to `results.yml` with:
   - Unique ID following pattern `PROBLEM-SHORT-NAME`
   - Correct problem and mode
   - Appropriate agents
   - Status = `draft`
3. Run `python scripts/check-registry.py` to validate
4. Create PR using the template (auto-populates agents)

### Creating Issues

Use the **Millennium Problem** issue template which includes:
- Problem dropdown
- Mode selection
- Agent checkboxes
- Result ID field

### Creating Pull Requests

The PR template includes:
- Problem and mode checkboxes
- All 14 agent checkboxes
- Results registry section
- Axioms documentation
- Validation checklist

## Mathematical Framework

### T₀/₀ Theory

```
T₀/₀ = ZFC + Analysis + I-Axioms
```

Where:
- **ZFC**: Standard set theory foundation
- **Analysis**: Real/complex analysis axioms
- **I-Axioms**: A1-A6 + Collapse Axioms + Geometric Axioms

### Consistency

**Theorem:** If ZFC is consistent, then T₀/₀ is consistent.

### Dependency Diagram

```
ZFC
 ↓
A0.1 (ℝ) ← A0.2 (ℂ) ← A0.3 (ζ)
 ↓
A1 (∃I) ← A2 (Externality) ← A3 (Commutativity)
 ↓
A4 (I²=I) ← A5 (Δ(I)=I) ← A6 (Phase)
 ↓
G1 (Metric) ← G2 (Cone) ← G3 (Smooth)
 ↓
RH-Collapse / NS-Collapse / Coherence
```

## Agent Review Protocol

### Standard Review Sequence

1. **Primary Guardian**: Domain correctness
2. **Expert Agent**: Methodology verification
3. **Cross-Domain Agent**: Connection consistency
4. **agent-SBFE**: Symbolic framework validation
5. **agent-I-CONSTANT**: Final I-constant consistency

### Consensus Requirements

- All Priority-1 reviewers must approve
- Disagreements escalate to `agent-SBFE`
- Final sign-off from framework agents

## References

- `docs/formal-axioms.md` - Complete T₀/₀ axiom system
- `docs/rigor-roadmap.md` - Formalization roadmap
- `docs/architecture.md` - System architecture
- `articles/i-constant-core` - I = 0/0 framework
- `articles/sbfe-field-equation` - SBFE documentation

---

*This registry system is the kernel of the Universal Mathematical Operating System. Every theorem, proof, and result must be properly registered to ensure mathematical coherence and traceability.*
