# Article 9 Preregistration & Analysis Plan

**Status:** PREREGISTERED (2026-08-26T01:09)  
**Purpose:** Freeze analysis specifications BEFORE examining data to prevent researcher degrees of freedom.  
**Principle:** Analyses must be fully specified before results are observed.

---

## Phase 1: Data Provenance & Partitioning

### Primary Dataset: Pi_314T Tail

- **Source:** Backblaze B2 S3 bucket `s3://pi-314-trillion/data/Pi - Dec - Chudnovsky - 99.ycd`
- **Extraction time:** 2026-08-25T17:15:26Z
- **File offset:** 210,505,347,072 bytes (last 20 MB of 210,526,318,592-byte file)
- **N total:** 45,261 decimal digits
- **Hash (SHA-256):** [to be computed during reproducibility phase]
- **Storage:** `/home/runner/work/pi-border-primes/pi-border-primes/data/pi_314T_tail_digits.txt`

### Data Partitioning (if sufficient data available)

**Planned split** (if N > 90,000 digits):
- **Discovery set:** First 50% of digits (N₁ = 22,631)
- **Confirmation set:** Second 50% of digits (N₂ = 22,630)

**Current status:** N = 45,261 < 90,000 threshold
- **Decision:** Use full N = 45,261 for all exploratory analyses
- **Limitation:** No true holdout confirmation possible with current dataset
- **Mitigation:** Apply aggressive multiple-testing correction to reflect this limitation

---

## Phase 2: Hypothesis Specifications (FROZEN)

All hypotheses are specified here BEFORE examining data results.

### H1: Digit Frequencies are Uniform

**Null hypothesis:**  
H₀^(freq): Each digit d ∈ {0,...,9} appears with probability p_d = 1/10

**Alternative hypothesis:**  
H₁^(freq): At least one digit has p_d ≠ 1/10

**Test statistic:**  
χ² = Σ_{d=0}^{9} (O_d - E_d)² / E_d
where O_d = observed count, E_d = N/10

**Distribution under H₀:**  
χ²(df=9) [with continuity note: appropriate for E_d ≥ 5, satisfied since E_d = 4526.1]

**Significance level:**  
α = 0.05 (standard)

**Decision rule:**  
Reject H₀ if χ² > 16.919 (95th percentile of χ²(df=9))

**Post-hoc analysis (only if rejected):**  
Apply pairwise tests for individual digits via Bonferroni:
- H₁^(d): p_d ≠ 1/10 for digit d
- Z_d = (O_d - E_d) / √(E_d × 0.9 × 1.1)
- Critical value (Bonferroni-corrected): α' = 0.05 / 10 = 0.005 (two-sided)

---

### H2: Shannon Entropy is Maximal

**Null hypothesis:**  
H₀^(ent): H = log₂(10) (maximum entropy, uniform digits)

**Alternative hypothesis:**  
H₁^(ent): H < log₂(10) (entropy deficit, non-uniformity)

**Test statistic:**  
H = -Σ p(d) log₂(p(d))

**Distribution under H₀:**  
Via Monte Carlo (n_sim = 10,000) under IID uniform null:
- Null model: Generate 10,000 sequences of length N with digit frequencies matching observed
- Empirical p-value: p = P(H_null ≤ H_obs)

**Monte Carlo parameters (FROZEN):**
- n_sim = 10,000 simulations
- seed = 42
- null_model = "iid_uniform"

**Significance level:**  
α = 0.05

**Decision rule:**  
Reject H₀ if p < 0.05

---

### H3: Autocorrelation is Null

**Null hypothesis:**  
H₀^(AC): C(lag) = 0.1 for all lag ∈ {1, 2, 3, 5, 10, 100, 1000}
(digits are IID, match by chance 10% of the time)

**Alternative hypothesis:**  
H₁^(AC): C(lag) ≠ 0.1 for at least one lag (departure from independence)

**Test statistics:**  
C_ℓ = (# positions i where digit[i] == digit[i+ℓ]) / (N - ℓ)

**Distribution under H₀:**  
Via analytical formula: C_ℓ ~ N(0.1, σ²_ℓ) where
σ_ℓ ≈ √[0.1 × 0.9 / (N - ℓ)]

**Lags tested (FROZEN):**  
ℓ ∈ {1, 2, 3, 5, 10, 100, 1000}

**Multiple-testing correction:**  
Bonferroni over 7 lags: α' = 0.05 / 7 ≈ 0.00714

**Decision rule:**  
Reject H₀^(AC) for lag ℓ if |Z_ℓ| > z_{1-α'/2} ≈ 2.813

**Z-score formula:**  
Z_ℓ = (C_ℓ - 0.1) / σ_ℓ

---

### H4: Minimum Sliding-Window Entropy is Extreme

**Null hypothesis:**  
H₀^(minH): The minimum window entropy H_min across all sliding windows is consistent with IID uniform null

**Alternative hypothesis:**  
H₁^(minH): H_min is anomalously low (evidence of structure in low-entropy block)

**Test statistic:**  
H_min = min_{i} H_window(i)
where H_window(i) = entropy of digits[i : i+w]

**Window parameters (FROZEN):**  
- Window size: w = 1,000 digits
- Window stride: 100 digits (10% overlap)
- Number of windows: N_w = ⌊(N - w) / stride⌋ + 1 = ⌊44,261 / 100⌋ + 1 = 443

**Distribution under H₀:**  
Via Monte Carlo (n_sim = 10,000):
- Generate null sequences (n_sim replicates)
- Compute H_min for each replicate
- Empirical p-value: p = P(H_min^null ≤ H_min^obs)

**Monte Carlo parameters (FROZEN):**
- n_sim = 10,000
- seed = 43 (different from H2)
- null_model = "iid_uniform"

**Significance level:**  
α = 0.05

**Decision rule:**  
Reject H₀ if p < 0.05

---

### H5: Gzip Compression Ratio Indicates Structure

**Null hypothesis:**  
H₀^(gzip): The gzip ratio R is consistent with IID uniform null

**Alternative hypothesis:**  
H₁^(gzip): R is anomalously low (sequence has compressible structure)

**Test statistic:**  
R = len(gzip.compress(digits, level=9)) / len(digits)

**Compression parameters (FROZEN):**  
- gzip level: 9 (maximum compression)
- algorithm: Python's gzip module (standard library)

**Distribution under H₀:**  
Via Monte Carlo (n_sim = 1,000; smaller because compression is slow):
- Generate null sequences
- Apply gzip compression
- Compute ratio for each
- Empirical p-value: p = P(R_null ≤ R_obs)

**Monte Carlo parameters (FROZEN):**
- n_sim = 1,000 (reduced for computational efficiency)
- seed = 44
- null_model = "iid_uniform"

**Significance level:**  
α = 0.05

**Decision rule:**  
Reject H₀ if p < 0.05

---

## Phase 3: Analysis Order (FROZEN)

Analyses are performed in this order. Results from each are recorded BEFORE proceeding to the next.

1. **Descriptive statistics:** Count digits, compute basic frequencies (no hypothesis test)
2. **Chi-squared test** (H1): Test uniformity of digit distribution
3. **Shannon entropy** (H2): Compute global entropy and test against null
4. **Autocorrelation** (H3): Test independence at specified lags with Bonferroni correction
5. **Sliding-window entropy** (H4): Test minimum window entropy against null
6. **Gzip compression** (H5): Test compression ratio against null

**Critical rule:** Do NOT examine results from step k before specifying analysis for step k+1.

---

## Phase 4: Multiple-Testing Correction (FROZEN)

**Number of independent hypothesis families:** 5 (H1–H5)

**Within-family corrections:**
- H1: No correction needed (single global χ² test)
- H2: No correction needed (single global entropy test)
- H3: Bonferroni over 7 lags
- H4: No correction needed (single test)
- H5: No correction needed (single test)

**Across-family correction:**
- **Method:** Bonferroni over all 5 families
- **Adjusted α:** α' = 0.05 / 5 = 0.01
- **Interpretation:** A hypothesis is "significant" only if p < 0.01

**Final significance thresholds (FROZEN):**
- χ² test: α = 0.05 (standard, since this is a single pre-specified test)
- Entropy test: p < 0.05 (single test)
- Autocorr tests: p < 0.05 / 7 ≈ 0.00714 per lag (Bonferroni within-family)
- Window entropy test: p < 0.05 (single test)
- Gzip test: p < 0.05 (single test)

---

## Phase 5: Robustness Tests (FROZEN)

For any hypothesis rejected at α = 0.05, test sensitivity to:

**For entropy:**
- Window size: w ∈ {500, 1000, 2000, 5000}
- Stride: stride ∈ {50, 100, 200}

**For autocorrelation:**
- Lag subset robustness: Test if significance persists with every other lag

**For digit frequencies:**
- First N/2, last N/2, middle half of sequence

**Decision rule:**  
A result is "robust" if significance survives at least 80% of parameter variations.

---

## Phase 6: Negative Controls (FROZEN)

Generate control sequences where NO proposed anomaly should appear:

**Control A: IID Uniform (pure random)**
- 10,000-digit sequence, digits drawn independently from Uniform({0,...,9})
- Seed: 100

**Control B: Shuffled Pi tail**
- Permutation of the original 45,261 digits
- Seed: 101

**Control C: Mathematical constant (Euler's number e)**
- First 45,261 decimal digits of e
- Source: mpmath.mp.dps = 45261; e_digits = mpmath.e
- Purpose: Check if digit patterns are universal to transcendental constants

**For each control, apply all tests from Phase 3.**

**Decision rule:**  
If a control produces the same "anomaly" as the original data, the anomaly is not specific to Pi.

---

## Phase 7: Riemann / Zeta Connection Testing (FROZEN)

**Status:** NOT YET SPECIFIED

**Rationale:** No pre-specified mapping between Pi digit statistics and Riemann zero distribution exists in the literature.

**Future work (if a mapping is discovered):**
1. Specify the transformation T(π) → statistic
2. Specify the zeta statistic Z (e.g., spacing of critical line zeros)
3. Define null H₀^(ζ): T(π) ⊥ Z
4. Design association test (e.g., permutation test, mutual information, correlation)
5. Preregister the test before examining results
6. Execute on held-out data if possible

**Current decision:** Do NOT attempt Riemann connection at this stage. Document the absence of a pre-specified hypothesis.

---

## Summary Table

| Phase | Hypothesis | Test | Correction | Threshold | Outcome |
|-------|-----------|------|-----------|-----------|---------|
| 2.1 | H₀^(freq): Uniform digits | χ²(df=9) | None | α=0.05 | TBD |
| 2.2 | H₀^(ent): Max entropy | MC vs IID | None | p<0.05 | TBD |
| 2.3 | H₀^(AC): Independence | Z-test (7 lags) | Bonferroni | α'=0.00714 | TBD |
| 2.4 | H₀^(minH): Min entropy | MC vs IID | None | p<0.05 | TBD |
| 2.5 | H₀^(gzip): Low ratio | MC vs IID | None | p<0.05 | TBD |

---

**Preregistration Status:** LOCKED (2026-08-26T01:09)  
**Modifications after this timestamp:** Document as post-hoc analysis, not confirma predefined tests.

---

*This document is meant to be immutable. Any deviation from this plan must be explicitly recorded and labeled as exploratory, not confirmatory.*
