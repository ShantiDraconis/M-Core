# Zero Saturation — unconditional mathematical core

Let x be an infinite word over an alphabet of size q >= 2. Let p(n) count its distinct contiguous factors of length n, and C_N(w) count occurrences wholly contained in the prefix of length N.

1. C_N(w) is nondecreasing in N by inclusion of occurrence sets.
2. A forbidden factor makes every word containing it forbidden.
3. If w has at most r occurrences, then at least q^m-r of its length-m right extensions are forbidden whenever q^m>r: each occurrence supplies exactly one extension.
4. Disjunctivity is equivalent to infinite recurrence of every finite word: the reverse implication is immediate; the forward follows from 3.
5. Define K(N) as the least positive length of an absent factor in the prefix. It exists since q^k>N for sufficiently large k. K(N) tends to infinity iff x is disjunctive: for each fixed k, finitely many words of length <=k have finite first occurrence positions iff all occur.
6. Normality implies disjunctivity by positive limiting frequency.
7. p(n+m)<=p(n)p(m), by splitting each factor into its prefix and suffix. Fekete's lemma gives h=lim log(p(n))/n=inf log(p(n))/n.
8. If a length-k word is forbidden, h<=log(q^k-1)/k<log(q). Conversely disjunctivity gives p(n)=q^n and h=log(q). Thus maximal factor entropy iff disjunctivity. This does not imply normality.

Pi specialization: q=10. No claim of disjunctivity, normality or forbidden words for Pi is established here. Finite prefix observations cannot discharge infinite claims.

Terminal gate: no RH, Beal, NS, PNP, BSD, Hodge or YM bridge proved. All 14 existing obligations unchanged. Kernel NOT_RUN. Proposed cross-domain transport must preserve exact hypotheses and conclusions; analogy is not a proof.
