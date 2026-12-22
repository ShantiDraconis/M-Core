# Railway readiness audit — 2026-12-08

## Observed deployment states
- Director 23900605-c9a1-4e20-965e-4c6bf169fa03: SUCCESS. Probe: 154 registered agents, 34 missions, stored gap 139, no certificate.
- Lean preflight d7ddcf1d-2c59-4d8d-b525-5df3064aa017: build smoke PASS, runtime CRASHED. Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Lake 5.0.0-src+eb6cafb.
- Mathlib 5ccd68ff-18df-4863-8725-c1e2eb8d857b: build cache and import PASS, runtime CRASHED. Exact pin 56a005855ea17e0b0958f73ec801ae140b0a1679, 3234/3234 archives decompressed. MATHLIB_TARGET_CACHE_PRESENT and MATHLIB_IMPORT_SMOKE_PASS. shantiMathlibSmoke depends on propext, Classical.choice, Quot.sound.
- Both Lean runtime errors: failed to create thread: Resource temporarily unavailable. This is not proof failure; the low-limit runtime cannot be treated as verified. No automatic retries. GRH Dockerfile deliberately exports only textual audit results, not the Lean process.

## Readiness and limits
- GRH remains staged, never deployed. External proof pin 72fead102f663d5c7a407964a13dc0cf9d977207. Eight upstream transitive dependency revisions match exactly. Main compilation and five-theorem axiom audit unexecuted.
- The Free plan documents three services per project and a 4 GB final image cap: verify actual workspace plan before committing fourth service; if necessary, reuse an existing stopped service with user's approval, rather than upgrading automatically. Do not remove previous services without authorization.
- Railway pricing documents free service builds: https://docs.railway.com/pricing/plans . No verified invoice, workspace plan, or monetary hard limit is available from the connector. Dashboard: https://railway.com/account/usage . CLI for an authenticated owner: railway usage limit status ; railway usage limit set --target workspace --soft 5 --hard 10 . Preserve lower existing limits and do not upgrade.
- First GRH build timeout 2700s; upstream README recommends 1–2h at 12 cores and 24GB. Cache hit not guaranteed across services. No full Mathlib source build intended; missing import blocks further stages.
- No mathematical gate promotion. FINAL_ROOT remains null. No new runtime or compilation was triggered during this audit.
