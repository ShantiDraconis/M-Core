FROM node:22-bookworm-slim
WORKDIR /app
COPY atk-kernel/mcnf/ ./atk-kernel/mcnf/
COPY atk-kernel/scripts/ ./atk-kernel/scripts/
COPY atk-kernel/ATK/ ./atk-kernel/ATK/
ENV NODE_ENV=production
USER node
# Deterministic, read-only build check. No Lean installation or remote workers.
RUN node atk-kernel/mcnf/shanti_director.mjs team probe > /tmp/shanti-probe.json && node -e 'const r=require("/tmp/shanti-probe.json"); console.log(JSON.stringify({registry_count:r.registry_count,mission_count:r.mission_count,stored_gap:r.stored_gap,certificate_issued:r.certificate_issued})); if(r.certificate_issued!==false)process.exit(1)'
# One-shot diagnostic only, no listener, no recurrent service.
CMD ["node","atk-kernel/mcnf/shanti_director.mjs","team","probe"]
