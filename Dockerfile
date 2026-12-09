FROM node:22-bookworm-slim
WORKDIR /app
COPY atk-kernel/mcnf/ ./atk-kernel/mcnf/
COPY atk-kernel/scripts/ ./atk-kernel/scripts/
COPY atk-kernel/ATK/ ./atk-kernel/ATK/
ENV NODE_ENV=production MCORE_STATE_DIR=/data MCORE_WORKER=/app/atk-kernel/mcnf/math_worker.mjs
RUN mkdir -p /data && chmod +x /app/atk-kernel/mcnf/math_worker.mjs
# Run one dispatch batch until a genuine proof-producing worker is integrated.
CMD ["node","atk-kernel/mcnf/shanti_director.mjs","team","run","/app/atk-kernel/mcnf/math_worker.mjs","/data/dispatch-v1","1"]
