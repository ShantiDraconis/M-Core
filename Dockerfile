FROM node:22-bookworm-slim
WORKDIR /app
COPY atk-kernel/mcnf/ ./atk-kernel/mcnf/
COPY atk-kernel/scripts/ ./atk-kernel/scripts/
COPY atk-kernel/ATK/ ./atk-kernel/ATK/
RUN mkdir -p /data && chmod +x /app/atk-kernel/mcnf/math_worker.mjs
CMD ["node","atk-kernel/mcnf/guided_batch.mjs"]
