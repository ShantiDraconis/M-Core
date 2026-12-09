FROM node:22-bookworm-slim
WORKDIR /app
COPY atk-kernel/mcnf/ ./atk-kernel/mcnf/
COPY atk-kernel/scripts/ ./atk-kernel/scripts/
COPY atk-kernel/ATK/ ./atk-kernel/ATK/
ENV NODE_ENV=production MCORE_STATE_DIR=/data
RUN mkdir -p /data
CMD ["node","atk-kernel/mcnf/continuous_runner.mjs"]
