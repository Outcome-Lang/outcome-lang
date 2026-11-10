# Eval image: the ol binary and LANGUAGE.md of one epoch, the agent loop, and the tasks'
# statements and hidden tests (no reference solutions, no examples). The model reaches
# only /work through its tools.
FROM python:3.12-slim-bookworm
RUN apt-get update && apt-get install -y --no-install-recommends libsqlite3-0 libgmp10 \
    && rm -rf /var/lib/apt/lists/*
COPY ol /usr/local/bin/ol
COPY LANGUAGE.md /eval/LANGUAGE.md
COPY harness /eval/harness
COPY tasks /eval/tasks
COPY std /work/std
RUN chmod +x /usr/local/bin/ol && useradd -m agent && mkdir -p /out && chown -R agent /work /out
USER agent
WORKDIR /work
CMD ["sh", "/eval/harness/entry.sh"]
