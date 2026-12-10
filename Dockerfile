FROM python:3.12-slim-bookworm
# The image includes the repository's pinned Lean toolchain, not Mathlib.
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --create-home --uid 10001 --shell /bin/bash leanduet
ENV HOME=/home/leanduet ELAN_HOME=/home/leanduet/.elan
ENV PATH="/home/leanduet/.elan/bin:${PATH}"
WORKDIR /opt/leanduet
COPY --chown=leanduet:leanduet lean-toolchain ./
USER leanduet
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --default-toolchain none \
    && rm /tmp/elan-init.sh \
    && lean --version
COPY --chown=leanduet:leanduet server.py semantic.py lean_lsp.py native_environment.py file_workspace.py ./
COPY --chown=leanduet:leanduet web/ web/
COPY --chown=leanduet:leanduet lean/ lean/
COPY --chown=leanduet:leanduet examples/ examples/
COPY --chown=leanduet:leanduet LICENSE ./
LABEL org.opencontainers.image.source="https://github.com/Liangebra/leanduet"
EXPOSE 8765
ENTRYPOINT ["python", "server.py", "--container-bind"]
