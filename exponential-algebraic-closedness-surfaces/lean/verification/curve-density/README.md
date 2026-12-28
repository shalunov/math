# Verification of the curve branch of Theorem 1(ii)

[The curve theorem](../../EACCurveDensity.lean#L10) gives Zariski density of actual exponential pairs in arbitrary positive ambient dimension for the closed irreducible free rotund case with additive image dimension one. The [closed-set avoidance form](../../EACCurveDensity.lean#L14) has the same assumptions. Neither strict rotundity nor a numerical Schanuel premise is used.

The [original receipt](receipt.json), [named axiom output](endpoint-axioms.txt), [independent stock-kernel output](endpoint-replay.log), and [source hashes](endpoint.sha256) describe the standalone checked [curve revision](https://github.com/shalunov/math/tree/c05098c7ad305c4690377e0ecfaa344b2e6cc76e/exponential-algebraic-closedness-surfaces/lean). The receipt covers 101,097 reachable declarations at trust zero, with only the three standard axioms. The six curve sources are byte-identical here. The historical checksum for `lakefile.toml` applies to that topic revision; the current checkout also contains the independently checked strict-surface sources and its additional default target.

In the pinned Lean project, run `lake build` and then `bash verification/curve-density/replay.sh endpoint`. These are replay instructions for the integrated checkout, not a claim that its combined build or a combined theorem was already checked.
