# Bounded-cut cancellation and positive closed Borel subsets

[Bounded cancellation](src/IU862NativeBoundedCancel.lean) discharges the exact comparison needed by the continuity receiver. [Compact inner positivity](src/IU862NativeCompactInner.lean) produces one internally Borel subset of positive mass whose complement is tape-open, on the exact same model and Borel law. This uses open approximation of the complement and two exact same-measure splits. It does not assert arbitrary completed regularity, degree-event zero-one, or the full theorem.

[Exact source and receipt order](receipts/compact-inner-source-order.tsv), [public provider order](receipts/compact-inner-provider-order.tsv), and [original strict output](receipts/compact-inner-strict-and-named.log) bind the stock Lean 4.35.0 trust-zero/Werror composite source run and six fresh direct kernel proof-term checks (standard three axioms only). No standalone new object or external checker is claimed.
