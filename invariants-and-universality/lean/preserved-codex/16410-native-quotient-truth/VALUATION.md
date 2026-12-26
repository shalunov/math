# Internally realized valuation on the Cohen quotient (scoped §16.4.10)

The actual quotient and ordinary supplied filter are unchanged. The
existing generic object and quotient Power Set proofs are exact public
at 5a91df245d7b792b148be772ab33730a187cf5cf under
`invariants-and-universality/lean/preserved-codex/16410-native-quotient-truth/`.
The unchanged original Pairing endpoint is exact in `IU11121Union.lean`,
public pin 605648919bcbb450787b42a0b6dbea69db6ad4f1 under
`invariants-and-universality/lean/preserved-codex/11121-forcing-calculations/src/`.
Its four already published chain members are mounted unchanged; only
Pairing from that module is used. Lean 4.35.0 / Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679.

- **CohenValChart16410**: ground Replacement constructs exact graph
  entries for each raw name in a genuine internally transitive domain:
  the pair name (check σ, σ), at the weakest original condition.
  There is a separate actual range name, and both realized member
  characterizations. No input mentions the particular external filter
  when the ground names are built.
- **CohenLiteralVal16410**: the resulting graph is a literal internal
  Map with its actual Skolem application in any faithful presentation
  with the exact Extensionality, Pairing and Application laws.
  `cohen_literal_val` establishes every original Sets.Val clause in
  both directions. `cohen_quotient_generic_pair_with_val` discharges
  the exact GenericPair.generated field, with no valuation hypothesis.
- **CohenQuotientCarrier16410**: actual Sets carrier on this quotient,
  using proven elementary operations unchanged and check images for
  the four ordinal constants. `concrete_ordinary_filter_val_generated`
  proves the literal internal Val generation of every object for the
  same supplied ordinary filter. `concrete_cohen_generic_pair` takes
  only the genuine ZFC laws for this exact carrier; no missing
  carrier equivalence, inclusion, filter or Val premise is hidden.

The independent ground TransitiveCover remains explicit. This does
not prove quotient Choice or the remaining cardinal specifications,
full ExtensionRealization, SIN, central omission, or the numbered
theorem. All three strict builds (-j1 --trust=0 -DwarningAsError=true)
and all three independent named leanchecker replays exited 0.
All 17 endpoint reports are within the standard allowlist: two no
axioms, three two-axiom reports, twelve the full standard trio.
