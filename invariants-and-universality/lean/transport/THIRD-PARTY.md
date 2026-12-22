# Third-party source

- **Atlas finite flow.** `MathlibExt/Combinatorics/Graph/MaxFlowMinCut.lean`
  is unchanged. Copyright Meta Platforms, Inc. and affiliates. Its source
  is the [pinned Atlas snapshot](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Combinatorics/Graph/MaxFlowMinCut.lean),
  commit `035e1808ca0c8983682b74153a02628d616d77ce`, Git blob
  `c13eb73882e3a6a8221c158a4e37c823b139d5da`.
  `LICENSE-Atlas` is the [complete accompanying upstream license and notice](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/LICENSE),
  Git blob `010649b7a667d0a6ac6ae9ad56e45102a51a86dd).
  Reuse is the finite max-flow/min-cut result, not the later compact price
  or transport arguments.
- **Tau Ceti backport.** `TauWord.lean`, `TauRelations.lean`,
  `TauMeagre.lean`, and `TauKU.lean` retain the Tau Ceti contributors'
  copyright and use the complete `LICENSE-TauCeti` at upstream
  [commit 205ff033](https://github.com/TauCetiProject/TauCeti/tree/205ff033d96894445680797044cd2d741c4fcc4e);
  upstream license blob `8dada3edaf50dbc082c9a125058f25def75e625a`.
  `PORTING.md` records the upstream source blobs, contributor attribution,
  and exact kinds of changes made for the older stock toolchain.
