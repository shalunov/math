# Choice and the fixed-cardinal boundary (scoped §16.4.10)

Same original concrete Cohen carrier, membership, names and supplied
ordinary filter. No new generic filter. Four unchanged directly used
public providers at exact pins in choice-source-order.tsv:
CohenQuotientCarrier16410 at 21c39a0a8d469082f15e25b3b5eb7231ad40aac5,
Foundation and Infinity at 5a91df245d7b792b148be772ab33730a187cf5cf,
Replacement at 09bc537b04eacf99129e4f15f832c5d7887c1ac6. All are in
invariants-and-universality/lean/preserved-codex/16410-native-quotient-truth/.
Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 unchanged.

- CohenChoiceFragment16410: literal weak fragment, with no Choice
  field. Functional graph construction uses Replacement on uniquely
  specified ordered pairs, not the old Choice-dependent selector.
- CohenSubordinalCollapse16410: a ground-independent internal proof of
  actual ordinal order types for internal subsets of an ordinal.
  Foundation gives coherence of partial labels and rules out a label
  strictly above its input. Unique partial graphs glue by Replacement;
  a least unused label extends them at any allegedly missing input.
- CohenQuotientChoice16410: checked valuation graph on the actual
  transitive raw-child bound, plus an actual ground ordinal
  enumeration, gives each quotient element its least genuine label.
  This gives a bijection onto a subset of a checked ordinal; the
  internal collapse gives the original literal Choice field for
  every quotient set and the same supplied ordinary filter.
- CohenQuotientZFConstants16410: exact named carrier ZFC record and
  exact GenericPair binder from it. All ordinary logical axioms are
  proved by the existing field witnesses. The literal remaining inputs
  are Next(omega,omegaOne), Next(omegaOne,omegaTwo), and
  IsAleph(omegaOne,K) for the original checked cardinal constants.

Only the existing TransitiveCover input is needed for the logical
axioms, including Choice. The three cardinal specifications remain
unproved in this package. No cardinal/cofinality preservation, full
ExtensionRealization, GCH, SIN/omission, or numbered credit is claimed.
All four actual strict Lean builds and four independently named kernel
replays exited zero; all eleven recorded reports use exactly the
standard trio propext, Classical.choice, Quot.sound.
