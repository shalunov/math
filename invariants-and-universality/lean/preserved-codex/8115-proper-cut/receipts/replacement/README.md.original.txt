# Theorem 8.11.5, Edition XV

Private checkpoint against the pinned martin-cuts-replacement.tex in evidence/Pins.txt.
Import CohenCut.Theorem. The independent expanded client is Statement.lean.

* CohenCut.theorem_8_11_5 holds in any IU823FO.Model with no determinacy assumption.
  The arguments A,y,K,x,V name the degrees a,y,c,h,v. Both choices of h are
  covered, including all arithmetic-random last tapes. Degree equalities use
  the book's degree object. The additional join equality applies only to the
  h'' and same-tape clause. The final implication is unconditional.
* CohenCut.many_cuts proves the simultaneous abundance auxiliary under AD M.
  Many uses one object H of M naming a sequence over the naturals of M.
  Its members are pairwise distinct KCut witnesses, any two joining to y.
  The proof constructs a column array via native category selection and a
  column form of Kuratowski–Ulam, then applies RR.Internal.cone_of_cofinal.
  CohenCut.simultaneous and CohenCut.same_tape give the uniformity in the last
  tape for a fixed presentation and the displayed consequence after the proof.
* OneGeneric is compared with all native enumerated relative open rows by
  generic_iff. KCut uses the printed existential presentation and conull
  recovery definition. conull_iff compares the single Small cover against
  FairNull under the book's DC. Existence uses CohenAssembly.hidden_base.
* ArithmeticRandom uses actual FairNull sets of M. Arith is the new relative
  arithmetic formula interface. Its atoms use recursive predicates, the
  variable tape, oracles computable in the parameter, and finite jump truth
  at any fixed internal depth. Its number quantifiers and substitutions use
  the model's numbers and programs. tower_exists and tower_unique validate the
  internal levels. arithD and set_of_arith give internal sets. The arithmetic
  proof for the actual exceptional class eliminates tape quantifiers by
  checking total readouts, uses RR.Internal.Joint.universal, and needs no
  level atoms. No comparison to an external hierarchy formalization is assumed.
* This package covers the numbered theorem and its simultaneous-cuts auxiliary.
  It does not assert the earlier weak-3 or invariant finite-selection auxiliary.
  The local statement uses the native model interface, not a separate Tape port.

Use COHEN_ASSEMBLY to locate the checked assembly directory if not adjacent
as hidden-assembly. Keep its warm imports including COHEN_SELECTION and
INTERNAL_UPPER. Run bash check.sh to verify exact sources, object digests,
expanded statement and 93 theorem heads and axiom receipts. bash check.sh
--named also repeats the 13-module incremental kernel replay. No earlier
provider is rebuilt. No public repository was changed.
