import IUGregoryActualCanonicalSharedTypedRawShape
import IUGregoryRawInternalUnionStock
import Mathlib.Logic.Relation

universe proofD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- A proof node is literally a pair of its conclusion and its payload.
The payload contains the rule evidence and the actual set of children.
Children are strictly below the node in transitive membership, not
edges of a separate unverified or circular proof graph. -/
def RawProofNode {D : Type proofD} (R : D→D→Prop)
    (node conclusion evidence children : D) : Prop :=
  ∃ payload,ModelsSetPair R node conclusion payload ∧ ModelsSetPair R payload evidence children

namespace RawProofNode

variable {D : Type proofD} {R : D→D→Prop}

theorem child_below {node conclusion evidence children child : D}
    (hNode : RawProofNode R node conclusion evidence children) (hChild : R child children) :
    Relation.TransGen R child node := by
  obtain ⟨_,hn,hp⟩ := hNode
  exact (Relation.TransGen.single hChild).trans (hp.snd_below.trans hn.snd_below)

theorem components_unique {node j e k j' e' k' : D}
    (p : RawProofNode R node j e k) (q : RawProofNode R node j' e' k') :
    j=j' ∧ e=e' ∧ k=k' := by
  obtain ⟨_,pa,pb⟩ := p
  obtain ⟨_,qa,qb⟩ := q
  obtain ⟨hed,hpay⟩ := pa.components_unique qa
  exact ⟨hed,pb.components_unique (hpay.symm ▸ qb)⟩

end RawProofNode

/-- Every inspected node, including every child, is supported by the
same actual raw envelope. The external verifier reads the concrete
payload and never assumes a transitive-collapse or a finished proof. -/
def RawProofEnvelope {D : Type proofD} (R : D→D→Prop)
    (rule : D→D→D→Prop) (envelope : D) : Prop :=
  ∀ node,R node envelope →
    ∃ judgment evidence children,RawProofNode R node judgment evidence children ∧
      rule judgment evidence children ∧ ∀ child,R child children→R child envelope

/-- The proof is sound once the literal local rule checker is sound.
The order is the actual membership descent from child payloads,
so there is no global well-founded proof-chart assumption. -/
theorem rawProofEnvelope_sound {D : Type proofD} {R : D→D→Prop}
    (wf : WellFounded R) {rule : D→D→D→Prop} {envelope : D}
    (H : RawProofEnvelope R rule envelope) (valid : D→Prop)
    (step : ∀ judgment evidence children,rule judgment evidence children →
      (∀ child,R child children→∀ j e c,RawProofNode R child j e c→valid j) →
      valid judgment) :
    ∀ root,R root envelope → ∀ judgment evidence children,
      RawProofNode R root judgment evidence children → valid judgment := by
  intro root
  refine wf.transGen.induction (C := fun x => R x envelope → ∀ j e c,
    RawProofNode R x j e c → valid j) root ?_
  intro node ih hNode j e c hShape
  obtain ⟨j',e',c',hr,hCheck,hClosed⟩ := H node hNode
  obtain ⟨rfl,rfl,rfl⟩ := hr.components_unique hShape
  apply step _ _ _ hCheck
  intro child hh jj ee cc hs
  exact ih child (hr.child_below hh) (hClosed child hh) jj ee cc hs

/-- Stronger eliminator for locally verifying an actual child's raw
read and its sound judgment together. Exact proof shapes are recovered
from the single envelope, not supplied as a separate oracle. -/
theorem rawProofEnvelope_sound_and_child_read
    {D : Type proofD} {R : D→D→Prop}
    (wf : WellFounded R) {rule : D→D→D→Prop} {envelope : D}
    (H : RawProofEnvelope R rule envelope) (valid : D→Prop)
    (step : ∀ judgment evidence children,rule judgment evidence children →
      (∀ child,R child children→∃ j e c,RawProofNode R child j e c ∧ valid j) →
      valid judgment) :
    ∀ root,R root envelope → ∀ judgment evidence children,
      RawProofNode R root judgment evidence children → valid judgment := by
  intro root
  refine wf.transGen.induction (C := fun x => R x envelope → ∀ j e c,
    RawProofNode R x j e c → valid j) root ?_
  intro node ih hNode j e c hShape
  obtain ⟨j',e',c',hr,hCheck,hClosed⟩ := H node hNode
  obtain ⟨rfl,rfl,rfl⟩ := hr.components_unique hShape
  apply step _ _ _ hCheck
  intro child hh
  obtain ⟨cj,ce,cc,hChild,_,_⟩ := H child (hClosed child hh)
  exact ⟨cj,ce,cc,hChild,
    ih child (hr.child_below hh) (hClosed child hh) cj ce cc hChild⟩

/-- Graft one honest rule above its actual child set. The one pool
contains child proof envelopes; the union and root insertion are
formed by the native operations. This lemma does not assert that
the rule is respected for an arbitrary fixed-point predicate. -/
theorem actual_rawProofEnvelope_graft
    {D : Type proofD} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (ins : HasInternalInsert R) (union : HasInternalUnion R)
    {rule : D→D→D→Prop} (pool judgment evidence children : D)
    (hStep : rule judgment evidence children)
    (hPool : ∀ envelope,R envelope pool → RawProofEnvelope R rule envelope)
    (hChild : ∀ child,R child children→∃ envelope,R envelope pool ∧ R child envelope) :
    ∃ root envelope,R root envelope ∧ RawProofNode R root judgment evidence children ∧
      RawProofEnvelope R rule envelope := by
  obtain ⟨payload,hPayload⟩ := pair evidence children
  obtain ⟨root,hRoot⟩ := pair judgment payload
  obtain ⟨merged,hMerged⟩ := union pool
  obtain ⟨envelope,hEnvelope⟩ := ins root merged
  refine ⟨root,envelope,(hEnvelope root).mpr (Or.inl rfl),
    ⟨payload,hRoot,hPayload⟩,?_⟩
  intro node hn
  rcases (hEnvelope node).mp hn with rfl|old
  · refine ⟨judgment,evidence,children,⟨payload,hRoot,hPayload⟩,hStep,?_⟩
    intro child hc
    obtain ⟨d,hd,hcd⟩ := hChild child hc
    exact (hEnvelope child).mpr (Or.inr ((hMerged child).mpr ⟨d,hd,hcd⟩))
  · obtain ⟨d,hd,hnd⟩ := (hMerged node).mp old
    obtain ⟨j,e,k,hshape,hr,hkids⟩ := hPool d hd node hnd
    exact ⟨j,e,k,hshape,hr,fun child hc =>
      (hEnvelope child).mpr (Or.inr ((hMerged child).mpr ⟨d,hd,hkids child hc⟩))⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawProofEnvelope_sound
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawProofEnvelope_sound_and_child_read
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_rawProofEnvelope_graft
