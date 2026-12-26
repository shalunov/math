import CohenQuotientExtensional16410
import IU11121Syntax

/-! Union in the actual Cohen name quotient. Unlike the previously
checked random-algebra union producer, conditions here are strengthened
by adding to their internal finite graphs. The actual printed generic
supplies the common extension; its name is coded in the ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel

def childBound (V : ZFCModel.{0}) (a : V.obj) : V.obj := V.sUnion (V.sUnion a)

theorem childBound_has {V : ZFCModel.{0}} {a u t : V.obj} (h : V.atPair a u t) :
    V.mem u (childBound V a) := by
  apply (V.laws.union_spec _ _).mpr
  exact ⟨V.singleton u,(V.laws.union_spec _ _).mpr
    ⟨V.ordered u t,h,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

/-- Turn a ground-definable entry formula with actual bounded fields
into a genuine name object, not a set of external name representatives. -/
theorem bounded_name (V : ZFCModel.{0}) (B P : V.obj) (params : Nat → V.obj)
    (test : (Nat → V.obj) → Prop)
    (code : V.D (fun s => test (push (s 0) (push (s 1) (fun i => s (i+5))))))
    (bounds : ∀ w p, test (push w (push p params)) → V.mem w B ∧ V.mem p P) :
    ∃ n, ∀ w p, V.atPair n w p ↔ test (push w (push p params)) := by
  obtain ⟨n,hn⟩ := V.relate B P params test code
  refine ⟨n,fun w p => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨x,q,hx,hq,eq⟩ := hn.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact (hn.2 _ _ hx hq).mp e
  · intro e
    obtain ⟨hw,hp⟩ := bounds w p e
    exact (hn.2 _ _ hw hp).mpr e

/-- Both child reads hold already at the same stronger Cohen condition. -/
def UnionEntry (V : ZFCModel.{0}) (P a w p : V.obj) : Prop :=
  ∃ u, Reads V P p u a ∧ Reads V P p w u

theorem dUnionEntry (V : ZFCModel.{0}) (P a w p : Nat) :
    V.D (fun s => UnionEntry V (s P) (s a) (s w) (s p)) := by
  unfold UnionEntry
  apply D.some
  exact (dReads V (P+1) (p+1) 0 (a+1)).both (dReads V (P+1) (p+1) (w+1) 0)

/-- The actual union witness is ground-coded uniformly in the old name. -/
theorem cohen_union_name (V : ZFCModel.{0}) (P a : V.obj) :
    ∃ n, ∀ w p, V.atPair n w p ↔ UnionEntry V P a w p := by
  let B := childBound V (V.sUnion (childBound V a))
  let ps := push P (V.env a)
  apply bounded_name V B P ps (fun s => UnionEntry V (s 2) (s 3) (s 0) (s 1))
    (dUnionEntry V 5 6 0 1)
  intro w p e
  obtain ⟨u,⟨t,pt,rt⟩,⟨q,_,rq⟩⟩ := e
  exact ⟨childBound_has ((V.laws.union_spec _ _).mpr
    ⟨u,childBound_has rt,rq⟩),pt.1⟩

theorem read_weaker {V : ZFCModel.{0}} {P : V.obj}
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) {F : GenericFilter V}
    {p a x : V.obj} (h : F.holds p) (r : Reads V P p a x) :
    ∃ t, F.holds t ∧ V.atPair x a t := by
  obtain ⟨t,pt,e⟩ := r
  exact ⟨t,F.weaker _ _ h ((hP _).mp pt.2.1) pt.2.2,e⟩

/-- Literal Union axiom on the same instantiated membership relation.
No Extensionality or full-model assumption is used for existence. -/
theorem cohen_quotient_union {V : ZFCModel.{0}} {F : GenericFilter V}
    (g : GenericOnAdd F) (x : g.Domain) :
    ∃ b : g.Domain, ∀ z, g.mem z b ↔ ∃ a, g.mem a x ∧ g.mem z a := by
  refine Quotient.inductionOn x ?_
  intro raw
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨n,hn⟩ := cohen_union_name V P raw
  refine ⟨g.name n,fun z => (g.members z n).trans ?_⟩
  constructor
  · rintro ⟨w,p,hp,h,rfl⟩
    obtain ⟨u,e,d⟩ := (hn _ _).mp h
    obtain ⟨t,ht,et⟩ := read_weaker hP hp e
    obtain ⟨s,hs,es⟩ := read_weaker hP hp d
    exact ⟨g.name u,(g.members _ raw).mpr ⟨u,t,ht,et,rfl⟩,
      (g.members _ u).mpr ⟨w,s,hs,es,rfl⟩⟩
  · rintro ⟨a,m,k⟩
    obtain ⟨u,t,ht,et,rfl⟩ := (g.members a raw).mp m
    obtain ⟨w,s,hs,es,rfl⟩ := (g.members z u).mp k
    obtain ⟨p,hp,tp,sp⟩ := F.directed t s ht hs
    have pP := (hP _).mpr (F.condition _ hp)
    exact ⟨w,p,hp,(hn _ _).mpr ⟨u,⟨t,⟨pP,(hP _).mpr (F.condition _ ht),tp⟩,et⟩,
      ⟨s,⟨pP,(hP _).mpr (F.condition _ hs),sp⟩,es⟩⟩,rfl⟩

private theorem interp_ex {X : Type} (m : X → X → Prop) (s : Nat → X) (p : Formula) :
    (Syntax.ex p).holds m s ↔ ∃ x, p.holds m (push x s) := by
  change (¬ ∀ x, ¬ p.holds m (push x s)) ↔ _
  simp only [not_forall,not_not]

private theorem interp_both {X : Type} (m : X → X → Prop) (s : Nat → X) (p q : Formula) :
    (Syntax.both p q).holds m s ↔ p.holds m s ∧ q.holds m s := by
  change (¬ (p.holds m s → ¬ q.holds m s)) ↔ _
  simp only [not_imp,not_not]

private theorem interp_iff {X : Type} (m : X → X → Prop) (s : Nat → X) (p q : Formula) :
    (Syntax.iffF p q).holds m s ↔ (p.holds m s ↔ q.holds m s) := by
  rw [Syntax.iffF,interp_both,Formula.holds,Formula.holds]
  exact iff_iff_implies_and_implies.symm

/-- The standard closed union sentence in the original formula syntax. -/
def unionSentence : Formula :=
  .all (Syntax.ex (.all (Syntax.iffF (.mem 0 1)
    (Syntax.ex (Syntax.both (.mem 0 3) (.mem 1 0))))))

theorem cohen_union_sentence {V : ZFCModel.{0}} {F : GenericFilter V}
    (g : GenericOnAdd F) (s : Nat → g.Domain) : unionSentence.holds g.mem s := by
  classical
  simpa only [unionSentence,interp_ex,interp_both,interp_iff,Formula.holds,push] using cohen_quotient_union g

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.cohen_union_name
#print axioms IU16410.CohenRealization.BinaryNames.cohen_quotient_union
#print axioms IU16410.CohenRealization.BinaryNames.cohen_union_sentence
