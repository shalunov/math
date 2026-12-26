import CohenOrdinaryFilterTruth16410

/-! Foundation for the ordinary Cohen name quotient. Only the ground
model's own Foundation on one explicitly coded set is used. No
external well-foundedness of its membership or rank is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

/-- A raw name entry descends through exactly the original Kuratowski
pair and its first singleton. -/
def RawNameDescends (V : ZFCModel.{0}) (u a : V.obj) : Prop :=
  ∃ m v, V.mem m a ∧ V.mem v m ∧ V.mem u v

theorem read_raw_name_descends {P p u a : V.obj} (h : Reads V P p u a) :
    RawNameDescends V u a := by
  obtain ⟨t,_,e⟩ := h
  exact ⟨V.ordered u t,V.singleton u,e,
    (V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

private theorem descends_in_transitive {D u a : V.obj} (hD : V.isTrans D)
    (ha : V.mem a D) (h : RawNameDescends V u a) : V.mem u D := by
  obtain ⟨m,v,hm,hv,hu⟩ := h
  exact hD v (hD m (hD a ha m hm) v hv) u hu

private def Splice (V : ZFCModel.{0}) (B z : V.obj) : Prop :=
  V.mem z B ∨
  (∃ x y v, V.mem x B ∧ V.mem y B ∧ V.mem z x ∧ V.mem v z ∧ V.mem y v) ∨
  (∃ x y m, V.mem x B ∧ V.mem y B ∧ V.mem m x ∧ V.mem z m ∧ V.mem y z)

private theorem dSplice (V : ZFCModel.{0}) (B z : Nat) :
    V.D (fun s => Splice V (s B) (s z)) := by
  unfold Splice
  apply D.either (D.atom V z B)
  apply D.either
  · apply D.some
    apply D.some
    apply D.some
    exact (D.atom V 2 (B+3)).both ((D.atom V 1 (B+3)).both
      ((D.atom V (z+3) 2).both ((D.atom V 0 (z+3)).both (D.atom V 1 0))))
  · apply D.some
    apply D.some
    apply D.some
    exact (D.atom V 2 (B+3)).both ((D.atom V 1 (B+3)).both
      ((D.atom V 0 2).both ((D.atom V (z+3) 0).both (D.atom V 1 (z+3)))))

/-- Ground Foundation supplies a minimal element for the three-step
raw-name descent on any nonempty ground set of candidates bounded
by an internally transitive set. Only splice points on descending
paths with both endpoints in the candidate set are added. -/
theorem raw_name_minimal {D B : V.obj} (hD : V.isTrans D)
    (hB : V.sub B D) (h : ∃ b, V.mem b B) :
    ∃ b, V.mem b B ∧ ∀ u, V.mem u B → ¬ RawNameDescends V u b := by
  obtain ⟨C,code⟩ := V.cut D (V.env B) _ (dSplice V 1 0)
  have read (z : V.obj) : V.mem z C ↔ V.mem z D ∧ Splice V B z := code z
  have add {z : V.obj} (hz : V.mem z B) : V.mem z C := (read _).mpr ⟨hB _ hz,.inl hz⟩
  obtain ⟨w,hw⟩ := h
  obtain ⟨b,hb,min⟩ := V.laws.foundation C (fun e => V.laws.empty_spec _ (e ▸ add hw))
  have bB : V.mem b B := by
    rcases ((read b).mp hb).2 with yes|mid|last
    · exact yes
    · obtain ⟨x,y,v,hx,hy,xb,bv,vy⟩ := mid
      have vD := hD b ((read _).mp hb).1 v bv
      exact (min v bv ((read _).mpr ⟨vD,.inr (.inr ⟨x,y,b,hx,hy,xb,bv,vy⟩)⟩)).elim
    · obtain ⟨_,y,_,_,hy,_,_,byy⟩ := last
      exact (min y byy (add hy)).elim
  refine ⟨b,bB,fun u uB e => ?_⟩
  obtain ⟨m,v,hm,hv,hu⟩ := e
  exact min m hm ((read _).mpr ⟨hD b (hB _ bB) m hm,
    .inr (.inl ⟨b,u,v,bB,uB,hm,hv,hu⟩)⟩)

private def PossibleMember (V : ZFCModel.{0}) (P p u a : V.obj) : Prop :=
  ∃ q, Below V P q p ∧ CodeMember V P q u a

private theorem dPossibleMember (V : ZFCModel.{0}) (P p u a : Nat) :
    V.D (fun s => PossibleMember V (s P) (s p) (s u) (s a)) := by
  unfold PossibleMember
  apply D.some
  exact (dBelow V (P+1) 0 (p+1)).both (dCodeMember V (P+1) 0 (u+1) (a+1))

def NoMemberBelow (V : ZFCModel.{0}) (P D p a : V.obj) : Prop :=
  ∀ u, V.mem u D → ∀ q, Below V P q p → ¬ CodeMember V P q u a

def MinimalMemberAt (V : ZFCModel.{0}) (P D p a : V.obj) : Prop :=
  ∃ u, V.mem u D ∧ CodeMember V P p u a ∧
    ∀ r w, Below V P r p → Reads V P r w u → ¬ CodeMember V P r w a

private theorem dNoMemberBelow (V : ZFCModel.{0}) (P T p a : Nat) :
    V.D (fun s => NoMemberBelow V (s P) (s T) (s p) (s a)) := by
  unfold NoMemberBelow
  apply D.every
  apply D.imp (D.atom V 0 (T+1))
  apply D.every
  exact (dBelow V (P+2) 0 (p+2)).imp (dCodeMember V (P+2) 0 1 (a+2)).neg

private theorem dMinimalMemberAt (V : ZFCModel.{0}) (P T p a : Nat) :
    V.D (fun s => MinimalMemberAt V (s P) (s T) (s p) (s a)) := by
  unfold MinimalMemberAt
  apply D.some
  apply D.both (D.atom V 0 (T+1))
  apply D.both (dCodeMember V (P+1) (p+1) 0 (a+1))
  apply D.every
  apply D.every
  exact (dBelow V (P+3) 1 (p+3)).imp
    ((dReads V (P+3) 1 0 2).imp (dCodeMember V (P+3) 1 0 (a+3)).neg)

private theorem below_comp {P p q r : V.obj} (h : Below V P p q)
    (k : Below V P q r) : Below V P p r :=
  ⟨h.1,k.2.1,fun z hz => h.2.2 z (k.2.2 z hz)⟩

/-- Every actual condition admits a refinement which either rules out
any member witnessed by a raw name in the transitive bound, or already
forces a member, with no potential common predecessor at any stronger
condition. -/
theorem foundation_refine {P D p a : V.obj} (hD : V.isTrans D) (hp : V.mem p P) :
    ∃ q, Below V P q p ∧
      (NoMemberBelow V P D q a ∨ MinimalMemberAt V P D q a) := by
  obtain ⟨B,code⟩ := V.cut D (push P (push p (V.env a))) _ (dPossibleMember V 1 2 0 3)
  have read (u : V.obj) : V.mem u B ↔ V.mem u D ∧ PossibleMember V P p u a := code u
  by_cases h : ∃ u, V.mem u B
  · obtain ⟨u,uB,min⟩ := raw_name_minimal hD (fun t ht => ((read t).mp ht).1) h
    obtain ⟨uD,q,qp,qa⟩ := (read u).mp uB
    refine ⟨q,qp,.inr ⟨u,uD,qa,fun r w rq rw ra => ?_⟩⟩
    have desc := read_raw_name_descends rw
    exact min w ((read _).mpr ⟨descends_in_transitive hD uD desc,r,below_comp rq qp,ra⟩) desc
  · exact ⟨p,⟨hp,hp,fun _ e => e⟩,.inl (fun u uD q qp qa =>
      h ⟨u,(read u).mpr ⟨uD,q,qp,qa⟩⟩)⟩

/-- These two alternatives are coded by a single genuine ground dense
set, which can be used by the original supplied generic filter. -/
theorem foundation_dense {P D a : V.obj} (hD : V.isTrans D)
    (hP : ∀ q, V.mem q P ↔ V.AddCondition q) :
    ∃ K, V.Dense K ∧ ∀ q, V.mem q K →
      NoMemberBelow V P D q a ∨ MinimalMemberAt V P D q a := by
  obtain ⟨K,code⟩ := V.cut P (push P (push D (V.env a))) _
    ((dNoMemberBelow V 1 2 0 3).either (dMinimalMemberAt V 1 2 0 3))
  have read (q : V.obj) : V.mem q K ↔
      V.mem q P ∧ (NoMemberBelow V P D q a ∨ MinimalMemberAt V P D q a) := code q
  refine ⟨K,⟨fun q hq => (hP _).mp ((read _).mp hq).1,?_⟩,fun q hq => ((read q).mp hq).2⟩
  intro p hp
  obtain ⟨q,qp,alt⟩ := foundation_refine hD ((hP _).mpr hp)
  exact ⟨q,(read _).mpr ⟨qp.1,alt⟩,qp.2.2⟩

/-- Foundation using a nonempty membership witness. Both the witness
and absence of shared members refer to the same instantiated quotient. -/
theorem cohen_quotient_foundation (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (x : g.Domain)
    (nonempty : ∃ z, g.mem z x) :
    ∃ b, g.mem b x ∧ ∀ z, g.mem z b → ¬ g.mem z x := by
  revert nonempty
  refine Quotient.inductionOn x ?_
  intro a nonempty
  obtain ⟨D,hD,aD⟩ := cover a
  obtain ⟨P,hP⟩ := V.poset
  obtain ⟨K,hK,alt⟩ := foundation_dense (a := a) hD hP
  obtain ⟨p,pK,pF⟩ := F.meets K hK
  have pP := (hP _).mpr (F.condition _ pF)
  rcases alt _ pK with none|⟨u,_,member,min⟩
  · obtain ⟨z,za⟩ := nonempty
    obtain ⟨u,t,tF,entry,_⟩ := (g.members z a).mp za
    obtain ⟨r,rF,rp,rt⟩ := F.directed p t pF tF
    have rV := F.condition _ rF
    have rP := (hP _).mpr rV
    have rRead : Reads V P r u a := ⟨t,⟨rP,(hP _).mpr (F.condition _ tF),rt⟩,entry⟩
    have raw : InName (addOrder V) r u a :=
      ⟨u,(reads_iff hP r u a).mp rRead,.same _ _⟩
    exact (none u (descends_in_transitive hD aD (read_raw_name_descends rRead))
      r ⟨rP,pP,rp⟩ ((codeMember_iff cover hP rV).mpr raw)).elim
  · have ua : Member (addOrder V) {q | F.holds q} u a :=
      ⟨p,pF,(codeMember_iff cover hP (F.condition _ pF)).mp member⟩
    refine ⟨g.name u,ua,fun z zu za => ?_⟩
    obtain ⟨w,t,tF,entry,rfl⟩ := (g.members z u).mp zu
    change Member (addOrder V) {q | F.holds q} w a at za
    obtain ⟨s,sF,ina⟩ := za
    obtain ⟨q,qF,qp,qt⟩ := F.directed p t pF tF
    obtain ⟨r,rF,rq,rs⟩ := F.directed q s qF sF
    have rV := F.condition _ rF
    have rP := (hP _).mpr rV
    have rRead : Reads V P r w u :=
      ⟨t,⟨rP,(hP _).mpr (F.condition _ tF),fun v h => rq v (qt v h)⟩,entry⟩
    have strengthen : IU11121.Forcing.Refines (addOrder V) r s :=
      ⟨rV,F.condition _ sF,rs⟩
    exact min r w ⟨rP,pP,fun v h => rq v (qp v h)⟩ rRead
      ((codeMember_iff cover hP rV).mpr (ina.mono strengthen))

/-- The equivalent original ZFC field with inequality to the empty
name in the hypothesis, rather than propositional nonemptiness. -/
theorem cohen_quotient_foundation_of_ne_empty (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (x : g.Domain)
    (ne : x ≠ g.name V.empty) :
    ∃ b, g.mem b x ∧ ∀ z, g.mem z b → ¬ g.mem z x := by
  apply cohen_quotient_foundation cover g x
  by_contra none
  apply ne
  refine (cohen_quotient_extensional cover g _ _).mp (fun z => ⟨?_,?_⟩)
  · intro h
    exact (none ⟨z,h⟩).elim
  · intro h
    obtain ⟨u,t,_,entry,_⟩ := (g.members z V.empty).mp h
    exact (V.laws.empty_spec (V.ordered u t) entry).elim

/-- Literal closed Foundation formula in the original membership syntax. -/
def foundationSentence : Formula :=
  .all (.imp (Syntax.ex (.mem 0 1))
    (Syntax.ex (Syntax.both (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) .bot))))))

theorem cohen_foundation_sentence (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := ordinary_cohen_filter_is_truth_ready cover F
    ∀ s : Nat → g.Domain, foundationSentence.holds g.mem s := by
  let g := ordinary_cohen_filter_is_truth_ready cover F
  change ∀ s : Nat → g.Domain, foundationSentence.holds g.mem s
  intro s x nonempty no
  have existsMember : ∃ z, g.mem z x := by
    by_contra none
    exact nonempty (fun z za => none ⟨z,za⟩)
  obtain ⟨w,h,k⟩ := cohen_quotient_foundation cover g x existsMember
  exact no w (fun denied => denied h k)

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.read_raw_name_descends
#print axioms IU16410.CohenRealization.BinaryNames.raw_name_minimal
#print axioms IU16410.CohenRealization.BinaryNames.foundation_refine
#print axioms IU16410.CohenRealization.BinaryNames.foundation_dense
#print axioms IU16410.CohenRealization.BinaryNames.cohen_quotient_foundation
#print axioms IU16410.CohenRealization.BinaryNames.cohen_quotient_foundation_of_ne_empty
#print axioms IU16410.CohenRealization.BinaryNames.cohen_foundation_sentence
