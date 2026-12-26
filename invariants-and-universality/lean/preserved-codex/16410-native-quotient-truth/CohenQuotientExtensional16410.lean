import CohenNameMatching16410

/-! Extensionality for the actual Cohen ground-name quotient. The proof
uses one internally coded dense split and the supplied generic, not a
different filter, an assumed extensional quotient, or external collapse. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

namespace IU16410.CohenRealization.BinaryNames
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

/-- A one-sided child which no strengthening can match on the other side. -/
def OneSided (V : ZFCModel.{0}) (P S q a b : V.obj) : Prop :=
  ∃ x, Reads V P q x a ∧ ∀ r y, Below V P r q → Reads V P r y b → ¬ Row V S r x y

def NameGap (V : ZFCModel.{0}) (P S q a b : V.obj) : Prop :=
  OneSided V P S q a b ∨ OneSided V P S q b a

private theorem forward_failure {P S q a b : V.obj} (n : ¬ Forward V P S q a b) :
    ∃ r, Below V P r q ∧ OneSided V P S r a b := by
  by_contra denied
  apply n
  intro r x rl ex
  by_contra no
  exact denied ⟨r,rl,x,ex,fun s y sl ey row => no ⟨s,y,sl,ey,row⟩⟩

theorem Room.gap_refine (R : Room V) {S q a b : V.obj}
    (M : MaxCertificate V R.conditions R.space S) (hq : V.mem q R.conditions)
    (ha : V.mem a R.domain) (hb : V.mem b R.domain) (no : ¬ Row V S q a b) :
    ∃ r, Below V R.conditions r q ∧ NameGap V R.conditions S r a b := by
  have fixed := M.fixed q a b hq ((R.room _ _ _).mpr ⟨hq,ha,hb⟩)
  by_cases f : Forward V R.conditions S q a b
  · obtain ⟨r,l,g⟩ := forward_failure (fun h => no (fixed.mpr ⟨f,h⟩))
    exact ⟨r,l,Or.inr g⟩
  · obtain ⟨r,l,g⟩ := forward_failure f
    exact ⟨r,l,Or.inl g⟩

/-- If equality has been denied below p, the one-sided witness conditions
are dense below that same p on the exact coded room. -/
theorem Room.gap_dense_below (R : Room V) {S p a b : V.obj}
    (M : MaxCertificate V R.conditions R.space S) (ha : V.mem a R.domain) (hb : V.mem b R.domain)
    (no : ∀ q, IU11121.Forcing.Refines (addOrder V) q p → ¬ Matches (addOrder V) q a b) :
    ∀ q, Below V R.conditions q p →
      ∃ r, Below V R.conditions r q ∧ NameGap V R.conditions S r a b := by
  intro q l
  have ok := (R.poset _).mp l.1
  apply R.gap_refine M l.1 ha hb
  intro h
  exact no q ((below_iff R.poset _ _).mp l)
    (.coded (self ok) ((certified_iff R.poset S).mp M.certified) ⟨ok,h⟩)

private theorem dOneSided (V : ZFCModel.{0}) (P S q a b : Nat) :
    V.D (fun s => OneSided V (s P) (s S) (s q) (s a) (s b)) := by
  unfold OneSided
  apply D.some
  apply D.both (dReads V (P+1) (q+1) 0 (a+1))
  apply D.every
  apply D.every
  exact (dBelow V (P+3) 1 (q+3)).imp ((dReads V (P+3) 1 0 (b+3)).imp (dRow V (S+3) 1 2 0).neg)

/-- The alternatives are realized by a single internally coded dense
set of the original Add(ω,K), not just a meta-level dense predicate. -/
theorem Room.gap_or_equal_dense (R : Room V) {S a b : V.obj}
    (M : MaxCertificate V R.conditions R.space S) (ha : V.mem a R.domain) (hb : V.mem b R.domain) :
    ∃ K, V.Dense K ∧ ∀ q, V.mem q K →
      Row V S q a b ∨ NameGap V R.conditions S q a b := by
  have fd : V.D (fun s => Row V (s 1) (s 0) (s 3) (s 4) ∨
      NameGap V (s 2) (s 1) (s 0) (s 3) (s 4)) :=
    (dRow V 1 0 3 4).either ((dOneSided V 2 1 0 3 4).either (dOneSided V 2 1 0 4 3))
  obtain ⟨K,hK⟩ := V.cut R.conditions (push S (push R.conditions (push a (V.env b)))) _ fd
  have read (q) : V.mem q K ↔ V.mem q R.conditions ∧
      (Row V S q a b ∨ NameGap V R.conditions S q a b) := hK q
  refine ⟨K,⟨fun q hq => (R.poset _).mp ((read q).mp hq).1,?_⟩,fun q hq => ((read q).mp hq).2⟩
  intro q qok
  have qP := (R.poset _).mpr qok
  by_cases h : Row V S q a b
  · exact ⟨q,(read _).mpr ⟨qP,Or.inl h⟩,fun _ hz => hz⟩
  · obtain ⟨r,rl,gap⟩ := R.gap_refine M qP ha hb h
    exact ⟨r,(read _).mpr ⟨rl.1,Or.inr gap⟩,rl.2.2⟩

private theorem Room.visible_oneSided (cover : TransitiveCover V) (R : Room V)
    {S q a b : V.obj} (M : MaxCertificate V R.conditions R.space S) (ha : V.mem a R.domain)
    (hb : V.mem b R.domain) {F : GenericFilter V} (g : GenericOnAdd F) (hq : F.holds q)
    (h : OneSided V R.conditions S q a b) :
    ∃ u : g.Domain, g.mem u (g.name a) ∧ ¬ g.mem u (g.name b) := by
  obtain ⟨x,ex,missing⟩ := h
  have xD := R.child ha ex
  have entry := (reads_iff R.poset _ _ _).mp ex
  refine ⟨g.name x,?_,?_⟩
  · exact (show Member (addOrder V) {q | F.holds q} x a from ⟨q,hq,x,entry,.same _ _⟩)
  · intro hmem
    obtain ⟨y,t,ht,ey,e⟩ := (g.members (g.name x) b).mp hmem
    obtain ⟨p,hp,matched⟩ := g.name_eq.mp e
    obtain ⟨r,hr,rq,rt⟩ := F.directed q t hq ht
    obtain ⟨s,hs,sr,sp⟩ := F.directed r p hr hp
    have sP := (R.poset _).mpr (F.condition _ hs)
    have sq : Below V R.conditions s q :=
      ⟨sP,(R.poset _).mpr (F.condition _ hq),fun z hz => sr z (rq z hz)⟩
    have st : Below V R.conditions s t :=
      ⟨sP,(R.poset _).mpr (F.condition _ ht),fun z hz => sr z (rt z hz)⟩
    have ep : Reads V R.conditions s y b := ⟨t,st,ey⟩
    have sub : IU11121.Forcing.Refines (addOrder V) s p := ⟨F.condition _ hs,F.condition _ hp,sp⟩
    exact missing s y sq ep (matches_to_room cover (matched.mono sub).flip
      (F.condition _ hs) R M xD (R.child hb ep))

/-- Unequal quotient elements represented by names really have different
predecessors in the SAME supplied actual generic extension quotient. -/
theorem different_names_have_different_members (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) {a b : V.obj} (ne : g.name a ≠ g.name b) :
    (∃ z : g.Domain, g.mem z (g.name a) ∧ ¬g.mem z (g.name b)) ∨
    (∃ z : g.Domain, g.mem z (g.name b) ∧ ¬g.mem z (g.name a)) := by
  obtain ⟨D,hD,pair⟩ := cover (V.pair a b)
  have ha := hD _ pair a ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hb := hD _ pair b ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨R,domain⟩ := room_exists V D hD
  have aR : V.mem a R.domain := domain.symm ▸ ha
  have bR : V.mem b R.domain := domain.symm ▸ hb
  obtain ⟨S,M⟩ := greatest_certificate V R.conditions R.space
  obtain ⟨W,dense,hd⟩ := R.gap_or_equal_dense M aR bR
  obtain ⟨q,hqW,hqF⟩ := F.meets W dense
  rcases hd q hqW with yes|gap
  · exact (ne (g.name_eq.mpr ⟨q,hqF,
      (matches_iff_room cover R M (F.condition _ hqF) aR bR).mpr yes⟩)).elim
  · exact gap.elim (fun h => .inl (R.visible_oneSided cover M aR bR g hqF h))
      (fun h => .inr (R.visible_oneSided cover M bR aR g hqF h))

/-- Literal Extensionality of the concrete quotient membership relation.
The transitive hull input is exactly the separately proved set-theoretic
TransitiveCover; no principle about the quotient is a hypothesis. -/
theorem cohen_quotient_extensional (cover : TransitiveCover V)
    {F : GenericFilter V} (g : GenericOnAdd F) (x y : g.Domain) :
    (∀ z, g.mem z x ↔ g.mem z y) ↔ x = y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change (∀ z, g.mem z (g.name a) ↔ g.mem z (g.name b)) ↔ g.name a = g.name b
  constructor
  · intro same
    by_contra ne
    rcases different_names_have_different_members cover g ne with ⟨z,ha,hb⟩|⟨z,hb,ha⟩
    · exact hb ((same z).mp ha)
    · exact ha ((same z).mpr hb)
  · intro e z
    rw [e]

end IU16410.CohenRealization.BinaryNames

#print axioms IU16410.CohenRealization.BinaryNames.Room.gap_dense_below
#print axioms IU16410.CohenRealization.BinaryNames.Room.gap_or_equal_dense
#print axioms IU16410.CohenRealization.BinaryNames.different_names_have_different_members
#print axioms IU16410.CohenRealization.BinaryNames.cohen_quotient_extensional
