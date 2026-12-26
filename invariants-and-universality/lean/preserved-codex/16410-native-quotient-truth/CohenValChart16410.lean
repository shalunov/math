import CohenGenericObject16410

/-! Ground-coded names for genuine valuation graphs of all raw names in
an internally transitive hull. Pair and graph entries are explicit; none
depends on the later interpreting filter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel
variable {V : ZFCModel.{0}}

def rawPairName (V : ZFCModel.{0}) (p x y : V.obj) : V.obj :=
  V.pair (V.ordered x p) (V.ordered y p)

def rawOrderedName (V : ZFCModel.{0}) (p x y : V.obj) : V.obj :=
  rawPairName V p (rawPairName V p x x) (rawPairName V p x y)

private theorem dRawPairName (V : ZFCModel.{0}) (z p x y : Nat) :
    V.D (fun s => s z = rawPairName V (s p) (s x) (s y)) := by
  unfold rawPairName
  have h : V.D (fun s => ∃ a b, a = V.ordered (s x) (s p) ∧
      b = V.ordered (s y) (s p) ∧ s z = V.pair a b) := by int16410
  exact h.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

private theorem dRawOrderedName (V : ZFCModel.{0}) (z p x y : Nat) :
    V.D (fun s => s z = rawOrderedName V (s p) (s x) (s y)) := by
  unfold rawOrderedName
  have h : V.D (fun s => ∃ a b, a = rawPairName V (s p) (s x) (s x) ∧
      b = rawPairName V (s p) (s x) (s y) ∧ s z = rawPairName V (s p) a b) := by
    apply D.some
    apply D.some
    exact (dRawPairName V 1 (p+2) (x+2) (x+2)).both
      ((dRawPairName V 0 (p+2) (x+2) (y+2)).both (dRawPairName V (z+2) (p+2) 1 0))
  exact h.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

private theorem replace_definable (V : ZFCModel.{0}) (D : V.obj) (e : Nat → V.obj)
    (T : (Nat → V.obj) → Prop) (code : V.D T)
    (total : ∀ x, V.mem x D → ∃! z, T (push z (push x e))) :
    ∃ R, ∀ z, V.mem z R ↔ ∃ x, V.mem x D ∧ T (push z (push x e)) := by
  obtain ⟨φ,hφ⟩ := code
  obtain ⟨R,hR⟩ := V.laws.replacement φ e D (by
    intro x hx
    obtain ⟨z,t,u⟩ := total x hx
    exact ⟨z,(hφ _).mpr t,fun w hw => u w ((hφ _).mp hw)⟩)
  exact ⟨R,fun z => (hR z).trans (exists_congr fun x => and_congr_right fun _ => hφ _)⟩

private def GraphEntry (V : ZFCModel.{0}) (f p x z : V.obj) : Prop :=
  ∃ u v, V.atPair f x u ∧ v = rawOrderedName V p u x ∧ z = V.ordered v p

private theorem dGraphEntry (V : ZFCModel.{0}) (f p x z : Nat) :
    V.D (fun s => GraphEntry V (s f) (s p) (s x) (s z)) := by
  unfold GraphEntry
  apply D.some
  apply D.some
  exact (D.atPair V (f+2) (x+2) 1).both ((dRawOrderedName V 0 (p+2) 1 (x+2)).both
    (D.orderedEq V (z+2) 0 (p+2)))

def RawValGraph (V : ZFCModel.{0}) (C : CheckChart V) (b : V.obj) : Prop :=
  ∀ z, V.mem z b ↔ ∃ x, V.mem x C.domain ∧
    z = V.ordered (rawOrderedName V V.empty (V.app C.graph x) x) V.empty

/-- Ground Replacement actually produces the raw valuation graph.
Each entry consists of the coherent check-name and the raw name itself,
and is selected at the weakest original Cohen condition. -/
theorem raw_val_graph_exists (V : ZFCModel.{0}) (C : CheckChart V) :
    ∃ b, RawValGraph V C b := by
  obtain ⟨b,hb⟩ := replace_definable V C.domain (push C.graph (V.env V.empty)) _
    (dGraphEntry V 2 3 1 0) (by
      intro x hx
      change ∃! z, GraphEntry V C.graph V.empty x z
      have h := (C.coded.2 x hx).2
      refine ⟨V.ordered (rawOrderedName V V.empty (V.app C.graph x) x) V.empty,
        ⟨_,_,h,rfl,rfl⟩,?_⟩
      rintro z ⟨u,v,entry,rfl,rfl⟩
      rw [map_at C.coded entry])
  have read (z) : V.mem z b ↔ ∃ x, V.mem x C.domain ∧ GraphEntry V C.graph V.empty x z := hb z
  refine ⟨b,fun z => (read z).trans (exists_congr fun x => and_congr_right fun hx => ⟨?_,?_⟩)⟩
  · rintro ⟨u,v,entry,rfl,rfl⟩
    exact congrArg (fun q => V.ordered (rawOrderedName V V.empty q x) V.empty)
      (map_at C.coded entry).symm
  · intro eq
    exact ⟨_,_,(C.coded.2 x hx).2,rfl,eq⟩

def RawValRange (V : ZFCModel.{0}) (A b : V.obj) : Prop :=
  ∀ z, V.mem z b ↔ ∃ x, V.mem x A ∧ z = V.ordered x V.empty

theorem raw_val_range_exists (V : ZFCModel.{0}) (A : V.obj) :
    ∃ b, RawValRange V A b :=
  replace_definable V A (V.env V.empty) _ (D.orderedEq V 0 1 2)
    (fun x _ => ⟨V.ordered x V.empty,rfl,fun _ h => h⟩)

theorem cohen_empty_in_filter (V : ZFCModel.{0}) (F : GenericFilter V) : F.holds V.empty := by
  obtain ⟨p,pF⟩ := F.nonempty
  exact F.weaker p V.empty pF (empty_condition V) (fun z hz => (V.laws.empty_spec z hz).elim)

/-- Membership at this canonical raw unordered-pair name, not just an
existential pairing axiom. The fixed weakest condition is crucial for
the ground formula that codes the entire valuation graph. -/
theorem raw_pair_name_members {F : GenericFilter V} (g : GenericOnAdd F)
    (x y : V.obj) (z : g.Domain) :
    g.mem z (g.name (rawPairName V V.empty x y)) ↔ z = g.name x ∨ z = g.name y := by
  refine (g.members z _).trans ⟨?_,?_⟩
  · rintro ⟨u,p,_,m,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp m with e|e
    · exact .inl (congrArg g.name (ordered_inj e).1)
    · exact .inr (congrArg g.name (ordered_inj e).1)
  · rintro (rfl|rfl)
    · exact ⟨x,V.empty,cohen_empty_in_filter V F,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨y,V.empty,cohen_empty_in_filter V F,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

/-- Both membership directions on the range name, with no stray graph
value and no use of an external set of quotient representatives. -/
theorem raw_val_range_members {F : GenericFilter V} (g : GenericOnAdd F)
    {A b : V.obj} (hb : RawValRange V A b) (z : g.Domain) :
    g.mem z (g.name b) ↔ ∃ u, V.mem u A ∧ g.name u = z := by
  refine (g.members z b).trans ⟨?_,?_⟩
  · rintro ⟨u,p,_,row,eq⟩
    obtain ⟨x,hx,e⟩ := (hb _).mp row
    obtain ⟨rfl,_⟩ := ordered_inj e
    exact ⟨u,hx,eq⟩
  · rintro ⟨u,hu,eq⟩
    exact ⟨u,V.empty,cohen_empty_in_filter V F,(hb _).mpr ⟨u,hu,rfl⟩,eq⟩

theorem raw_val_graph_members
    {F : GenericFilter V} (g : GenericOnAdd F) {C : CheckChart V} {b : V.obj}
    (hb : RawValGraph V C b) (z : g.Domain) :
    g.mem z (g.name b) ↔ ∃ u : V.obj, V.mem u C.domain ∧
      g.name (rawOrderedName V V.empty (V.app C.graph u) u) = z := by
  refine (g.members z b).trans ⟨?_,?_⟩
  · rintro ⟨u,p,_,row,eq⟩
    obtain ⟨x,hx,e⟩ := (hb _).mp row
    obtain ⟨val,_⟩ := ordered_inj e
    exact ⟨x,hx,(congrArg g.name val).symm.trans eq⟩
  · rintro ⟨u,hu,eq⟩
    exact ⟨_,V.empty,cohen_empty_in_filter V F,(hb _).mpr ⟨u,hu,rfl⟩,eq⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.raw_val_graph_exists
#print axioms IU16410.CohenRealization.raw_val_range_exists
#print axioms IU16410.CohenRealization.cohen_empty_in_filter
#print axioms IU16410.CohenRealization.raw_pair_name_members
#print axioms IU16410.CohenRealization.raw_val_range_members
#print axioms IU16410.CohenRealization.raw_val_graph_members
