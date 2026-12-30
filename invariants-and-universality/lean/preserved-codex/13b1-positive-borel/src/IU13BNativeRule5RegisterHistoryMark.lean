import IU13BNativeRule5RegisterHistory
import IU13BNativeRule5RankOps
import IU13BNativeRule5SignedDefs

/- A named membership atom for a complete node, interpreted in the same
assignment as the Rule 6 move. The following local definitions reproduce
the frozen atom and Tarski equations in the custody sources. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.HistoryMark
variable {V : ZFCModel.{0}}

def frozenRead (V : ZFCModel.{0}) (Var Name g raw value : V.obj) : Prop :=
  (∃ j, V.atPair Var raw j ∧ V.atPair g j value) ∨ V.atPair Name raw value

def frozenAtomic (V : ZFCModel.{0})
    (EL ER ML MR Mk Par Var Name c g : V.obj) : Prop :=
  (∃ i j x, V.atPair EL c i ∧ V.atPair ER c j ∧
    frozenRead V Var Name g i x ∧ frozenRead V Var Name g j x) ∨
  (∃ i j x y, V.atPair ML c i ∧ V.atPair MR c j ∧
    frozenRead V Var Name g i x ∧ frozenRead V Var Name g j y ∧ V.mem x y) ∨
  (∃ i x, V.atPair Mk c i ∧ frozenRead V Var Name g i x ∧ V.mem x Par)

def frozenNameUnion (V : ZFCModel.{0}) (localNames globalNames names : V.obj) : Prop :=
  ∀ p, V.mem p names ↔ V.mem p localNames ∨ V.mem p globalNames

def globalFrozenAtomic (V : ZFCModel.{0})
    (EL ER ML MR Mk Par Var globalNames localNames c g : V.obj) : Prop :=
  ∃ names, frozenNameUnion V localNames globalNames names ∧
    frozenAtomic V EL ER ML MR Mk Par Var names c g

theorem frozen_name_union_exists (V : ZFCModel.{0}) (l g : V.obj) :
    ∃ N, frozenNameUnion V l g N := by
  refine ⟨V.sUnion (V.pair l g),fun p => (V.laws.union_spec _ _).trans ?_⟩
  constructor
  · rintro ⟨a,ha,p⟩
    rcases (V.laws.pair_spec _ _ _).mp ha with rfl|rfl
    · exact .inl p
    · exact .inr p
  · rintro (a|b)
    · exact ⟨l,(V.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩
    · exact ⟨g,(V.laws.pair_spec _ _ _).mpr (.inr rfl),b⟩

def frozenPacketEdge (V : ZFCModel.{0}) (F p q : V.obj) :=
  ∃ c t name, p = V.ordered c name ∧ q = V.ordered t name ∧ V.atPair F c t

def sharpTruthStep (V : ZFCModel.{0}) (A L R Q H P i : V.obj) : Prop :=
  V.mem i A ∨
  (∃ a b, V.atPair L i a ∧ V.atPair R i b ∧ (V.mem a P → V.mem b P)) ∨
  (V.mem i Q ∧ ∀ j, V.atPair H i j → V.mem j P)

def names (V : ZFCModel.{0}) (z a : V.obj) : V.obj := V.singleton (V.ordered z a)
def code (V : ZFCModel.{0}) (c z a : V.obj) : V.obj := V.ordered c (names V z a)

theorem name_read {z a i b : V.obj} :
    V.atPair (names V z a) i b ↔ i = z ∧ b = a := by
  constructor
  · intro h
    exact ordered_inj (M := V) (((V.laws.pair_spec _ _ _).mp h).elim id id)
  · rintro ⟨rfl,rfl⟩
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)

theorem name_map {z a Pool : V.obj} (ap : V.mem a Pool) :
    V.Map (names V z a) (V.singleton z) Pool := by
  have zz : V.mem z (V.singleton z) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have live : V.atPair (names V z a) z a := name_read.mpr ⟨rfl,rfl⟩
  have rel : V.Rel (V.singleton z) Pool (names V z a) (V.atPair (names V z a)) :=
    ⟨fun p hp => ⟨z,a,zz,ap,((V.laws.pair_spec _ _ _).mp hp).elim id id⟩,fun _ _ _ _ => Iff.rfl⟩
  apply (rel.map ?_).1
  intro i hi
  have eq : i = z := ((V.laws.pair_spec _ _ _).mp hi).elim id id
  subst i
  exact ⟨a,ap,live,fun _ _ h => (name_read.mp h).2⟩

/-- A membership atom reads its single named operand and free slot zero.
The other parser alternatives are excluded by their actual graph rows. -/
theorem atomic_node_iff
    {EL ER ML MR Mk Par Var Global c z j a h U Tree : V.obj}
    (gm : V.Map h V.omega U) (head : V.atPair h V.empty Tree)
    (noEq : ∀ i, ¬ V.atPair EL c i) (noMk : ∀ i, ¬ V.atPair Mk c i)
    (ml : ∀ i, V.atPair ML c i ↔ i = z) (mr : ∀ i, V.atPair MR c i ↔ i = j)
    (reserved : ∀ i, ¬ V.atPair Var z i) (slot : ∀ i, V.atPair Var j i ↔ i = V.empty)
    (fresh : ∀ x, ¬ V.atPair Global z x) (clean : ∀ x, ¬ V.atPair Global j x) :
    globalFrozenAtomic V EL ER ML MR Mk Par Var Global (names V z a) c h ↔
      V.mem a Tree := by
  have jz : j ≠ z := fun e => reserved _ (e ▸ (slot _).mpr rfl)
  constructor
  · rintro ⟨N,u,(⟨i,_,_,eq,_⟩|⟨i,b,x,y,l,r,rx,ry,xy⟩|⟨i,_,mk,_⟩)⟩
    · exact (noEq _ eq).elim
    · obtain rfl := (ml _).mp l
      obtain rfl := (mr _).mp r
      have ea : x = a := by
        rcases rx with ⟨m,v,_⟩|nm
        · exact (reserved _ v).elim
        · exact ((u _).mp nm).elim (fun p => (name_read.mp p).2) (fun p => (fresh _ p).elim)
      have et : y = Tree := by
        rcases ry with ⟨m,v,hy⟩|nm
        · rw [(slot _).mp v] at hy
          exact (map_at gm hy).symm.trans (map_at gm head)
        · exact ((u _).mp nm).elim (fun p => (jz (name_read.mp p).1).elim)
            (fun p => (clean _ p).elim)
      exact ea ▸ et ▸ xy
    · exact (noMk _ mk).elim
  · intro atree
    obtain ⟨N,u⟩ := frozen_name_union_exists V (names V z a) Global
    exact ⟨N,u,.inr (.inl ⟨z,j,a,Tree,(ml _).mpr rfl,(mr _).mpr rfl,
      .inr ((u _).mpr (.inl (name_read.mpr ⟨rfl,rfl⟩))),
      .inl ⟨V.empty,(slot _).mpr rfl,head⟩,atree⟩)⟩

private theorem right_bound {D E L : V.obj} {P : V.obj → V.obj → Prop}
    (rel : V.Rel D E L P) {p q : V.obj} (h : V.atPair L p q) : V.mem q E := by
  obtain ⟨a,b,_,hb,eq⟩ := rel.1 _ h
  exact (ordered_inj (M := V) eq).2.symm ▸ hb

/-- Specialize the actual packet Tarski recursion to a raw leaf. The
truth table S can also contain implication and quantifier nodes. -/
theorem leaf_truth_iff
    {Codes E D EL ER ML MR Mk Par Var Global Fl Bdy LF BF A L R Q H S c m h : V.obj}
    (nodes : V.Product Codes E D)
    (leftEdges : V.Rel Codes Codes LF (frozenPacketEdge V Fl))
    (bodyEdges : V.Rel Codes Codes BF (frozenPacketEdge V Bdy))
    (atomic : ∀ p, V.mem p A ↔ V.mem p D ∧ ∃ c name g,
        p = V.ordered (V.ordered c name) g ∧
        globalFrozenAtomic V EL ER ML MR Mk Par Var Global name c g)
    (left : V.Rel D D L (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair LF c c'))
    (quant : ∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c g b, p = V.ordered c g ∧ V.atPair BF c b))
    (truth : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p)
    (pc : V.mem (V.ordered c m) Codes) (he : V.mem h E)
    (noLeft : ∀ i, ¬ V.atPair Fl c i) (noBody : ∀ i, ¬ V.atPair Bdy c i) :
    V.atPair S (V.ordered c m) h ↔ globalFrozenAtomic V EL ER ML MR Mk Par Var Global m c h := by
  have d := (nodes _).mpr ⟨V.ordered c m,h,pc,he,rfl⟩
  have leaf {F X b : V.obj} (edge : V.Rel Codes Codes X (frozenPacketEdge V F))
      (none : ∀ i, ¬ V.atPair F c i) (e : V.atPair X (V.ordered c m) b) : False := by
    obtain ⟨x,y,m',eq,_,read⟩ := (edge.2 _ _ pc (right_bound edge e)).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact none y read
  constructor
  · intro hit
    rcases ((truth _).mp hit).2 with atom|⟨x,_,edge,_⟩|⟨q,_⟩
    · obtain ⟨u,n,g,eq,a⟩ := ((atomic _).mp atom).2
      obtain ⟨pair,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) pair
      exact a
    · obtain ⟨a,b,g,eq,_,e⟩ := (left.2 _ _ d (right_bound left edge)).mp edge
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact (leaf leftEdges noLeft e).elim
    · obtain ⟨a,g,b,eq,e⟩ := ((quant _).mp q).2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact (leaf bodyEdges noBody e).elim
  · intro hit
    exact (truth _).mpr ⟨d,.inl ((atomic _).mpr ⟨d,c,m,h,rfl,hit⟩)⟩

end IU13B1.RankClock.Rule5.HistoryMark
