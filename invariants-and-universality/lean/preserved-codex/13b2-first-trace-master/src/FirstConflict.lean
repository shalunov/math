import DyaStages
/-! First-coordinate incompatibility in the original assignment order. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {p q r x y z D S : V.obj}

def Witness (V : ZFCModel.{0}) (p q x y z : V.obj) :=
  V.atPair p x y ∧ V.atPair q x z ∧ y ≠ z

def Clash (V : ZFCModel.{0}) (p q : V.obj) :=
  ∃ x y z, Witness V p q x y z

theorem Witness.up {p q x y z : M.obj} (e : Inclusion M V) (h : Witness M p q x y z) :
    Witness V (e.j p) (e.j q) (e.j x) (e.j y) (e.j z) :=
  ⟨(e.graph _ _ _).mpr h.1,(e.graph _ _ _).mpr h.2.1,fun t => h.2.2 (e.inj _ _ t)⟩

theorem Witness.reflect_tags {p q x y z : M.obj} (e : Inclusion M V)
    (h : Witness V (e.j p) (e.j q) (e.j x) (e.j y) (e.j z)) :
    Witness M p q x y z :=
  ⟨(e.graph _ _ _).mp h.1,(e.graph _ _ _).mp h.2.1,fun t => h.2.2 (congrArg e.j t)⟩

theorem descend_entry (e : Inclusion M V) {p : M.obj} (ok : Valid M p)
    (m : V.atPair (e.j p) x y) :
    ∃ a b, M.atPair p a b ∧ e.j a = x ∧ e.j b = y := by
  obtain ⟨t,h,eq⟩ := (e.members p _).mp m
  obtain ⟨a,b,_,_,rfl⟩ := ok.1 t h
  rw [e.ordered] at eq
  exact ⟨a,b,h,ordered_inj (M := V) eq⟩

theorem clash_absolute (e : Inclusion M V) {p q : M.obj} (a : Valid M p) (b : Valid M q) :
    Clash V (e.j p) (e.j q) ↔ Clash M p q := by
  constructor
  · rintro ⟨x,y,z,w⟩
    obtain ⟨i,j,_,rfl,rfl⟩ := descend_entry e a w.1
    obtain ⟨u,v,_,d,rfl⟩ := descend_entry e b w.2.1
    obtain rfl := e.inj _ _ d
    exact ⟨_,_,_,Witness.reflect_tags e w⟩
  · exact fun ⟨_,_,_,w⟩ => ⟨_,_,_,w.up e⟩

theorem Clash.blocks (d : Clash V p q) (h : Valid V r) (a : V.sub p r) (b : V.sub q r) :
    False := by
  obtain ⟨x,y,z,w⟩ := d
  exact w.2.2 (h.2.1 x y z (a _ w.1) (b _ w.2.1))

theorem graph_union (a : Valid V p) (b : Valid V q) (agree : ¬ Clash V p q) :
    let r := V.sUnion (V.pair p q)
    Valid V r ∧ Refines (first V) r p ∧ Refines (first V) r q := by
  intro r
  have left : V.sub p r := fun _ m => (union_iff _ _ _ _).mpr (.inl m)
  have right : V.sub q r := fun _ m => (union_iff _ _ _ _).mpr (.inr m)
  obtain ⟨A,sa,ha⟩ := a.2.2.1
  obtain ⟨B,sb,hb⟩ := b.2.2.1
  obtain ⟨U,sm,u⟩ := count_union (M := V) sa sb
  have valid : Valid V r := by
    refine ⟨fun t m => ((union_iff V p q t).mp m).elim (a.1 t) (b.1 t),?_,
      ⟨U,sm,?_⟩,fun x hx k => left _ (a.2.2.2 x hx k)⟩
    · intro x y z h k
      rcases (union_iff V p q _).mp h with i|i <;> rcases (union_iff V p q _).mp k with j|j
      · exact a.2.1 x y z i j
      · exact Classical.byContradiction fun n => agree ⟨x,y,z,i,j,n⟩
      · exact Classical.byContradiction fun n => agree ⟨x,z,y,j,i,Ne.symm n⟩
      · exact b.2.1 x y z i j
    · intro x
      rw [u,ha,hb]
      constructor
      · rintro (⟨y,m⟩|⟨y,m⟩)
        · exact ⟨y,left _ m⟩
        · exact ⟨y,right _ m⟩
      · rintro ⟨y,m⟩
        exact ((union_iff V p q _).mp m).imp (fun e => ⟨y,e⟩) (fun e => ⟨y,e⟩)
  exact ⟨valid,⟨valid,a,left⟩,valid,b,right⟩

theorem common_iff (a : Valid V p) (b : Valid V q) :
    (∃ r, Refines (first V) r p ∧ Refines (first V) r q) ↔ ¬ Clash V p q :=
  ⟨fun ⟨_,s,t⟩ d => d.blocks s.1 s.2.2 t.2.2,
    fun h => ⟨_,(graph_union a b h).2⟩⟩

def DenseIn (V : ZFCModel.{0}) (S D : V.obj) :=
  V.sub D S ∧ ∀ p, V.mem p S → ∃ q, V.mem q D ∧ V.sub p q

def Decider (V : ZFCModel.{0}) (S p D : V.obj) :=
  ∀ q, V.mem q D ↔ V.mem q S ∧ (V.sub p q ∨ Clash V q p)

theorem decider_set (V : ZFCModel.{0}) (S p : V.obj) : ∃ D, Decider V S p D := by
  obtain ⟨D,h⟩ := V.cut S (V.env p) (fun s => V.sub (s 1) (s 0) ∨ Clash V (s 0) (s 1))
    (by unfold Clash Witness; int16410)
  exact ⟨D,h⟩

theorem decide_dense (a : Valid V p) (d : Decider V (pres V).carrier p D) :
    DenseIn V (pres V).carrier D := by
  refine ⟨fun _ h => ((d _).mp h).1,?_⟩
  intro q h
  by_cases clash : Clash V q p
  · exact ⟨q,(d _).mpr ⟨h,.inr clash⟩,fun _ m => m⟩
  obtain ⟨v,l,r⟩ := graph_union (((pres V).valid _).mp h) a clash
  exact ⟨_,(d _).mpr ⟨((pres V).valid _).mpr v,.inl r.2.2⟩,l.2.2⟩

def HitSet (V : ZFCModel.{0}) (S x D : V.obj) :=
  ∀ q, V.mem q D ↔ V.mem q S ∧ Has V q x

theorem hit_dense (hx : V.mem x (C V)) :
    ∃ D, HitSet V (pres V).carrier x D ∧ DenseIn V (pres V).carrier D := by
  obtain ⟨D,d⟩ := V.cut (pres V).carrier (V.env x)
    (fun s => Has V (s 0) (s 1)) (by unfold Has; int16410)
  refine ⟨D,d,fun _ h => ((d _).mp h).1,?_⟩
  intro q h
  by_cases e : Has V q x
  · exact ⟨q,(d _).mpr ⟨h,e⟩,fun _ m => m⟩
  obtain ⟨r,l,t⟩ := single (((pres V).valid _).mp h) hx (zero_real V) e
  exact ⟨r,(d _).mpr ⟨((pres V).valid _).mpr l.1,_,t⟩,l.2.2⟩

end IU13B2.Dyadic.FirstTrace
