import StemDecoder
/-! Transport of the actual coding functions through an inclusion.
The image of a power set is used only as a subset of the new power set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {B : ZFCModel.{0}} (e : Inclusion V B) {X Y T f : V.obj}

theorem lift_empty : e.j V.empty = B.empty := by
  apply B.laws.ext
  intro t
  constructor
  · intro h
    obtain ⟨_,a,_⟩ := (e.members _ _).mp h
    exact (V.laws.empty_spec _ a).elim
  · exact fun a => (B.laws.empty_spec _ a).elim

theorem lift_product (h : V.Product X Y T) :
    B.Product (e.j X) (e.j Y) (e.j T) := by
  intro z
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (h _).mp ht
    exact ⟨_,_,(e.mem _ _).mpr hx,(e.mem _ _).mpr hy,e.ordered _ _⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hy
    rw [← e.ordered]
    exact (e.mem _ _).mpr ((product_entry h _ _).mpr ⟨ha,hb⟩)

theorem lift_map (m : V.Map f X Y) : B.Map (e.j f) (e.j X) (e.j Y) := by
  have rel : B.Rel (e.j X) (e.j Y) (e.j f) (B.atPair (e.j f)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z h
    obtain ⟨u,b,rfl⟩ := (e.members _ _).mp h
    obtain ⟨x,hx,rfl⟩ := m.1 _ b
    exact ⟨_,_,(e.mem _ _).mpr hx,(e.mem _ _).mpr (m.2 _ hx).1,e.ordered _ _⟩
  refine (rel.map ?_).1
  intro a ha
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp ha
  obtain ⟨b,c⟩ := m.2 x hx
  refine ⟨_,(e.mem _ _).mpr b,(e.graph _ _ _).mpr c,?_⟩
  intro u hu p
  obtain ⟨y,_,rfl⟩ := (e.members _ _).mp hu
  exact congrArg e.j (map_at m ((e.graph _ _ _).mp p)).symm

theorem lift_app (m : V.Map f X Y) {x : V.obj} (h : V.mem x X) :
    B.app (e.j f) (e.j x) = e.j (V.app f x) :=
  map_at (lift_map e m) ((e.graph _ _ _).mpr (m.2 _ h).2)

theorem lift_inj (m : V.Map f X Y) (i : V.InjOn f X) : B.InjOn (e.j f) (e.j X) := by
  intro a b ha hb c
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp ha
  obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp hb
  rw [lift_app e m hx,lift_app e m hy] at c
  exact congrArg e.j (i _ _ hx hy (e.inj _ _ c))

theorem lift_power_map (m : V.Map f X (V.power Y)) :
    B.Map (e.j f) (e.j X) (B.power (e.j Y)) := by
  have l := lift_map e m
  refine ⟨l.1,?_⟩
  intro t ht
  obtain ⟨a,b⟩ := l.2 _ ht
  refine ⟨?_,b⟩
  obtain ⟨y,hy,s⟩ := (e.members _ _).mp a
  rw [← s]
  exact (B.laws.power_spec _ _).mpr ((transferSub e _ _).mpr ((V.laws.power_spec _ _).mp hy))

variable {G : Set V.obj} (g : Generic (first V) G) {Q π : V.obj}

theorem lift_book (p : Book V Q π f) :
    Book (Ext g) ((emb g).j Q) ((emb g).j π) ((emb g).j f) := by
  obtain ⟨⟨T,t,m,i⟩,l,j⟩ := p
  exact ⟨⟨_,lift_product (emb g) t,lift_map (emb g) m,lift_inj (emb g) m i⟩,
    lift_power_map (emb g) l,lift_inj (emb g) l j⟩

end IU13B2.Dyadic.StemCode
