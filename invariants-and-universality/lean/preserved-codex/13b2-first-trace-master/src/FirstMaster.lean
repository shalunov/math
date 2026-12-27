import FirstConflict
/-! The master is the union of the supplied internal sequence. Omission
is witnessed at a single row, independently of the ambient generic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {f p S D a X : V.obj} {G : Set V.obj}

def Visits (V : ZFCModel.{0}) (f D : V.obj) :=
  ∃ n, V.mem n V.omega ∧ V.mem (V.app f n) D

def Chosen (V : ZFCModel.{0}) (f p : V.obj) :=
  ∃ n, V.mem n V.omega ∧ Refines (first V) (V.app f n) p

def Omitted (V : ZFCModel.{0}) (f p : V.obj) :=
  ∃ n, V.mem n V.omega ∧ ∃ x y z, Witness V (V.app f n) p x y z

def Resolves (V : ZFCModel.{0}) (f S : V.obj) :=
  ∀ p, V.mem p S → ∃ D, Decider V (pres V).carrier p D ∧ Visits V f D

def CoversRoster (V : ZFCModel.{0}) (f X : V.obj) :=
  ∀ x, V.mem x X → ∃ D, HitSet V (pres V).carrier x D ∧ Visits V f D

structure Master (V : ZFCModel.{0}) (f a : V.obj) : Prop where
  desc : Desc V f
  valid : Valid V a
  count : ∃ A inj, V.Map inj A V.omega ∧ V.InjOn inj A ∧ ∀ x, V.mem x A ↔ Has V a x
  union : ∀ t, V.mem t a ↔ ∃ n, V.mem n V.omega ∧ V.mem t (V.app f n)
  lower : ∀ n, V.mem n V.omega → Refines (first V) a (V.app f n)

theorem master_exists (d : Desc V f) : ∃ a, Master V f a := by
  obtain ⟨a,A,j,v,m,i,c,u,l⟩ := countably_closed d
  exact ⟨a,d,v,⟨A,j,m,i,c⟩,u,l⟩

theorem Master.pair (h : Master V f a) (x y : V.obj) :
    V.atPair a x y ↔ ∃ n, V.mem n V.omega ∧ V.atPair (V.app f n) x y := h.union _

theorem Master.omitted (h : Master V f a) (hp : Valid V p)
    (d : Decider V (pres V).carrier p D) (e : Visits V f D) :
    ¬ Chosen V f p ↔ Omitted V f p := by
  constructor
  · intro no
    obtain ⟨n,hn,w⟩ := e
    obtain ⟨m,t⟩ := (d _).mp w
    exact ⟨n,hn,t.resolve_left fun k => no ⟨_,hn,((pres V).valid _).mp m,hp,k⟩⟩
  · rintro ⟨i,hi,w⟩ ⟨j,hj,u⟩
    exact Clash.blocks w h.valid (h.lower _ hi).2.2 ((h.lower _ hj).trans u).2.2

theorem Master.block (h : Master V f a) (e : Omitted V f p) :
    Clash V a p ∧ ∀ r, Refines (first V) r a → ¬ Refines (first V) r p := by
  obtain ⟨i,hi,x,y,z,u,v,w⟩ := e
  have t : Clash V a p := ⟨x,y,z,(h.lower _ hi).2.2 _ u,v,w⟩
  exact ⟨t,fun _ b c => t.blocks b.1 b.2.2 c.2.2⟩

theorem Master.trace_at (h : Master V f a) (hp : Valid V p)
    (d : Decider V (pres V).carrier p D) (e : Visits V f D)
    (g : Generic (first V) G) (ha : a ∈ G) :
    p ∈ G ↔ Chosen V f p := by
  constructor
  · intro gp
    obtain ⟨_,_,u,v⟩ := g.directed _ ha _ gp
    exact Classical.byContradiction fun no => (h.block ((h.omitted hp d e).mp no)).2 _ u v
  · rintro ⟨i,hi,w⟩
    exact g.weaker _ ha _ ((h.lower _ hi).trans w)

theorem Master.hits (h : Master V f a) (d : CoversRoster V f X) :
    ∀ x, V.mem x X → Has V a x := by
  intro x hx
  obtain ⟨D,b,n,hn,t⟩ := d _ hx
  obtain ⟨y,m⟩ := ((b _).mp t).2
  exact ⟨y,(h.pair x y).mpr ⟨n,hn,m⟩⟩

theorem sequence_trace (d : Desc V f) (s : V.sub S (pres V).carrier) (meet : Resolves V f S)
    (hit : CoversRoster V f X) :
    ∃ a, Master V f a ∧ (∀ x, V.mem x X → Has V a x) ∧
      (∀ p, V.mem p S → (¬Chosen V f p ↔ Omitted V f p)) ∧
      ∀ {G : Set V.obj}, Generic (first V) G → a ∈ G →
        ∀ p, V.mem p S → (p ∈ G ↔ Chosen V f p) := by
  obtain ⟨a,h⟩ := master_exists d
  refine ⟨a,h,h.hits hit,?_,?_⟩
  · intro p hp
    obtain ⟨D,b,m⟩ := meet p hp
    exact h.omitted (((pres V).valid _).mp (s p hp)) b m
  · intro G g ha p hp
    obtain ⟨D,b,m⟩ := meet p hp
    exact h.trace_at (((pres V).valid _).mp (s p hp)) b m g ha

theorem trace_only (d : Desc V f) (s : V.sub S (pres V).carrier) (meet : Resolves V f S) :
    ∃ a, Master V f a ∧ (∀ p, V.mem p S → ¬Chosen V f p → Omitted V f p) ∧
      ∀ {G : Set V.obj}, Generic (first V) G → a ∈ G →
        ∀ p, V.mem p S → (p ∈ G ↔ Chosen V f p) := by
  obtain ⟨a,h,_,om,t⟩ := sequence_trace d s meet (X := V.empty)
    (fun _ hx => (V.laws.empty_spec _ hx).elim)
  exact ⟨a,h,fun p hp => (om p hp).mp,t⟩

end IU13B2.Dyadic.FirstTrace
