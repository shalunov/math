import BookSupport1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H q d e r p f g s : ZFSet.{u}} {P : Plain M a b c}
    {C : Comparison P O H}

structure RawSpace (P : Plain M a b c) (X : ZFSet.{u}) : Prop where
  mem : X ∈ M
  data : ∀ {q d e r}, q ∈ P.locked.carrier → d ∈ M → e ∈ M → r ∈ M →
    d ⊆ b → e ⊆ prod b b → r ⊆ prod c (atoms b) → GData q d e r ∈ X

include B in
theorem raw_space (v : Levels M l a b c t) (P : Plain M a b c) :
    ∃ X, RawSpace P X := by
  have bm := v.second.1
  obtain ⟨D,u⟩ := B.space.power bm
  obtain ⟨E,w⟩ := B.space.power (B.space.prod bm bm)
  obtain ⟨R,k⟩ := B.space.power (B.space.prod v.third.1 (atoms_size B (v.steps B).2.2.base).1)
  exact ⟨_,B.space.prod P.locked.carrier_mem (B.space.prod (B.space.prod u.1 w.1) k.1),
    fun h m n t a b c => pair_mem_prod.mpr ⟨h,pair_mem_prod.mpr
      ⟨pair_mem_prod.mpr ⟨(u.2 _).mpr ⟨m,a⟩,(w.2 _).mpr ⟨n,b⟩⟩,(k.2 _).mpr ⟨t,c⟩⟩⟩⟩

theorem GView.raw {X} (h : GView C q d e r) (k : RawSpace P X) :
    GData q d e r ∈ X :=
  k.data h.base h.dom h.edges h.entries.1 h.graph.1 h.graph.edges_sub h.entries.2.1

theorem raw_parts (R : InternalForcing M)
    (l : FullLe M R.orderCode (GData q d e r) (GData p f g s)) :
    pair q p ∈ R.orderCode ∧ Induces d e f g ∧ s ⊆ r := by
  obtain ⟨_,_,_,_,_,_,_,_,i,j,l,_,_,_,_,_,_,_,_,k,t,m,n⟩ := l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp j
  obtain ⟨rfl,rfl⟩ := pair_inj.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  obtain ⟨_,_,_,_,_,_,_,_,u,v,h⟩ := m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp u
  obtain ⟨rfl,rfl⟩ := pair_inj.mp v
  exact ⟨l,h,n⟩

theorem Induces.then_le {D E} (h : Induces d e f g) (k : Induces f g D E) :
    Induces d e D E :=
  ⟨fun _ m => h.1 (k.1 m),fun _ l _ t => (h.2 _ (k.1 l) _ (k.1 t)).trans (k.2 _ l _ t)⟩

theorem Induces.self (d e : ZFSet.{u}) : Induces d e d e := ⟨fun _ m => m,fun _ _ _ _ => Iff.rfl⟩

include B in
theorem raw_full (R : InternalForcing M) (dm : d ∈ M) (em : e ∈ M) (rm : r ∈ M)
    (fm : f ∈ M) (gm : g ∈ M) (sm : s ∈ M) (l : pair q p ∈ R.orderCode)
    (h : Induces d e f g) (t : s ⊆ r) :
    FullLe M R.orderCode (GData q d e r) (GData p f g s) := by
  obtain ⟨i,j⟩ := pair_mem_prod.mp (R.order_sub l)
  have x := B.space.pairing dm em
  have y := B.space.pairing fm gm
  exact ⟨_,R.down R.carrier_mem i,_,B.space.pairing x rm,_,R.down R.carrier_mem j,_,
    B.space.pairing y sm,rfl,rfl,l,_,x,_,rm,_,y,_,sm,rfl,rfl,
    ⟨_,dm,_,em,_,fm,_,gm,rfl,rfl,h⟩,t⟩

end IU1634.Internal
