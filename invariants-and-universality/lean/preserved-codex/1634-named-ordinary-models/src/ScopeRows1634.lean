import Permission1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i y z q T L J F X A D V O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

def Scoped (M c L V X : ZFSet.{u}) :=
  relation (prod V c) X (fun u p => ∃ D ∈ M, ∃ i ∈ M, u = pair D i ∧ pair D p ∈ L ∧
    EarlierData M i p)

include B in
theorem scoped_exists (bm : b ∈ M) (cm : c ∈ M) (am : a ∈ M) (k : RawSpace P X)
    (vm : V ∈ M) (hm : H ∈ M) :
    ∃ T ∈ M, ∀ D ∈ V, ∀ i ∈ c, ∀ p, pair (pair D i) p ∈ T ↔ Prior P H D i p := by
  obtain ⟨L,l,h⟩ := language B bm cm am k vm hm
  have u := B.space
  have w := two l l
  have v := (w.cons k.mem).cons (u.prod vm cm)
  have n : Scoped M c L V X ∈ M := by
    apply relation_mem u (u.prod vm cm) k.mem w
    unfold EarlierData PartsG Before
    space_def u v
  refine ⟨_,n,?_⟩
  intro D j i t p
  constructor
  · intro s
    obtain ⟨_,_,_,_,_,_,eq,r,y⟩ := rel_mem.mp s
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨(h _ j _).mp r,y⟩
  rintro ⟨e,y⟩
  have core := (h _ j _).mpr e
  obtain ⟨q,s,_,⟨d,m,e,n,rfl,g⟩,r,f,rfl,_⟩ := e
  exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨j,t⟩,k.data s m n f.1 g.1 g.edges_sub f.2.1,
    _,B.transitive vm j,_,B.transitive cm t,rfl,core,y⟩

def Scope (C : Comparison P O H) (i D T : ZFSet.{u}) :=
  ∀ p, pair (pair D i) p ∈ T ↔ p ∈ C.graph.carrier ∧ EarlierData M i p

def CanSettle (M L T U V X D i y z q : ZFSet.{u}) :=
  ∀ x ∈ y, ∀ p ∈ X, pair (pair D i) p ∈ T → UnderBase M L p q →
    ∃ t ∈ X, pair (pair D i) t ∈ T ∧ FullLe M L t p ∧
      (InRow M U i x y z t ∨ InRow M V i x y z t)

include B in
theorem settle_iff (k : RawSpace P X) (cm : c ∈ M) (bm : b ∈ M) (o : OrdinalSet b)
    (t : Scope C i D T) (ic : i ∈ c) (yb : y ∈ b) (zb : z ∈ b) :
    CanSettle M P.locked.orderCode T (EarlyRow P J X true) (EarlyRow P J X false) X D i y z q ↔
      ReadyAt C J i y z q := by
  have s {p} (m : p ∈ C.graph.carrier) : p ∈ X := by
    obtain ⟨_,_,_,_,rfl,h⟩ := graph_view C m
    exact h.raw k
  constructor
  · intro w x j p a u
    obtain ⟨r,m,b,g,d⟩ := w x j _ (s p.property) ((t _).mpr ⟨p.property,a⟩) u
    obtain ⟨rc,l⟩ := (t _).mp b
    exact ⟨⟨_,rc⟩,(C.stage.order _ p).mpr g,l,
      d.imp (row_iff B bm cm ic (o.1 _ yb _ j) yb zb m).mp
        (row_iff B bm cm ic (o.1 _ yb _ j) yb zb m).mp⟩
  intro w x j p _ a u
  obtain ⟨pc,g⟩ := (t _).mp a
  obtain ⟨r,l,n,h⟩ := w x j ⟨_,pc⟩ g u
  have m := s r.property
  exact ⟨_,m,(t _).mpr ⟨r.property,n⟩,(C.stage.order r _).mp l,
    h.imp (row_iff B bm cm ic (o.1 _ yb _ j) yb zb m).mpr
      (row_iff B bm cm ic (o.1 _ yb _ j) yb zb m).mpr⟩

end IU1634.Internal
