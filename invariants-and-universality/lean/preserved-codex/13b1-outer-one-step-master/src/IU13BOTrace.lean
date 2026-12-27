import IU13BOMeet

/-! The actual restriction of the generic on the larger coded order.
The small order uses exactly the same triples and table numbering. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {S U' : Stock} {W : Z} {Q : InternalForcing W}
  {c : carrier number S ∈ M} {o : order number S ∈ M}
  {d : carrier number U' ∈ W} {f : order number U' ∈ W}
  {G : Set (poset number Q d f).Conditions}

def trace (P : InternalForcing M) (c : carrier number S ∈ M) (o : order number S ∈ M)
    (G : Set (poset number Q d f).Conditions) : Set (poset number P c o).Conditions :=
  {p | ∃ h : p.val ∈ carrier number U',
    (⟨p.val,h⟩ : (poset number Q d f).Conditions) ∈ G}

theorem trace_iff {p : R} (hp : p ∈ S.pool) :
    (⟨_,in_carrier number hp⟩ : (poset number P c o).Conditions) ∈ trace P c o G ↔
      p ∈ liftFilter G := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨t,e⟩ := mem_range.mp h
    have eq := code_inj number (show code number t.val = code number p from e)
    exact ⟨eq ▸ t.property,k⟩
  · rintro ⟨h,k⟩
    exact ⟨in_carrier number h,k⟩

theorem dense_raw {D : Z} (h : ∀ p : (poset number P c o).Conditions,
    ∃ q : (poset number P c o).Conditions, (poset number P c o).le q p ∧ q.val ∈ D) :
    S.Dense {p | code number p ∈ D} := by
  intro p hp
  obtain ⟨⟨_,m⟩,l,k⟩ := h ⟨_,in_carrier number hp⟩
  obtain ⟨q,rfl⟩ := mem_range.mp m
  exact ⟨_,q.property,(order_iff number q.property hp).mp l,k⟩

theorem trace_meets (bg : ModelsGround W) (sep : Separates W) (sub : M ⊆ W)
    (up : S.pool ⊆ U'.pool) {p : R} (m : Master M S p)
    (hg : Generic (poset number Q d f) G) (hp : p ∈ liftFilter G)
    {D : Z} (md : D ∈ M) (sd : D ⊆ carrier number S)
    (den : ∀ a : (poset number P c o).Conditions,
      ∃ b : (poset number P c o).Conditions, (poset number P c o).le b a ∧ b.val ∈ D) :
    ∃ z ∈ trace P c o G, z.val ∈ D := by
  have inc : D ⊆ carrier number U' := by
    intro z hz
    obtain ⟨q,rfl⟩ := mem_range.mp (sd hz)
    exact in_carrier number (up q.property)
  have big (r : (poset number Q d f).Conditions)
      (l : (poset number Q d f).le r ⟨_,in_carrier number hp.choose⟩) :
      ∃ z : (poset number Q d f).Conditions, z.val ∈ D ∧
        ∃ t : (poset number Q d f).Conditions, (poset number Q d f).le t r ∧
          (poset number Q d f).le t z := by
    obtain ⟨_,h⟩ := r
    obtain ⟨r,rfl⟩ := mem_range.mp h
    have e := (order_iff number r.property hp.choose).mp l
    obtain ⟨q,hq,w,t,i,j⟩ := m D md sd (dense_raw den) _ e
    obtain ⟨b,hb,_,x,y⟩ := restrict_common r.property (up hq) i j
    exact ⟨⟨_,in_carrier number (up hq)⟩,w,⟨_,in_carrier number hb⟩,
      (order_iff number hb r.property).mpr x,(order_iff number hb (up hq)).mpr y⟩
  obtain ⟨z,k,h⟩ := hit_predense bg sep hg hp.choose_spec (sub md) inc big
  exact ⟨⟨z.val,sd h⟩,⟨z.property,k⟩,h⟩

theorem trace_generic (omega : omegaSet ∈ W) (bg : ModelsGround W) (sep : Separates W) (sub : M ⊆ W)
    (up : S.pool ⊆ U'.pool) {p r : R} (m : Master M S p)
    (hg : Generic (poset number Q d f) G) (hp : p ∈ liftFilter G)
    (hr : r ∈ S.pool) (ext : p.Ext r) : Generic (poset number P c o) (trace P c o G) := by
  have b := generic_meets bg (cut_clauses (P := Q) bg sep)
    omega hg
  constructor
  · exact ⟨⟨_,in_carrier number hr⟩,(trace_iff hr).mpr (b.up hp (up hr) ext)⟩
  · rintro ⟨_,i⟩ ⟨_,j⟩ l k
    obtain ⟨x,rfl⟩ := mem_range.mp i
    obtain ⟨y,rfl⟩ := mem_range.mp j
    obtain ⟨t,ht,a,e⟩ := b.directed ((trace_iff x.property).mp l) ((trace_iff y.property).mp k)
    obtain ⟨q,hq,g,u,v⟩ := restrict_common x.property y.property a e
    exact ⟨⟨_,in_carrier number hq⟩,(trace_iff hq).mpr (b.up ht (up hq) g),
      (order_iff number hq x.property).mpr u,(order_iff number hq y.property).mpr v⟩
  · rintro ⟨_,i⟩ ⟨_,j⟩ l k
    obtain ⟨x,rfl⟩ := mem_range.mp i
    obtain ⟨y,rfl⟩ := mem_range.mp j
    exact (trace_iff y.property).mpr (b.up ((trace_iff x.property).mp l) (up y.property)
      ((order_iff number x.property y.property).mp k))
  · exact fun md sd den => trace_meets bg sep sub up m hg hp md sd den

end IU13B.Outer
