import UnionBound16410

/-! Internal pooled host and literal noncommutation relation for the
omitted-central-element argument. Use the original HostList.graph
and actual internal cardinal bound, not an external disjoint sum. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

namespace IU16410.CentralPool
open ZFCModel
variable {M : ZFCModel.{0}}

private def Tuple (M : ZFCModel.{0}) (z A m e v : M.obj) : Prop :=
  ∃ u w, w = M.ordered e v ∧ u = M.ordered m w ∧ z = M.ordered A u

private theorem dTuple (M : ZFCModel.{0}) (z A m e v : Nat) :
    M.D (fun s => Tuple M (s z) (s A) (s m) (s e) (s v)) := by unfold Tuple; sets16410

private theorem tuple_iff (z A m e v : M.obj) :
    Tuple M z A m e v ↔ z = M.ordered A (M.ordered m (M.ordered e v)) :=
  ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

private def Read (M : ZFCModel.{0}) (f i A m e v : M.obj) : Prop :=
  ∃ z, M.atPair f i z ∧ Tuple M z A m e v

private theorem dRead (M : ZFCModel.{0}) (f i A m e v : Nat) :
    M.D (fun s => Read M (s f) (s i) (s A) (s m) (s e) (s v)) := by
  unfold Read
  exact D.some ((D.atPair M (f+1) (i+1) 0).both (dTuple M 0 (A+1) (m+1) (e+1) (v+1)))

private theorem read_actual {A : HostList M} {f B : M.obj} (fm : M.Map f A.index B)
    (code : ∀ i, M.mem i A.index → M.app f i = (A.entry i).code)
    {i C m e v : M.obj} (hi : M.mem i A.index) :
    Read M f i C m e v ↔ C = (A.entry i).carrier ∧ m = (A.entry i).mul ∧
      e = (A.entry i).id ∧ v = (A.entry i).inv := by
  constructor
  · rintro ⟨z,iz,t⟩
    have eq := ((tuple_iff _ _ _ _ _).mp t).symm.trans ((map_at fm iz).symm.trans (code i hi))
    obtain ⟨a,u⟩ := ordered_inj eq
    obtain ⟨b,w⟩ := ordered_inj u
    obtain ⟨c,d⟩ := ordered_inj w
    exact ⟨a,b,c,d⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨_,(fm.2 i hi).2,(tuple_iff _ _ _ _ _).mpr (code i hi)⟩

private def PackedCarrier (M : ZFCModel.{0}) (f i x : M.obj) : Prop :=
  ∃ C m e v, Read M f i C m e v ∧ M.mem x C

private theorem dPackedCarrier (M : ZFCModel.{0}) (f i x : Nat) :
    M.D (fun s => PackedCarrier M (s f) (s i) (s x)) := by
  unfold PackedCarrier
  exact D.some (D.some (D.some (D.some ((dRead M (f+4) (i+4) 3 2 1 0).both (D.atom M (x+4) 3)))))

private theorem packed_carrier_iff {A : HostList M} {f B : M.obj} (fm : M.Map f A.index B)
    (code : ∀ i, M.mem i A.index → M.app f i = (A.entry i).code) {i x : M.obj} (hi : M.mem i A.index) :
    PackedCarrier M f i x ↔ M.mem x (A.entry i).carrier := by
  constructor
  · rintro ⟨C,m,e,v,p,h⟩
    exact ((read_actual fm code hi).mp p).1 ▸ h
  · exact fun h => ⟨_,_,_,_,(read_actual fm code hi).mpr ⟨rfl,rfl,rfl,rfl⟩,h⟩

private theorem carrier_bounded {A : HostList M} {f B : M.obj} (fm : M.Map f A.index B)
    (code : ∀ i, M.mem i A.index → M.app f i = (A.entry i).code) {i x : M.obj}
    (hi : M.mem i A.index) (hx : M.mem x (A.entry i).carrier) :
    M.mem x (M.sUnion (M.sUnion (M.sUnion B))) := by
  have inB := (fm.2 _ hi).1
  rw [code i hi] at inB
  have inCode : M.mem (M.singleton (A.entry i).carrier) (A.entry i).code :=
    (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have in1 := (M.laws.union_spec B _).mpr ⟨_,inB,inCode⟩
  have inSingleton : M.mem (A.entry i).carrier (M.singleton (A.entry i).carrier) :=
    (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have in2 := (M.laws.union_spec (M.sUnion B) _).mpr ⟨_,in1,inSingleton⟩
  exact (M.laws.union_spec _ _).mpr ⟨_,in2,hx⟩

def TaggedHosts (A : HostList M) (P : M.obj) : Prop :=
  ∀ z, M.mem z P ↔ ∃ i x, M.mem i A.index ∧ M.mem x (A.entry i).carrier ∧ z = M.ordered i x

theorem tagged_hosts_exists (A : HostList M) :
    ∃ P, TaggedHosts A P := by
  obtain ⟨f,B,fm,read⟩ := A.graph
  obtain ⟨Q,hQ⟩ := M.cartesian A.index (M.sUnion (M.sUnion (M.sUnion B)))
  obtain ⟨P,hP⟩ := M.cut Q (M.env f) (fun s => ∃ i x, s 0 = M.ordered i x ∧ PackedCarrier M (s 1) i x)
    (D.some (D.some ((D.orderedEq M 2 1 0).both (dPackedCarrier M 3 1 0))))
  refine ⟨P,fun z => ?_⟩
  constructor
  · intro zP
    obtain ⟨zQ,i,x,eq,readx⟩ := (hP z).mp zP
    obtain ⟨j,y,hj,_,ze⟩ := (hQ z).mp zQ
    obtain ⟨rfl,rfl⟩ := ordered_inj (eq.symm.trans ze)
    exact ⟨i,x,hj,(packed_carrier_iff fm read hj).mp readx,eq⟩
  · rintro ⟨i,x,hi,hx,rfl⟩
    exact (hP _).mpr ⟨(hQ _).mpr ⟨i,x,hi,carrier_bounded fm read hi hx,rfl⟩,
      i,x,rfl,(packed_carrier_iff fm read hi).mpr hx⟩

theorem tagged_hosts_bound (A : HostList M) {K P : M.obj} (hk : M.InfiniteCard K)
    (hA : SmallList A K) (hP : TaggedHosts A P) : M.AtMost P K := by
  obtain ⟨r,hr⟩ := M.relate A.index P (M.env P)
    (fun s => ∃ x, s 1 = M.ordered (s 0) x) (by sets16410)
  change M.Rel A.index P r (fun i z => ∃ x, z = M.ordered i x) at hr
  apply cover_bound hk hA.1 (r := r)
  · intro z h
    obtain ⟨i,x,hi,hx,e⟩ := (hP z).mp h
    exact ⟨i,hi,(hr.2 _ _ hi h).mpr ⟨x,e⟩⟩
  · intro i hi Q hQ
    obtain ⟨s,hs⟩ := M.relate Q (A.entry i).carrier (M.env i)
      (fun s => s 0 = M.ordered (s 2) (s 1)) (by sets16410)
    refine ZFCModel.trans (disjoint_codes hs (fun z hz => ?_) ?_) (hA.2 i hi)
    · obtain ⟨zP,zr⟩ := (hQ z).mp hz
      obtain ⟨x,e⟩ := (hr.2 _ _ hi zP).mp zr
      obtain ⟨j,y,hj,hy,u⟩ := (hP z).mp zP
      obtain ⟨rfl,rfl⟩ := ordered_inj (e.symm.trans u)
      exact ⟨x,hy,e⟩
    · exact fun _ _ _ _ _ _ p q => p.trans q.symm

private def Step (M : ZFCModel.{0}) (mul x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair mul p z

private theorem dStep (M : ZFCModel.{0}) (mul x y z : Nat) :
    M.D (fun s => Step M (s mul) (s x) (s y) (s z)) := by unfold Step; sets16410

private theorem step_iff (H : GroupCode M) {x y z : M.obj}
    (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) :
    Step M H.mul x y z ↔ H.prod x y = z := by
  obtain ⟨P,hP,p⟩ := H.binary
  exact ⟨fun ⟨_,rfl,h⟩ => map_at p h,
    fun h => ⟨_,rfl,h ▸ (p.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

private def Edge (M : ZFCModel.{0}) (f a b : M.obj) : Prop :=
  ∃ i x y C m e v u w, a = M.ordered i x ∧ b = M.ordered i y ∧ Read M f i C m e v ∧
    Step M m x y u ∧ Step M m y x w ∧ u ≠ w

private theorem dEdge (M : ZFCModel.{0}) (f a b : Nat) :
    M.D (fun s => Edge M (s f) (s a) (s b)) := by
  unfold Edge
  repeat first | apply dStep | apply dRead | apply D.orderedEq | apply D.equal | apply D.neg |
    apply D.some | apply D.both

/-- An actual global set of tagged hosts and its literal same-summand
noncommutation relation, without any choice of unmodelled objects. -/
structure Pool (A : HostList M) (P R : M.obj) : Prop where
  tagged : TaggedHosts A P
  edge : ∀ a b, M.atPair R a b ↔ ∃ i x y, M.mem i A.index ∧
    M.mem x (A.entry i).carrier ∧ M.mem y (A.entry i).carrier ∧
    a = M.ordered i x ∧ b = M.ordered i y ∧
      (A.entry i).prod x y ≠ (A.entry i).prod y x

theorem pool_exists (A : HostList M) : ∃ P R, Pool A P R := by
  obtain ⟨P,hP⟩ := tagged_hosts_exists A
  obtain ⟨f,B,fm,read⟩ := A.graph
  obtain ⟨R,hR⟩ := M.relate P P (M.env f) (fun s => Edge M (s 2) (s 0) (s 1)) (dEdge M 5 0 1)
  change M.Rel P P R (Edge M f) at hR
  refine ⟨P,R,hP,fun a b => ⟨?_,?_⟩⟩
  · intro p
    obtain ⟨c,d,cP,dP,e⟩ := hR.1 _ p
    obtain ⟨ac,bd⟩ := ordered_inj e
    subst c d
    obtain ⟨i,x,y,C,m,e,v,u,w,ex,ey,grp,xu,yw,ne⟩ := (hR.2 _ _ cP dP).mp p
    obtain ⟨j,g,hj,hg,ec⟩ := (hP a).mp cP
    obtain ⟨k,h,hk,hh,ed⟩ := (hP b).mp dP
    obtain ⟨ij,xg⟩ := ordered_inj (ex.symm.trans ec)
    obtain ⟨ik,yh⟩ := ordered_inj (ey.symm.trans ed)
    subst j g k h
    have em := ((read_actual fm read hj).mp grp).2.1
    subst m
    exact ⟨i,x,y,hj,hg,hh,ex,ey,fun h =>
      ne (((step_iff _ hg hh).mp xu).symm.trans (h.trans ((step_iff _ hh hg).mp yw)))⟩
  · rintro ⟨i,x,y,hi,hx,hy,rfl,rfl,ne⟩
    have xp := (hP _).mpr ⟨i,x,hi,hx,rfl⟩
    have yp := (hP _).mpr ⟨i,y,hi,hy,rfl⟩
    exact (hR.2 _ _ xp yp).mpr ⟨i,x,y,_,_,_,_,_,_,rfl,rfl,
      (read_actual fm read hi).mpr ⟨rfl,rfl,rfl,rfl⟩,
      (step_iff _ hx hy).mpr rfl,(step_iff _ hy hx).mpr rfl,ne⟩

theorem bounded_pool_exists (A : HostList M) {K : M.obj} (hk : M.InfiniteCard K) (hA : SmallList A K) :
    ∃ P R, Pool A P R ∧ M.AtMost P K := by
  obtain ⟨P,R,h⟩ := pool_exists A
  exact ⟨P,R,h,tagged_hosts_bound A hk hA h.tagged⟩

end IU16410.CentralPool

#print axioms IU16410.CentralPool.tagged_hosts_exists
#print axioms IU16410.CentralPool.tagged_hosts_bound
#print axioms IU16410.CentralPool.pool_exists
#print axioms IU16410.CentralPool.bounded_pool_exists
