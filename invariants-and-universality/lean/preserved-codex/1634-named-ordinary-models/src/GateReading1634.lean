import AdmissionRule1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i q d e r J T F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

def VField (M X b : ZFSet.{u}) := relation X b (GHas M .vertices)

include B in
theorem perm_iff (k : RawSpace P X) (cm : c ∈ M) (bm : b ∈ M) (o : OrdinalSet b)
    (t : Scope C i D T) (ic : i ∈ c) (pm : GData q d e r ∈ X) (db : d ⊆ b) :
    PermissionCode M b P.locked.orderCode T (EarlyRow P J X true) (EarlyRow P J X false)
      X F (VField M X b) D i A (GData q d e r) ↔ Admits C F J i A q d := by
  obtain ⟨qm,dm,em,rm⟩ := B.unpack (B.transitive k.mem pm)
  have v (z) : pair (GData q d e r) z ∈ VField M X b ↔ z ∈ d := by
    refine rel_mem.trans ?_
    have a := raw_field B (z := z) qm dm em rm .vertices
    exact ⟨fun x => a.mp x.2.2,fun x => ⟨pm,db x,a.mpr x⟩⟩
  constructor
  · rintro (⟨z,_,l,h⟩|⟨y,j,z,l,_,_,w,a,⟨_,_,h⟩,s,u,m⟩)
    · exact .inl ⟨_,(v z).mp l,h⟩
    obtain ⟨rfl,_⟩ := pair_inj.mp h
    exact .inr ⟨_,j,_,(v _).mp w,a.eq,s,u,(settle_iff B k cm bm o t ic j l).mp m⟩
  rintro (⟨z,n,h⟩|⟨y,j,z,l,rfl,s,u,m⟩)
  · exact .inl ⟨z,db n,(v z).mpr n,h⟩
  exact .inr ⟨y,j,z,db l,_,qm,(v _).mpr l,is_img B bm j (db l),
    ⟨_,B.space.pairing (B.space.pairing dm em) rm,rfl⟩,s,u,(settle_iff B k cm bm o t ic j (db l)).mpr m⟩

def Incidence (P : Plain M a b c) (J X T F : ZFSet.{u}) :=
  GateRule M c b P.locked.orderCode T (EarlyRow P J X true) (EarlyRow P J X false)
    X F (VField M X b)

include B in
theorem gate_read (k : RawSpace P X) (cm : c ∈ M) (bm : b ∈ M) (o : OrdinalSet b)
    (t : i ∈ c → Scope C i D T) (db : d ⊆ b) :
    Incidence P J X T F D (pair (pair i A) (GData q d e r)) ↔
      i ∈ c ∧ A ∈ atoms b ∧ GData q d e r ∈ X ∧ Admits C F J i A q d := by
  constructor
  · rintro ⟨_,j,_,m,_,p,_,_,rfl,h,y⟩
    obtain ⟨g,rfl⟩ := pair_inj.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp g
    exact ⟨j,m,p,(perm_iff B k cm bm o (t j) j p db).mp y⟩
  rintro ⟨j,m,p,y⟩
  have am := B.transitive (atoms_in B.space bm (B.transitive B.nat omega_zero)) m
  exact ⟨_,j,_,m,_,p,_,B.space.pairing (B.transitive cm j) am,rfl,rfl,
    (perm_iff B k cm bm o (t j) j p db).mpr y⟩

end IU1634.Internal
