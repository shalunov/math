import DropBase1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r X D c : ZFSet.{u}}
    {G : Set R.Conditions} (w : IsPair P V f r R) (h : Above P R)

include B w h in
theorem record_read (g : Generic R G) (d : ClosedIn P) (vm : V ∈ M) (v : Square M c)
    (u : AtMost M c R.carrier) (t : ∀ y, y ∈ D ↔ RecordOccurs P G y)
    (xm : X ∈ extension R G) :
    ∃ S ∈ M, S ⊆ prod omega (records M V) ∧ Below M S omega ∧ SetRead D X S := by
  obtain ⟨σ,m,n,rfl⟩ := (mem_extension R G X).mp xm
  obtain ⟨T,e⟩ := entries_exist B R B.nat m n
  obtain ⟨A,a,b,_,hit⟩ := row_selector B (P := R) v ⟨B.nat,v.omega_le B⟩ u e.mem
    (fun _ _ _ _ => e.down)
  obtain ⟨p,j,Y,y,s,l,k⟩ := record_capture B w h b a (B.omega_square.self B) d (h.generic B.space g)
  obtain ⟨S,sm,z,r,atS⟩ := drop_small B B.nat (records_in B.space B.nat vm B.bits) y
  refine ⟨S,sm,z,r,?_⟩
  intro i q
  rw [e.hit g _ q,hit g _ q]
  constructor
  · rintro ⟨x,o,m⟩
    obtain ⟨u,y,ym,eq⟩ := h.split x
    have a' : u ∈ restrictFilter P G := ⟨x,o,u,y,ym,eq,P.refl _⟩
    have z' := x.property
    rw [eq,w.carrier] at z'
    have um := P.down P.carrier_mem u.property
    refine ⟨y,(t y).mpr ⟨x,o,u,eq⟩,(atS i q _ (rel_mem.mp z').2.1).mpr ⟨_,um,?_⟩⟩
    rw [← eq]
    exact k u a' _ m ⟨_,B.transitive B.nat q,_,R.down R.carrier_mem x.property,rfl,
      _,um,_,ym,eq,P.refl _⟩
  rintro ⟨y,o,m⟩
  obtain ⟨u,_,b'⟩ := (atS i q _ (pair_mem_prod.mp (z m)).2).mp m
  have i' := s b'
  have k' := (pair_mem_prod.mp (b.1 i')).2
  let x : R.Conditions := ⟨_,k'⟩
  rw [w.carrier] at k'
  let q' : P.Conditions := ⟨u,(rel_mem.mp k').1⟩
  have le : P.le p q' := active_entry (l _ b') rfl
  exact ⟨x,record_reappears w h g x q' rfl
    ((h.generic B.space g).upward j le) ((t _).mp o),i'⟩

end IU1634.Internal
