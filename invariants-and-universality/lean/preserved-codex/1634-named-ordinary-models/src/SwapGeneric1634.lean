import ClosedMeet1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R S : InternalForcing M}
    (J : IsProduct Q P R) (U : IsProduct P Q S) {G : Set R.Conditions}

/- Changing the written order of the two entries transports the
given filter. The restricted names will be read back on that filter. -/
def Transposed (J : IsProduct Q P R) (U : IsProduct P Q S) (G : Set R.Conditions) :=
  {s | ∃ p q, s = U.pack p q ∧ J.pack q p ∈ G}

theorem transpose_pair (p : P.Conditions) (q : Q.Conditions) :
    U.pack p q ∈ Transposed J U G ↔ J.pack q p ∈ G := by
  refine ⟨?_,fun e => ⟨p,q,rfl,e⟩⟩
  rintro ⟨r,s,t,e⟩
  obtain ⟨a,b⟩ := pair_inj.mp (show pair p.val q.val = pair r.val s.val from congrArg Subtype.val t)
  obtain rfl := Subtype.ext a
  obtain rfl := Subtype.ext b
  exact e

theorem transpose_right : U.right (Transposed J U G) = J.left G := by
  ext q
  exact ⟨fun ⟨p,e⟩ => ⟨p,(transpose_pair J U p q).mp e⟩,
    fun ⟨p,e⟩ => ⟨p,(transpose_pair J U p q).mpr e⟩⟩

include B in
theorem transpose_generic (g : Generic R G) : Generic S (Transposed J U G) := by
  constructor
  · obtain ⟨z,i⟩ := g.nonempty
    obtain ⟨q,p,rfl⟩ := J.unpack z
    exact ⟨_,p,q,rfl,i⟩
  · rintro _ _ ⟨p,q,rfl,i⟩ ⟨p',q',rfl,j⟩
    obtain ⟨r,t,a,b⟩ := g.directed i j
    obtain ⟨y,x,rfl⟩ := J.unpack r
    exact ⟨_,⟨x,y,rfl,t⟩,(U.order _ _ _ _).mpr ((J.order _ _ _ _).mp a).symm,
      (U.order _ _ _ _).mpr ((J.order _ _ _ _).mp b).symm⟩
  · rintro _ s ⟨p,q,rfl,i⟩ e
    obtain ⟨x,y,rfl⟩ := U.unpack s
    exact ⟨x,y,rfl,g.upward i ((J.order _ _ _ _).mpr ((U.order _ _ _ _).mp e).symm)⟩
  intro A m _ dense
  let D := ZFSet.sep (fun r => ∃ x ∈ M, ∃ y ∈ M, r = pair x y ∧ pair y x ∈ A) R.carrier
  have dm : D ∈ M := B.sep R.carrier_mem (by internal_def)
  obtain ⟨r,t,h⟩ := g.meets dm (fun _ n => (mem_sep.mp n).1) (by
    intro r
    obtain ⟨q,p,rfl⟩ := J.unpack r
    obtain ⟨s,k,a⟩ := dense (U.pack p q)
    obtain ⟨x,y,rfl⟩ := U.unpack s
    exact ⟨J.pack y x,(J.order _ _ _ _).mpr ((U.order _ _ _ _).mp k).symm,
      mem_sep.mpr ⟨(J.pack y x).property,_,Q.down Q.carrier_mem y.property,
        _,P.down P.carrier_mem x.property,rfl,a⟩⟩)
  obtain ⟨q,p,rfl⟩ := J.unpack r
  obtain ⟨_,_,_,_,_,e,z⟩ := mem_sep.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨_,⟨p,q,rfl,t⟩,z⟩

include B in
theorem transpose_subsets (g : Generic R G) {X Y} (hx : X ∈ M)
    (m : Y ∈ extension R G) (sub : Y ⊆ X) :
    Y ∈ extension S (Transposed J U G) := by
  obtain ⟨σ,sm,n,rfl⟩ := (mem_extension R G _).mp m
  obtain ⟨T,h⟩ := entries_exist B R hx sm n
  have tm := h.mem
  let L := relation X S.carrier (fun x s => ∃ p ∈ M, ∃ q ∈ M, ∃ r ∈ M,
    s = pair p q ∧ r = pair q p ∧ pair x r ∈ T)
  have lm : L ∈ M := B.rel hx S.carrier_mem (by internal_def)
  obtain ⟨τ,t⟩ := read_set S B.axioms hx lm
  refine (mem_extension S _ _).mpr ⟨_,t.1,t.2.1,ZFSet.ext fun x => ?_⟩
  rw [t.2.2 (transpose_generic B J U g)]
  constructor
  · intro a
    obtain ⟨r,i,k⟩ := (h.hit g x (sub a)).mp a
    obtain ⟨q,p,rfl⟩ := J.unpack r
    exact ⟨sub a,U.pack p q,⟨p,q,rfl,i⟩,rel_mem.mpr ⟨sub a,(U.pack p q).property,
      _,P.down P.carrier_mem p.property,_,Q.down Q.carrier_mem q.property,
      _,R.down R.carrier_mem (J.pack q p).property,rfl,rfl,k⟩⟩
  rintro ⟨a,_,⟨p,q,rfl,i⟩,l⟩
  obtain ⟨_,_,_,_,_,_,_,_,e,rfl,k⟩ := rel_mem.mp l
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact (h.hit g x a).mpr ⟨_,i,k⟩

end IU1634.Internal
