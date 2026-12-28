import ToggleBit1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V z x d : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

def Change (M z r s : ZFSet.{u}) := ∃ p ∈ M, ∃ q ∈ M, ∃ t ∈ M,
  r = pair p q ∧ s = pair p t ∧ Toggled M z q t

def Changed (R : InternalForcing M) (z : ZFSet.{u}) (G : Set R.Conditions) :=
  {s : R.Conditions | ∃ r ∈ G, Change M z r.val s.val}

include J in
theorem change_pack (p : P.Conditions) (q t : Q.Conditions) (k : Toggled M z q.val t.val) :
    Change M z (J.pack p q).val (J.pack p t).val :=
  ⟨_,P.down P.carrier_mem p.property,_,Q.down Q.carrier_mem q.property,
    _,Q.down Q.carrier_mem t.property,rfl,rfl,k⟩

include J in
theorem change_unpack {p p' : P.Conditions} {q q' : Q.Conditions}
    (k : Change M z (J.pack p q).val (J.pack p' q').val) :
    p = p' ∧ Toggled M z q.val q'.val := by
  change Change M z (pair p.val q.val) (pair p'.val q'.val) at k
  obtain ⟨_,_,_,_,_,_,s,t,h⟩ := k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp s
  exact ⟨Subtype.ext (pair_inj.mp t).1.symm,(pair_inj.mp t).2.symm ▸ h⟩

include B J w
theorem change_back {r s : R.Conditions} (k : Change M z r.val s.val) : Change M z s.val r.val := by
  obtain ⟨p,q,rfl⟩ := J.unpack r
  obtain ⟨p',q',rfl⟩ := J.unpack s
  obtain ⟨rfl,u⟩ := change_unpack J k
  exact change_pack J p q' q (toggle_back B w q q' u)

theorem changed_generic (vm : V ∈ M) (zm : z ∈ M) (g : Generic R G) :
    Generic R (Changed R z G) := by
  have choose := toggle_exists B w zm
  have change_le {r s a b : R.Conditions} (h : Change M z r.val a.val)
      (k : Change M z s.val b.val) (l : R.le r s) : R.le a b := by
    obtain ⟨p,q,rfl⟩ := J.unpack r
    obtain ⟨p',q',rfl⟩ := J.unpack s
    obtain ⟨u,t,rfl⟩ := J.unpack a
    obtain ⟨u',t',rfl⟩ := J.unpack b
    obtain ⟨rfl,e⟩ := change_unpack J h
    obtain ⟨rfl,f⟩ := change_unpack J k
    have m := (J.order p p' q q').mp l
    exact (J.order _ _ _ _).mpr ⟨m.1,toggle_mono B w vm q q' t t' e f m.2⟩
  have next (r : R.Conditions) : ∃ s : R.Conditions, Change M z r.val s.val := by
    obtain ⟨p,q,rfl⟩ := J.unpack r
    obtain ⟨t,k⟩ := choose q
    exact ⟨_,change_pack J p q t k⟩
  constructor
  · obtain ⟨r,u⟩ := g.nonempty
    obtain ⟨s,t⟩ := next r
    exact ⟨s,r,u,t⟩
  · rintro a b ⟨r,m,k⟩ ⟨s,n,l⟩
    obtain ⟨q,i,t,y⟩ := g.directed m n
    obtain ⟨z,e⟩ := next q
    exact ⟨_,⟨_,i,e⟩,change_le e k t,change_le e l y⟩
  · rintro a b ⟨r,m,h⟩ l
    obtain ⟨s,k⟩ := next b
    exact ⟨s,g.upward m (change_le (change_back B J w h) k l),change_back B J w k⟩
  intro A am _ d
  have bm := B.bits
  have cm := R.carrier_mem
  let D := ZFSet.sep (fun r => ∃ s ∈ M, s ∈ R.carrier ∧ s ∈ A ∧ Change M z r s) R.carrier
  have dm : D ∈ M := B.sep cm (by unfold Change Toggled BitChange; internal_def)
  obtain ⟨r,i,u⟩ := g.meets dm (fun _ t => (mem_sep.mp t).1) (by
    intro r
    obtain ⟨s,h⟩ := next r
    obtain ⟨t,k,a⟩ := d s
    obtain ⟨y,m⟩ := next t
    exact ⟨y,change_le m (change_back B J w h) k,mem_sep.mpr
      ⟨y.property,_,R.down cm t.property,t.property,a,change_back B J w m⟩⟩)
  obtain ⟨_,s,_,c,a,k⟩ := mem_sep.mp u
  exact ⟨⟨s,c⟩,⟨r,i,k⟩,a⟩

end IU1634.Internal
