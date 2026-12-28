import CommonGeneric1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R S T : InternalForcing M}

include B in
theorem restrict_product (a : Above S P) (h : IsProduct P Q R) (k : IsProduct S Q T)
    {G : Set R.Conditions} (g : Generic R G) :
    ∃ H, Generic T H ∧ k.left H = restrictFilter S (h.left G) ∧ k.right H = h.right G := by
  obtain ⟨l,r⟩ := h.project (B.axioms.basic.checkFragment R).toGroundBase g
  have t := a.generic B.space l
  refine ⟨_,⟨?_,?_,?_,?_⟩,coupled_parts k t r⟩
  · obtain ⟨p,i⟩ := t.nonempty
    obtain ⟨q,j⟩ := r.nonempty
    exact ⟨_,p,i,q,j,rfl⟩
  · rintro _ _ ⟨p,i,q,j,rfl⟩ ⟨f,m,u,n,rfl⟩
    obtain ⟨x,e,b,c⟩ := t.directed i m
    obtain ⟨y,o,w,z⟩ := r.directed j n
    exact ⟨_,⟨x,e,y,o,rfl⟩,(k.order _ _ _ _).mpr ⟨b,w⟩,(k.order _ _ _ _).mpr ⟨c,z⟩⟩
  · rintro _ z ⟨p,i,q,j,rfl⟩ d
    obtain ⟨x,y,rfl⟩ := k.unpack z
    obtain ⟨u,w⟩ := (k.order _ _ _ _).mp d
    exact ⟨_,t.upward i u,_,r.upward j w,rfl⟩
  intro D dm _ dense
  let X := ZFSet.sep (fun w => ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M,
    w = pair x y ∧ Part M true x z ∧ pair z y ∈ D) R.carrier
  have xm : X ∈ M := B.sep R.carrier_mem (by simp only [Part]; internal_def)
  obtain ⟨w,m,n⟩ := g.meets xm (fun _ i => (mem_sep.mp i).1) (by
    intro w
    obtain ⟨x,y,rfl⟩ := h.unpack w
    obtain ⟨z,d,dm,l⟩ := a.split x
    obtain ⟨u,b,c⟩ := dense (k.pack z y)
    obtain ⟨f,i,rfl⟩ := k.unpack u
    obtain ⟨t,r⟩ := (k.order _ _ _ _).mp b
    obtain ⟨x',e,j⟩ := a.move x z f d l t
    exact ⟨h.pack x' i,(h.order _ _ _ _).mpr ⟨e,r⟩,mem_sep.mpr ⟨(h.pack x' i).property,
      _,B.transitive P.carrier_mem x'.property,_,B.transitive Q.carrier_mem i.property,
      _,B.transitive S.carrier_mem f.property,rfl,⟨d,dm,j⟩,c⟩⟩)
  obtain ⟨x,y,rfl⟩ := h.unpack w
  obtain ⟨_,_,_,_,_,z,_,e,⟨d,_,u⟩,f⟩ := mem_sep.mp n
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨q,v,vm,j⟩ := a.split x
  obtain rfl : q.val = z := (pair_inj.mp (j.symm.trans u)).1
  exact ⟨k.pack q y,⟨q,⟨x,⟨_,m⟩,q,_,vm,j,S.refl _⟩,y,⟨_,m⟩,rfl⟩,f⟩

theorem transpose_left (h : IsProduct P Q R) (k : IsProduct Q P S)
    {G : Set R.Conditions} : k.left (Transposed h k G) = h.right G := by
  ext q
  exact ⟨fun ⟨p,e⟩ => ⟨p,(transpose_pair h k q p).mp e⟩,
    fun ⟨p,e⟩ => ⟨p,(transpose_pair h k q p).mpr e⟩⟩

end IU1634.Internal
