import ResidualPairs1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N H C F x y : ZFSet.{u}} (Z : TransitiveZFC N)

include Z in
theorem residual_exists (hm : H ∈ N) (cm : C ∈ N) (xm : x ∈ N) :
    ∃ V ∈ N, ResidualAt N H C x V := by
  induction x using WellFounded.induction
      (InvImage.wf (fun w : ZFSet.{u} => w.rank) wellFounded_lt) with
  | h x ih =>
    obtain ⟨F,fm,r,f⟩ := residual_family Z hm cm xm
    let y := ZFSet.sep (ResidualEntry N H C F x) (prod (sUnion (sUnion F)) C)
    have ym : y ∈ N := pure_cut Z (Z.toSpace.prod (Z.unions (Z.unions fm)) cm)
      (by unfold ResidualEntry Survives; internal_def)
    refine ⟨_,insert_in Z.toSpace (Z.toSpace.pairing xm ym) fm,?_,y,ym,mem_insert _ _⟩
    intro a am b bm i
    rcases mem_insert_iff.mp i with k|k
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp k
      constructor
      · intro t _ e
        obtain ⟨u,um,q,qm,z,zm,l,j,s⟩ := (mem_sep.mp e).2
        exact ⟨u,um,q,qm,z,zm,l,mem_insert_iff.mpr (.inr j),s⟩
      intro z zm q qm s
      have ss := s
      obtain ⟨c,_,_,_,_,_,_,k⟩ := ss
      obtain ⟨u,um,j⟩ := f _ zm _ qm s (ih z (child_rank k) zm)
      have p : u ∈ sUnion (sUnion F) := mem_sUnion.mpr ⟨({z,u} : ZFSet.{u}),
        mem_sUnion.mpr ⟨_,j,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩
      exact ⟨_,um,mem_insert_iff.mpr (.inr j),mem_sep.mpr
        ⟨pair_mem_prod.mpr ⟨p,c⟩,z,zm,q,qm,u,um,rfl,j,s⟩⟩
    exact residual_mono r (fun _ t => mem_insert_iff.mpr (.inr t)) am bm k

variable {P Q R : InternalForcing M} {G : Set R.Conditions} (h : IsProduct P Q R)
  (g : Generic R G) (inc : M ⊆ N)

include h g Z in
theorem residual_sound (k : ∀ t, t ∈ H ↔ ∃ p ∈ h.left G, p.val = t)
    (r : Residual N H Q.carrier F) (xm : x ∈ N) (ym : y ∈ N) (e : pair x y ∈ F) :
    HereditaryName (inModel Q Z.toSpace inc) y ∧
      val (inModel Q Z.toSpace inc) (h.right G) y = val R G x := by
  induction x using WellFounded.induction
      (InvImage.wf (fun w : ZFSet.{u} => w.rank) wellFounded_lt) generalizing y with
  | h x ih =>
    obtain ⟨a,b⟩ := r _ xm _ ym e
    constructor
    · rw [hereditaryName_iff]
      intro t i
      obtain ⟨z,zm,q,_,u,um,l,j,c,_,_,_,_,_,_,m⟩ := a _ (Z.down ym i) i
      exact ⟨u,⟨q,c⟩,l,(ih z (child_rank m) zm um j).1⟩
    apply ZFSet.ext
    intro t
    refine (mem_val (inModel Q Z.toSpace inc) (h.right G) y t).trans (Iff.trans ?_ (mem_val R G x t).symm)
    constructor
    · rintro ⟨s,v,i,w,rfl⟩
      obtain ⟨z,zm,q,_,u,um,l,j,c,d,_,_,_,pd,rfl,m⟩ := a _ (Z.down ym i) i
      obtain ⟨rfl,rfl⟩ := pair_inj.mp l
      obtain ⟨p,n,rfl⟩ := (k d).mp pd
      exact ⟨z,h.pack p v,m,(h.factors g _ _).mpr ⟨n,w⟩,(ih z (child_rank m) zm um j).2⟩
    rintro ⟨z,v,i,w,rfl⟩
    obtain ⟨p,q,rfl⟩ := h.unpack v
    obtain ⟨n,j⟩ := (h.factors g p q).mp w
    have zm := Z.down (Z.unions (Z.unions xm)) (child_bound i)
    obtain ⟨u,um,l,t⟩ := b _ zm _ (inc (Q.down Q.carrier_mem q.property))
      ⟨q.property,_,inc (P.down P.carrier_mem p.property),_,inc (R.down R.carrier_mem
        (h.pack p q).property),(k _).mpr ⟨p,n,rfl⟩,rfl,i⟩
    exact ⟨u,q,t,j,(ih z (child_rank i) zm um l).2.symm⟩

end IU1634.Internal
