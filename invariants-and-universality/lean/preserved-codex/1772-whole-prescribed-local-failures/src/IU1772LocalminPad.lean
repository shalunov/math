import IU1772CompatSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def pad (X D t f : ZFSet.{u}) :=
  pairSep (fun y w => ∃ x ∈ X, ∃ z ∈ X, pair x y ∈ f ∧ pair z w ∈ f ∧ pair x z ∈ D) t t

theorem pad_mem (W : Space N) (xm : X ∈ N) (dm : D ∈ N) (tm : t ∈ N) (fm : f ∈ N) :
    pad X D t f ∈ N := by
  have v := (two dm fm).cons xm
  exact relation W tm tm v _ (Test.someIn W (parameter v 0).up.up
    (Test.someIn W (parameter v 0).up.up.up
      ((Test.edge W Slot.new.up Slot.new.up.up.up (parameter v 2).up.up.up.up).and
        ((Test.edge W Slot.new Slot.new.up.up (parameter v 2).up.up.up.up).and
          (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up.up)))))

theorem pad_simple (a : Simple X D) (b : Injects X t f) : Simple t (pad X D t f) := by
  refine ⟨fun _ m => mem_prod.mp (rel_sub m),?_⟩
  have rev {x y} (h : pair x y ∈ pad X D t f) : pair y x ∈ pad X D t f := by
    obtain ⟨u,v,i,l,j,k,p,q,w⟩ := rel_pair.mp h
    exact rel_pair.mpr ⟨v,u,j,k,i,l,q,p,((a.2 _ l).2 _ k).mp w⟩
  intro y _
  refine ⟨?_,fun _ _ => ⟨rev,rev⟩⟩
  intro m
  obtain ⟨_,_,x,l,z,_,p,q,r⟩ := rel_pair.mp m
  have j := b.2 _ _ _ q p
  subst z
  exact (a.2 x l).1 r

theorem pad_induced (b : Injects X t f) : Relative.Induced N X D t (pad X D t f) f := by
  refine ⟨b,?_⟩
  intro x hx z hz y hy w hw p q
  constructor
  · exact fun r => rel_pair.mpr ⟨hy,hw,x,hx,z,hz,p,q,r⟩
  intro m
  obtain ⟨_,_,i,_,j,_,p',q',r⟩ := rel_pair.mp m
  have a := b.2 _ _ _ p' p
  have k := b.2 _ _ _ q' q
  subst i j
  exact r
end MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
end
