import IU1772LocalminPad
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

theorem trans (W : Space N) (xm : X ∈ N) (ym : Y ∈ N) (zm : Z ∈ N) (fm : f ∈ N)
    (gm : g ∈ N) (a : Relative.Induced N X D Y E f) (b : Relative.Induced N Y E Z H g) :
    ∃ p ∈ N, Relative.Induced N X D Z H p := by
  let R := pairSep (fun x z => ∃ y ∈ Y, pair x y ∈ f ∧ pair y z ∈ g) X Z
  have v := (two fm gm).cons ym
  have rm : R ∈ N := relation W xm zm v _ (Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up)))
  refine ⟨R,rm,⟨⟨rel_sub,?_⟩,?_⟩,?_⟩
  · intro x h
    obtain ⟨y,p,l⟩ := a.1.1.2 x h
    have k := (pair_mem_prod.mp (a.1.1.1 p)).2
    obtain ⟨z,q,m⟩ := b.1.1.2 y k
    have w := (pair_mem_prod.mp (b.1.1.1 q)).2
    refine ⟨z,rel_pair.mpr ⟨h,w,_,k,p,q⟩,?_⟩
    intro z' r
    obtain ⟨_,_,y',_,p',q'⟩ := rel_pair.mp r
    exact m _ (l _ p' ▸ q')
  · intro x x' z p q
    obtain ⟨_,_,y,_,r,s⟩ := rel_pair.mp p
    obtain ⟨_,_,y',_,r',s'⟩ := rel_pair.mp q
    have e := b.1.2 _ _ _ s' s
    subst y'
    exact a.1.2 _ _ _ r r'
  intro x hx x' hx' z hz z' hz' p q
  obtain ⟨_,_,y,k,r,s⟩ := rel_pair.mp p
  obtain ⟨_,_,y',k',r',s'⟩ := rel_pair.mp q
  exact (a.2 _ hx _ hx' _ k _ k' r r').trans (b.2 _ k _ k' _ hz _ hz' s s')

def Universal (N t H : ZFSet.{u}) := Simple t H ∧
  ∀ D ∈ N, Simple t D → ∃ f ∈ N, Relative.Induced N t D t H f

theorem arbitrary (W : Space N) (tm : t ∈ N) (u : Universal N t H) (xm : X ∈ N)
    (dm : D ∈ N) (a : BoundedGraph N t X D) :
    ∃ p ∈ N, Relative.Induced N X D t H p := by
  obtain ⟨s,f,fm,k⟩ := a
  obtain ⟨g,gm,h⟩ := u.2 _ (pad_mem W xm dm tm fm) (pad_simple s k)
  exact trans W xm tm tm fm gm (pad_induced k) h
end MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
end
