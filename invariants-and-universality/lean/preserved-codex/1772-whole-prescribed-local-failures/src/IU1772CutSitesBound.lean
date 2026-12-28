import IU1772CutSitesMeasure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem choose_bound (W : Space M) (it : Indexed M t) (rt : Regular M t)
    (xm : X ∈ M) (sm : SmallIn M t X) (rm : R ∈ M)
    (all : ∀ x ∈ X, ∃ y ∈ t, pair x y ∈ R) : ∃ z ∈ t, ∀ x ∈ X, ∃ y ∈ z, pair x y ∈ R := by
  obtain ⟨f,fm,p,k⟩ := selected_fn W xm it rm all
  obtain ⟨i,u,_,a⟩ := sm
  by_contra! no
  apply rt.2.2.2 _ u
  refine reindex W it.1 xm (W.down it.1 u) ⟨_,u,rfl⟩ a fm ⟨p,?_⟩
  intro z h
  obtain ⟨x,l,m⟩ := no _ h
  obtain ⟨y,v,_⟩ := p.2 x l
  have yt := (pair_mem_prod.mp (p.1 v)).2
  exact ⟨x,l,y,yt,v,(rt.1.1.2.2 z h y yt).elim Or.inr (fun b =>
    .inl (b.resolve_right (fun w => m _ w (k _ _ v))))⟩

def EndAt (a z : ZFSet.{u}) := Field a fun _ b => Field b fun _ w => z = w

theorem bound_entries (W : Space M) (it : Indexed M t) (rt : Regular M t)
    (nt : n ∈ t) (s : f ∈ Short M n (entries e t)) :
    ∃ z ∈ t, ∀ a ∈ f, Field a fun _ b => Field b fun _ w => w ∈ z := by
  have tr : Transitive M := fun _ h _ k => W.down h k
  obtain ⟨q,m,i,l,u,v⟩ := short_iff.mp s
  let R := pairSep EndAt f t
  have a := two m it.1
  have rm : R ∈ M := relation W m it.1 a _
    (fieldTest tr Slot.new.up (fun w _ b => Field b fun _ z => w.1 = z)
      (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × _) _ z =>
        w.2.2.1 = z) (Test.eq Slot.new.up.up.up.up Slot.new)))
  have b : SmallIn M t f := ⟨_,rt.1.1.1 _ nt _ l,u,v⟩
  have all (x) (h : x ∈ f) : ∃ y ∈ t, pair x y ∈ R := by
    obtain ⟨j,_,c,k,rfl⟩ := mem_prod.mp (q h)
    obtain ⟨y,_,z,w,rfl⟩ := mem_prod.mp k
    exact ⟨z,w,rel_pair.mpr ⟨h,w,field_pair.mpr (field_pair.mpr rfl)⟩⟩
  obtain ⟨z,zt,c⟩ := choose_bound W it rt m b rm all
  refine ⟨z,zt,?_⟩
  intro x h
  obtain ⟨y,yz,e⟩ := c x h
  obtain ⟨_,_,b,w,rfl,p,r,rfl,rfl⟩ := rel_pair.mp e
  exact field_pair.mpr (field_pair.mpr yz)

theorem bound_data (W : Space M) (it : Indexed M t) (rt : Regular M t)
    (nt : n ∈ t) (hy : Pow M (prod t t) Y)
    (g : b ∈ first M n t Y) (s : f ∈ Short M n (entries e t)) :
    ∃ z ∈ t, Under (pair (pair p b) f) z := by
  obtain ⟨a,_,c,_,rfl,_⟩ := mem_pairSep.mp g
  obtain ⟨l,m,⟨i,k,u,v⟩,_⟩ := (first_iff hy).mp g
  obtain ⟨d,dt,b₁⟩ := small_bound W it rt m l ⟨_,rt.1.1.1 _ nt _ k,u,v⟩
  obtain ⟨z,zt,b₂⟩ := bound_entries W it rt nt s
  have up (w) (dw : d ⊆ w) (zw : z ⊆ w) : Under (pair (pair p (pair a c)) f) w := by
    refine field_pair.mpr ⟨field_pair.mpr (field_pair.mpr (fun _ h => dw (b₁ h))),?_⟩
    intro x h
    obtain ⟨b,y,rfl,v,z,rfl,k⟩ := b₂ _ h
    exact field_pair.mpr (field_pair.mpr (zw k))
  rcases comparable (rt.1.1.sub dt) (rt.1.1.sub zt) with l|l
  · exact ⟨z,zt,up _ l (fun _ m => m)⟩
  exact ⟨d,dt,up _ (fun _ m => m) l⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
