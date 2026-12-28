import IU1772TailsBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D)

theorem bank_closed (idx : Indexed M U) (nm : n ∈ M)
    (cl : ∀ i, ∀ hi : i ∈ D, ClosedAt (b₀.site hi) n) : ClosedAt b₀.forcing n := by
  intro I u v ev cmp
  have W := b₀.space
  have im := W.down nm u
  obtain ⟨F,fm,r⟩ := ev
  let Z := pairSep (Lower M I F U A R) D U
  have all (i) (hi : i ∈ D) : ∃ x ∈ U, pair i x ∈ Z := by
    obtain ⟨p,m⟩ := cl i hi I u (fun k => b₀.read hi (v k))
      (encoded_coordinate b₀ hi im v ⟨F,fm,r⟩)
      (fun a b => (cmp a b).imp (fun k => b₀.read_mono hi k) (fun k => b₀.read_mono hi k))
    have x := (fiber_iff.mp p.property).1
    exact ⟨_,x,rel_pair.mpr ⟨hi,x,(lower_iff b₀ hi v r p).mpr m⟩⟩
  obtain ⟨f,m,a,k⟩ := selected_fn W b₀.dom idx (lower_mem b₀ im fm) all
  have vf : Valid M D U A f := by
    refine ⟨m,a,?_⟩
    intro z e
    obtain ⟨i,_,x,_,rfl⟩ := mem_prod.mp (a.1 e)
    exact (rel_pair.mp (k _ _ e)).2.2.1
  refine ⟨⟨_,b₀.carrier_read.mpr vf⟩,?_⟩
  intro j
  apply b₀.order_read.mpr
  refine ⟨vf,b₀.carrier_read.mp (v j).property,?_⟩
  intro i _ x _ y hy h l
  exact (rel_pair.mp (k _ _ h)).2.2.2 _ j.property _ (W.down b₀.forcing.carrier_mem
    (v j).property) ((r j _).mpr rfl) _ hy l

theorem bank_index (h : Hyp M D L) (idx : Indexed M U) (di : Indexed M H)
    (b₁ : Bank M H U A R) : Indexed M b₁.forcing.carrier := by
  have W := b₁.space
  have z := Indexed.product W h di idx
  obtain ⟨Y,hy⟩ := W.power z.1
  refine Indexed.sub W (Indexed.power W h z hy) b₁.forcing.carrier_mem ?_
  intro p a
  obtain ⟨m,f,_⟩ := b₁.carrier_read.mp a
  exact (hy.2 _).mpr ⟨m,f.1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
