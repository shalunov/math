import IU1772HeadsPrincipal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
include hi lbl in
theorem limit_head (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (im : i ∈ M) (sub : i ⊆ D) (lim : Limit i) :
    SmallIn M n (b₀.left im sub).carrier := by
  have W := d₀.space
  obtain ⟨a,an,b,bn,init,nx,k⟩ := (d₀.scale.2 _ hi _ lbl.1 lbl.2.2.2.1).2 lim
  have am := W.down (W.down d₀.bound lbl.1) an
  have bound {j x y z} (ji : j ∈ i) (q : Labels L V T E j x y z) : z ⊆ a := by
    obtain ⟨s,_,r,_,l,m,u⟩ := k _ ji _ q.1 q.2.2.2.1
    obtain ⟨_,_,p,w⟩ := d₀.true_labels (sub ji) q
    have h₁ := next_unique l p
    subst s
    have h₂ := next_unique m w
    subst r
    exact u.elim (fun e => fun _ l => e ▸ l) (fun v => init.1.1 _ v)
  obtain ⟨j,ji,_⟩ := lim.1
  obtain ⟨x,y,z,p⟩ := d₀.labels (sub ji)
  obtain ⟨dx,rx,xy,yz⟩ := d₀.true_labels (sub ji) p
  have xa := bound ji p (yz.2.1.1.1 _ yz.1 _ xy.1)
  have da := init.1.1 _ xa _ dx
  have inf : Infinite M a := by
    refine ⟨init,?_⟩
    intro m
    exact (site_infinite d₀ (sub ji) p).1.2
      ⟨rx.1.1,m.2.2 _ xa,fun _ l => m.2.2 _ (init.1.1 _ xa _ l)⟩
  refine ⟨b,bn,nx.2.1.1,power_count (b₀.narrow im sub) h om o
    (range_index d₀ om o h sr) am inf nx (fun _ l => init.1.1 _ da _ (sub l)) ?_⟩
  intro r u
  obtain ⟨_,_,_,v⟩ := d₀.labels (sub u)
  exact fiber_fits d₀ om o (sub u) v h b₀ sr f am (bound u v)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
