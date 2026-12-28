import IU1772JumpsBounded
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles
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
variable (B : GroundZF M)
include B hi lbl in
theorem small_segment (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (ir : Infinite M r) (sm : s ∈ M) (rs : Next M r s)
    (k : ¬ RangeAt D V r) (m : r ∈ n)
    (im : i ∈ M) (sub : i ⊆ D) (sz : Below M (b₀.left im sub).carrier r) :
    PowerSize (extension b₀.forcing G) r s := by
  have W := d₀.space
  obtain ⟨_,inf,_⟩ := ordinary_next d₀ om o B h b₀ sr f g ir k sm rs
  obtain ⟨q,_,_,v,_⟩ := at_cut d₀ om o hi lbl B h b₀ sr f g im sub
  apply small_order B q h om o (generic_space B g)
    (ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g)
    (cut_filter b₀ im sub B g) rm ir sm rs inf sz
  intro y u l
  exact (v r rm ⟨r,m,ir.1.1,identity_below W rm (fun _ z => z)⟩ y l).mpr u

include B hi lbl in
theorem successor_segment (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (ir : Infinite M r) (sm : s ∈ M) (rs : Next M r s)
    (k : ¬ RangeAt D V r) (m : r ∈ n) (u : Early L V T E i r)
    (v : Nonvoid i) (q : ¬ Limit i) :
    PowerSize (extension b₀.forcing G) r s := by
  have W := d₀.space
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi lbl
  have od := rn.1.1.sub dn
  have oi := od.sub hi
  have ex : ∃ j ∈ i, ∀ w ∈ i, j ∉ w := by
    by_contra! ne
    exact q ⟨v,ne⟩
  obtain ⟨j,ji,l⟩ := ex
  have sub : i ⊆ D := od.1 _ hi
  have hj := sub ji
  obtain ⟨x,y,z,p⟩ := d₀.labels hj
  have a := u _ ji _ _ _ p
  obtain ⟨dx,rx,xy,yz⟩ := d₀.true_labels hj p
  have oz := yz.2.1.1
  have dz := oz.1 _ yz.1 _ (xy.2.1.1.1 _ xy.1 _ dx)
  have im := W.down d₀.dom hi
  have b := principal d₀ om o hj p h b₀ sr f im sub (oz.1 _ dz _ hi)
    (fun _ m => (oi.2.2 _ m _ ji).elim Or.inl (fun w => .inr (w.resolve_right (l _ m))))
  have c : z ⊆ r → PowerSize (extension b₀.forcing G) r s := by
    intro zr
    have zm := W.down d₀.bound p.2.2.1
    exact small_segment d₀ om o hi lbl B h b₀ sr f g rm ir sm rs k m im sub
      (compose_injections W (b₀.left im sub).carrier_mem zm rm b (identity_below W zm zr))
  rcases cases_site xy yz ir.1 with w|w|w|w
  · have eq := ZFSet.ext (fun _ => ⟨fun u => w u,fun u => a u⟩)
    exact (k ⟨j,hj,eq.symm ▸ p.2.2.2.1⟩).elim
  · subst r
    have eq := next_unique yz rs
    subst s
    exact (full_interval d₀ om o hj p B h b₀ sr f g).2.1
  · exact c (fun _ m => w.symm ▸ m)
  exact c (ir.1.1.1 _ w)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
