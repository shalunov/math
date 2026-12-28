import IU1772StackShort
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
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
variable (B : GroundZF M)
include B in
theorem choose_bits (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (sub : H ⊆ D) (d : Directory M V V₁ Y₁ r H Z)
    (ym : y ∈ extension b₀.forcing G) :
    ∀ i ∈ H, ∃ a ∈ r, Bit (extension b₀.forcing G) V V₁ Z (filterSet b₀.forcing G) y i a := by
  have W := d₀.space
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  intro i ik
  have hi := sub ik
  obtain ⟨n,t,e,l⟩ := d₀.labels hi
  have j := next_index d₀ hi l
  have s : insert i i ⊆ D := h.cf.1.1 _ j
  have m := W.down d₀.dom j
  obtain ⟨a,b,c,p⟩ := d₀.labels j
  have ne := (spaced d₀ j p hi l (mem_insert _ _)).1
  have nm := W.down d₀.bound l.1
  have u := (at_cut d₀ om o j p B h b₀ sr f g m s).2.2.2.1
  have k : SmallIn M a n := ⟨n,ne,d₀.ordinal.sub l.1,identity_below W nm (fun _ v => v)⟩
  have a₀ := (u n nm k (y ∩ n) (fun _ v => (mem_inter.mp v).2)).mpr
    (inter_mem (generic_space B g) ym (inc nm))
  exact bit_at b₀ m s B g nm a₀ ik d₀.scale.1.1 l.2.2.2.1
    ⟨mem_insert _ _,fun _ e => mem_insert_of_mem _ e,fun _ x => (mem_insert_iff.mp x).symm⟩ d

include B in
theorem old_code (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (hm : H ∈ M) (sub : H ⊆ D) (lim : Limit H)
    (rm : r ∈ M) (u : Early L V T E H r)
    (d : Directory M V V₁ Y₁ r H Z)
    (ir' : Infinite (extension b₀.forcing G) r)
    (ym : y ∈ extension b₀.forcing G) :
    ∃ p ∈ M, Assembled (extension b₀.forcing G) V V₁ Z (filterSet b₀.forcing G) H r y p := by
  have W := d₀.space
  have U := generic_space B g
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have fm := filterSet_mem_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  obtain ⟨_,q,p⟩ := Tails.initial d₀ om o B h b₀ sr f
  obtain ⟨n,t,e,l⟩ := d₀.labels q
  have dn := (d₀.true_labels q l).1
  obtain ⟨i,k,_⟩ := lim.1
  obtain ⟨x,a,b,v⟩ := d₀.labels (sub k)
  have dr := u _ k _ _ _ v (d₀.true_labels (sub k) v).1
  exact coded U inc hm rm ir' d₀.values b₀.res d.1 fm ym
    (fun _ m c => short_domain W U inc hm d₀.dom sub dn rm dr ((p _ _ _ l).2 G g).1 m c)
    (choose_bits d₀ om o B h b₀ sr f g sub d ym)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
