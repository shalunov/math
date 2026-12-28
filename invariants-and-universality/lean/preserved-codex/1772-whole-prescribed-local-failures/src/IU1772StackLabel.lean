import IU1772StackChoose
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
include d₀ in
theorem ends_below (sub : H ⊆ D) (lim : Limit H) (u : Early L V T E H r)
    (k : i ∈ H) (l : Labels L V T E i n t e) : n ∈ r ∧ t ∈ r ∧ e ∈ r := by
  obtain ⟨a,m,v⟩ := lim.2 _ k
  obtain ⟨x,y,z,p⟩ := d₀.labels (sub m)
  have b := u _ m _ _ _ p
  obtain ⟨s,t,w⟩ := spaced d₀ (sub m) p (sub k) l v
  exact ⟨b s,b t,b w⟩

theorem label_codes (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (hm : H ∈ M) (sub : H ⊆ D) (lim : Limit H)
    (rm : r ∈ M) (ir : Infinite M r) (u : Early L V T E H r) :
    ∃ Z, Directory M V V₁ Y₁ r H Z := by
  have W := d₀.space
  obtain ⟨j,jh,_⟩ := lim.1
  obtain ⟨x,y,z,p⟩ := d₀.labels (sub jh)
  have dx := (d₀.true_labels (sub jh) p).1
  have dr := u _ jh _ _ _ p dx
  have idx := self_index W rm ir
  refine directory W h d₀.values (range_index d₀ om o h sr) b₀.allowed idx ir.1.1 hm
    (indexed_part W idx ir.1.1 dr) ?_
  intro i k
  have hi := sub k
  obtain ⟨n,t,e,l⟩ := d₀.labels hi
  obtain ⟨nr,_,er⟩ := ends_below d₀ sub lim u k l
  have inc : insert i i ⊆ D := h.cf.1.1 _ (next_index d₀ hi l)
  have m := W.down d₀.dom (next_index d₀ hi l)
  have pt := (b₀.left m inc).carrier_mem
  have nm := W.down rm nr
  obtain ⟨A',po⟩ := W.power (W.prod nm pt)
  refine ⟨n,nr,l.2.2.2.1,inc,_,pt,rfl,_,po,?_⟩
  have em := W.down rm er
  obtain ⟨a,am,ea,_⟩ := h.gch e em (site_infinite d₀ hi l).2.2
  have sz := Heads.through d₀ om o hi l h b₀ sr f m inc
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi l
  have ne := te.2.1.1.1 _ te.1 _ nt.1
  have bv := count_power W h om o em (site_infinite d₀ hi l).2.2 ea
    ⟨nm,identity_below W nm (te.2.1.1.1 _ ne)⟩ ⟨pt,sz⟩ po
  exact compose_injections W po.1 am rm bv.2 (identity_below W am (next_below ir.1 ea er))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
