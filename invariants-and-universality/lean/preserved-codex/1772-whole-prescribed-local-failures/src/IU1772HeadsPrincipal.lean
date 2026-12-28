import IU1772HeadsSizes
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
theorem principal (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (hm : H ∈ M) (hs : H ⊆ D) (he : H ∈ e)
    (last : ∀ j ∈ H, j ∈ i ∨ j = i) : Below M (b₀.left hm hs).carrier e := by
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have W := d₀.space
  have z {x} (k : x ∈ L) := indexed_part W (base_index W h) d₀.ordinal k
  have c := capacity W h hi dn rn nt te (z lbl.1) (z lbl.2.1) (z lbl.2.2.1)
  have em := c.upper.tm
  apply short_head (b₀.narrow hm hs) h (range_index d₀ om o h sr) c dn hi he
  intro j m
  rcases last j m with ji|rfl
  · obtain ⟨_,_,_,p⟩ := d₀.labels (hs m)
    have k := (spaced d₀ hi lbl (hs m) p ji).2.2
    have l := te.2.1.1.1 _ te.1 _ (nt.2.1.1.1 _ nt.1 _ k)
    exact fiber_fits d₀ om o (hs m) p h b₀ sr f em (te.2.1.1.1 _ l)
  exact fiber_fits d₀ om o hi lbl h b₀ sr f em (fun _ k => k)

include hi lbl in
theorem through (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) (hm : insert i i ∈ M) (hs : insert i i ⊆ D) :
    Below M (b₀.left hm hs).carrier e := by
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have ie := rn.1.1.1 _ dn _ hi
  obtain ⟨s,m,k⟩ := ordinal_step rn.1.1 ie ⟨_,dn,hi⟩
  have a : insert i i = s := by
    apply ZFSet.ext
    intro x
    rw [mem_insert_iff]
    exact ⟨fun l => l.elim (fun e => e.symm ▸ k.1) (k.2.1 _),fun w => (k.2.2 _ w).symm⟩
  have l := te.2.1.1.1 _ te.1 _ (nt.2.1.1.1 _ nt.1 _ m)
  exact principal d₀ om o hi lbl h b₀ sr f hm hs (a.symm ▸ l) (fun _ u => (mem_insert_iff.mp u).symm)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
