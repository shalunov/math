import IU1772HeadsLimit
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
theorem head_size (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (im : i ∈ M) (sub : i ⊆ D) : SmallIn M n (b₀.left im sub).carrier := by
  have W := d₀.space
  obtain ⟨dn,rn,_,_⟩ := d₀.true_labels hi lbl
  have od := rn.1.1.sub dn
  have oi := od.sub hi
  by_cases a : Nonvoid i
  · by_cases k : Limit i
    · exact limit_head d₀ om o hi lbl h b₀ sr f im sub k
    have ex : ∃ j ∈ i, ∀ w ∈ i, j ∉ w := by
      by_contra! ne
      exact k ⟨a,ne⟩
    obtain ⟨j,ji,l⟩ := ex
    have u := sub ji
    obtain ⟨x,y,z,p⟩ := d₀.labels u
    have zn := (spaced d₀ hi lbl u p ji).2.2
    have oz := d₀.ordinal.sub p.2.2.1
    obtain ⟨dx,_,xy,yz⟩ := d₀.true_labels u p
    have dz := oz.1 _ yz.1 _ (xy.2.1.1.1 _ xy.1 _ dx)
    exact ⟨z,zn,oz,principal d₀ om o u p h b₀ sr f im sub (oz.1 _ dz _ hi)
      (fun _ m => (oi.2.2 _ m _ ji).elim Or.inl (fun v => .inr (v.resolve_right (l _ m))))⟩
  have z := SmallIn.single W d₀.dom od dn (empty_stage od hi)
  refine small_sub W (W.down d₀.bound lbl.1) z (b₀.left im sub).carrier_mem ?_
  intro x m
  refine mem_singleton.mpr ((eq_empty _).mpr ?_)
  intro y w
  obtain ⟨j,ji,_⟩ := mem_prod.mp ((graph_iff.mp m).2.1.1 w)
  exact a ⟨j,ji,rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
