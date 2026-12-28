import IU1772JumpsBound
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
theorem full_interval (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    Spectrum (extension b₀.forcing G) n t e := by
  have W := d₀.space
  have U := generic_space B g
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  have he := W.down d₀.bound lbl.2.2.1
  obtain ⟨_,hy⟩ := W.power (W.prod ht ht)
  obtain ⟨c,_,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi lbl
  obtain ⟨rn,re,_⟩ := (full_preservation_iff d₀ om o B h b₀ sr f g).1 i hi n t e lbl
  have ie := high_index U (sub he) re te.1 nt.1
  have incl : n ⊆ t := nt.2.1.1.1 _ nt.1
  obtain ⟨A,pa⟩ := U.power (sub ht)
  have up := at_jump d₀ om o hi lbl B h b₀ sr f g c pa
  obtain ⟨Z,pz⟩ := U.power (sub (W.prod hn hn))
  have nn := sub (W.prod hn hn)
  have sq := lift_injection sub c.lower.sq
  have p := power_inj U nn (sub ht) pz pa (compose_injections U nn (sub hn) (sub ht)
    sq (identity_below U (sub hn) incl))
  have iz := indexed_below U ie pz.1 (compose_injections U pz.1 pa.1 (sub he) p up)
  obtain ⟨G₁,g₁,v⟩ := preparation_in d₀ om o hi lbl B h b₀ sr f g
  have lo := Numbers.lower d₀ hi lbl B h c g₁ U sub v rn.1 pz iz
  apply spectrum U (sub hn) (sub ht) incl
  intro x m a b
  obtain ⟨R,pr⟩ := U.power m
  have i₁ := power_inj U nn m pz pr (compose_injections U nn (sub hn) m sq a)
  have i₂ := power_inj U m (sub ht) pr pa b
  refine ⟨R,pr.1,?_,bernstein U pr.1 (sub he)
    (compose_injections U pr.1 pa.1 (sub he) i₂ up)
    (compose_injections U (sub he) pz.1 pr.1 lo i₁)⟩
  intro z zm
  exact ⟨fun k _ l => ((pr.2 z).mp k).2 l,fun k => (pr.2 z).mpr ⟨zm,fun _ l => k _ l⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
