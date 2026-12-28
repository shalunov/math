import IU1772GapsLength
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D)

theorem tag_groups (P : InternalForcing M) (jm : j ∈ M) (l : MixedBank.Link U A R i j P)
    (em : e ∈ M) (g : Groups P t e) : Groups (b₀.site hi) t e := by
  intro v a m
  have all (k) := (l.1 _).mp (m k)
  choose p u q using all
  have r : Encoded M (fun k => pair j (p k)) := (funext q) ▸ a
  have W := b₀.space
  have x := (unpack W em (singleton_mem W jm) P.carrier_mem (fun _ => mem_singleton.mpr rfl) u r).2
  refine consequence (g p x u) ?_
  intro k z h
  obtain ⟨s,sm,l₁,l₂⟩ := h
  rw [q k,q z]
  exact ⟨_,(l.1 _).mpr ⟨_,sm,rfl⟩,(link_order b₀ hi P l sm (u k)).mpr l₁,
    (link_order b₀ hi P l sm (u z)).mpr l₂⟩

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
variable (lbl : Labels L V T E i n t e)
include lbl in
theorem site_groups (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) (c : Capacity M n t e) : Groups (b₀.site hi) t e := by
  have W := d₀.space
  by_cases si : i ∈ S
  · have p := (to_stop d₀ hi b₀ (pool_index W h d₀.supports d₀.incidences sr).1 si).1
    exact tag_groups b₀ hi _ d₀.dom p c.upper.tm (fun _ u m => prep_scheme d₀ hi lbl h c u m)
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  obtain ⟨Y',hy⟩ := W.power (W.prod ht ht)
  obtain ⟨_,_,_,_,d,_,p⟩ := to_signed d₀ om o hi lbl hn ht hy b₀ sr si f
  have v := ground_groups d₀ hi lbl h c hn ht hy
  obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
  exact tag_groups b₀ hi _ (W.down d₀.dom hi) p.1 d.em
    (stage_groups d h c (nt.2.1.1.1 _ nt.1 _ dn) hi te v (fun _ a => a) d.ord)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
