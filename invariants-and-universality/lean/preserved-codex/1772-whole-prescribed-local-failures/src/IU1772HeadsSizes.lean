import IU1772HeadsPower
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
theorem fiber_fits (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) (am : a ∈ M) (s : e ⊆ a) :
    Below M (fiber V₁ Y₁ i) a := by
  have W := d₀.space
  have z := (mixed_site hi d₀ om o lbl h b₀ sr f).2
  have em := W.down d₀.bound lbl.2.2.1
  exact compose_injections W z.1 em am z.2 (identity_below W em s)

include d₀ hi lbl in
theorem site_infinite : Infinite M n ∧ Infinite M t ∧ Infinite M e := by
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have W := d₀.space
  have m : Infinite M n := by
    refine ⟨rn.1,?_⟩
    intro p
    obtain ⟨x,l,s⟩ := p.2.1 ⟨_,dn,rfl⟩
    obtain ⟨y,k,a⟩ := larger W d₀.dom dn hi (W.down d₀.bound lbl.1) rn l
    rcases s.2.2 y k with j|j
    · exact mem_asymm a j
    subst y
    exact mem_asymm a a
  exact ⟨m,next_inf m nt,next_inf (next_inf m nt) te⟩

theorem total_size (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) (la : Next M L a) :
    Below M b₀.forcing.carrier a := by
  have W := d₀.space
  obtain ⟨r,rl,_⟩ := h.singular.2
  obtain ⟨i,hi,n,nl,k,_⟩ := d₀.scale.1.2.2 _ rl
  have dl := d₀.ordinal.1 _ nl _ (d₀.scale.1.2.1 _ hi _ nl k).1
  apply power_count b₀ h om o (range_index d₀ om o h sr) d₀.bound h.singular.1 la (d₀.ordinal.1 _ dl)
  intro j m
  obtain ⟨_,_,_,u⟩ := d₀.labels m
  exact fiber_fits d₀ om o m u h b₀ sr f d₀.bound (d₀.ordinal.1 _ u.2.2.1)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
