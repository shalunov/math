import IU1772TailsSite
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
include d₀ hi lbl
theorem spaced (hj : j ∈ D) (v : Labels L V T E j a b c) (ji : j ∈ i) :
    a ∈ n ∧ b ∈ n ∧ c ∈ n := by
  obtain ⟨_,rn,_,_⟩ := d₀.true_labels hi lbl
  obtain ⟨s,sm,r,rm,x,y⟩ := (d₀.scale.2 _ hi _ lbl.1 lbl.2.2.2.1).1 _ ji _ v.1 v.2.2.2.1
  have ts := (d₀.table.tau.2.2 _ hj _ v.1 v.2.2.2.1 _ (d₀.ordinal.1 _ lbl.1 _ sm)).mpr x
  have q := (d₀.table.tau.2.1.2 _ hj).unique ts v.2.2.2.2.1
  subst s
  have er := (d₀.table.eta.2.2 _ hj _ v.2.1 v.2.2.2.2.1 _ (d₀.ordinal.1 _ lbl.1 _ rm)).mpr y
  have u := (d₀.table.eta.2.1.2 _ hj).unique er v.2.2.2.2.2
  exact ⟨rn.1.1.1 _ sm _ x.1,sm,u ▸ rm⟩

theorem tail_labels (hj : j ∈ D) (v : Labels L V T E j a b c) (k : j ∉ i) :
    n ⊆ a ∧ (j ≠ i → e ∈ a) := by
  obtain ⟨dn,rn,_,_⟩ := d₀.true_labels hi lbl
  rcases (rn.1.1.sub dn).2.2 i hi j hj with u|u|u
  · have m := spaced d₀ hj v hi lbl u
    have r := (d₀.true_labels hj v).2.1
    exact ⟨fun _ l => r.1.1.1 _ m.1 _ l,fun _ => m.2.2⟩
  · subst j
    have r := (d₀.scale.1.1.2 _ hi).unique lbl.2.2.2.1 v.2.2.2.1
    exact ⟨fun _ l => r ▸ l,fun ne => (ne rfl).elim⟩
  exact (k u).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
