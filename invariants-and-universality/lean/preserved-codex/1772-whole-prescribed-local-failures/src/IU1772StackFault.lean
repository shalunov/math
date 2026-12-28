import IU1772StackSingular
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
theorem power_le (W : Space N) (sm : s ∈ N) (tm : t ∈ N)
    (p : PowerSize N r s) (q : PowerSize N r t) : Below N s t := by
  obtain ⟨X,xm,k,d⟩ := p
  obtain ⟨Y,ym,l,g,gm,j,_⟩ := q
  have e : X = Y := by
    apply ZFSet.ext
    intro z
    exact ⟨fun h => (l _ (W.down xm h)).mpr ((k _ (W.down xm h)).mp h),
      fun h => (k _ (W.down ym h)).mpr ((l _ (W.down ym h)).mp h)⟩
  subst Y
  exact compose_injections W sm xm tm (EqualSize.reverse W xm sm d) ⟨_,gm,j⟩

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
theorem necessary (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (p : PowerPart (extension b₀.forcing G) D V n) :
    Regular (extension b₀.forcing G) t := by
  have W := generic_space B g
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi lbl
  obtain ⟨s,_,ns,m,_⟩ := p
  obtain ⟨v,vm,sv,w⟩ := m ⟨i,hi,lbl.2.2.2.1⟩
  have tm := d₀.space.down d₀.bound lbl.2.1
  apply survives d₀.space h om o W inc tm (site_infinite d₀ hi lbl).1 nt
  by_cases eq : t = s
  · exact eq.symm ▸ ns.2.1
  have i₀ := ground_initial_of_initial b₀.forcing B g ns.2.1
  have ts := ord_cut nt.2.1.1 i₀.1 (next_below i₀ nt ns.1) eq
  have es := next_below i₀ te ts
  have ev : e ∈ v := by
    by_cases q : e = s
    · exact q.symm ▸ sv.1
    exact sv.2.1.1.1 _ sv.1 _ (ord_cut te.2.1.1 i₀.1 es q)
  have em := inc (d₀.space.down d₀.bound lbl.2.2.1)
  exact (sv.2.1.2 _ ev (power_le W vm em w (full_interval d₀ om o hi lbl B h b₀ sr f g).1)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
