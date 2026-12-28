import IU1772StackAccum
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
def PowerPart (N D V r : ZFSet.{u}) :=
  ∃ s ∈ N, Next N r s ∧ (RangeAt D V r → ∃ t ∈ N, Next N s t ∧ PowerSize N r t) ∧
    (¬ RangeAt D V r → PowerSize N r s)

def ArithmeticPart (N D V : ZFSet.{u}) :=
  ∀ r ∈ N, Infinite N r → PowerPart N D V r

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
theorem hit (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (k : RangeAt D V r) :
    let N := extension b₀.forcing G
    Infinite M r ∧ Infinite N r ∧ Regular N r ∧
      ∃ t ∈ M, ∃ e ∈ M, Next M r t ∧ Next M t e ∧ Regular N e ∧ Spectrum N r t e := by
  intro N
  obtain ⟨i,m,v⟩ := k
  obtain ⟨n,t,e,l⟩ := d₀.labels m
  have eq := (d₀.scale.1.1.2 _ m).unique l.2.2.2.1 v
  subst n
  have a := (site_infinite d₀ m l).1
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels m l
  obtain ⟨rn,re,_⟩ := (full_preservation_iff d₀ om o B h b₀ sr f g).1 i m r t e l
  exact ⟨a,⟨rn.1,a.2⟩,rn,t,d₀.space.down d₀.bound l.2.1,e,d₀.space.down d₀.bound l.2.2.1,
    nt,te,re,full_interval d₀ om o m l B h b₀ sr f g⟩

include B in
theorem width (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M)
    (rm : r ∈ extension b₀.forcing G) (ir : Infinite (extension b₀.forcing G) r) :
    Width M (extension b₀.forcing G) r := by
  by_cases k : RangeAt D V r
  · obtain ⟨_,_,_,t,tm,e,em,nt,te,_,p⟩ := hit d₀ om o B h b₀ sr f g k
    exact ⟨_,tm,nt,.inr ⟨_,em,te,p.1⟩⟩
  obtain ⟨_,sm,w,_,_,p⟩ := away d₀ om o B h b₀ sr f g z rm ir k
  exact ⟨_,sm,w,.inl p⟩

include B in
theorem all_singular (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) :
    SingularLaw (extension b₀.forcing G) := by
  intro r rm s
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have m := no_new_ordinals (height b₀.forcing B z) rm s.1.1.1
  have k : ¬ RangeAt D V r := fun q => not_regular s (hit d₀ om o B h b₀ sr f g q).2.2.1
  obtain ⟨_,sm,_,_,nx,p⟩ := away d₀ om o B h b₀ sr f g z rm s.1 k
  refine ⟨strong d₀.space h om o (generic_space B g) inc m s ?_,_,inc sm,nx,p⟩
  exact fun _ a i => width d₀ om o B h b₀ sr f g z (inc (d₀.space.down m a)) i
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
