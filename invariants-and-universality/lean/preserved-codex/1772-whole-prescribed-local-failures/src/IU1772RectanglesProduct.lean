import IU1772RectanglesSites
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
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
theorem preservation_by_projections (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    let N := extension b₀.forcing G
    (Preserves M N ↔ ¬ Forbidden B b₀.forcing G) ∧
    (Preserves M N ↔ (∀ i, ∀ hi : i ∈ D, i ∉ S → ∀ n t e, Labels L V T E i n t e →
      ∃ Q : InternalForcing M, MixedBank.Projects b₀ hi i Q ∧
        let Gq := MixedBank.projection b₀ hi Q i G
        Generic Q Gq ∧ Preserves M (extension Q Gq) ∧ ¬ Forbidden B Q Gq)) ∧
    (D ⊆ S → Preserves M N ∧ ¬ Forbidden B b₀.forcing G) ∧
    (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e →
      Regular N n ∧ Regular N e ∧ (i ∈ S → Regular N t)) ∧
    (∀ r ∈ M, Regular M r → ∀ I, Drop N r I →
      ∃ i, ∃ hi : i ∈ D, i ∉ S ∧ ∃ e, Labels L V T E i I r e ∧
      ∃ Q : InternalForcing M, MixedBank.Projects b₀ hi i Q ∧
        let Gq := MixedBank.projection b₀ hi Q i G
        let Z := extension Q Gq
        Generic Q Gq ∧ (∃ w : Code Q, Cofinal I r (w.get Gq)) ∧ Below Z r I ∧ Forbidden B Q Gq) := by
  intro N
  have u := preservation_iff B g
  have v := preservation_sites d₀ om o B h b₀ sr f g
  refine ⟨u,v,?_,?_,?_⟩
  · intro sub
    have p := v.mpr (fun _ hi out => (out (sub hi)).elim)
    exact ⟨p,u.mp p⟩
  · intro i hi n t e l
    obtain ⟨a,b,_⟩ := (full_preservation_iff d₀ om o B h b₀ sr f g).1 i hi n t e l
    exact ⟨a,b,stopped_regular d₀ om o hi l B h b₀ sr f g⟩
  intro r rm rr I dr
  obtain ⟨i,hi,n,t,e,l,rfl,rfl,sm,inc,_,w,co⟩ := drop_exact d₀ om o B h b₀ sr f g rm rr dr
  have k : ¬ Regular N r := fun a => a.2.2.2 _ dr.1 dr.2.2.1
  have out : i ∉ S := fun si => k (stopped_regular d₀ om o hi l B h b₀ sr f g si)
  obtain ⟨_,hy⟩ := d₀.space.power (d₀.space.prod rm rm)
  obtain ⟨_,_,_,_,d,_,a,m,_,_,b,c⟩ :=
    (branches d₀ om o hi l B (d₀.space.down rm dr.1) rm hy h b₀ sr f g).2 out
  obtain ⟨y,ym,p⟩ := isolate d₀ om o hi l B h b₀ sr f g _
    (d₀.space.down d₀.dom hi) a sm inc w co
  obtain ⟨x,xn,xh,rfl⟩ := (mem_extension _ _ _).mp ym
  exact ⟨i,hi,out,e,l,_,a,m,⟨⟨x,xn,xh⟩,p⟩,of_not_not (k ∘ b.mpr),of_not_not (k ∘ c.mpr)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
