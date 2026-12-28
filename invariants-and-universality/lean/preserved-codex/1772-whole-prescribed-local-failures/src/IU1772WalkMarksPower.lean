import IU1772WalkMarksSigned
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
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
variable (am : A ∈ M) (ol : O ⊆ L)
    (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)

include B am ol lang in
theorem full_preservation (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) :
    let N := extension b₀.forcing G
    Preserves M N ∧ ¬ Forbidden B b₀.forcing G ∧ ArithmeticPart N D V ∧ SingularLaw N ∧
      (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e →
        Next N n t ∧ Next N t e ∧ Spectrum N n t e) ∧
      (∀ r ∈ N, Infinite N r → ¬ RangeAt D V r →
        ∃ s ∈ M, Next M r s ∧ Regular N s ∧ Next N r s ∧ PowerSize N r s) := by
  intro N
  have W := d₀.space
  obtain ⟨u,v,_⟩ := preservation_by_projections d₀ om o B h b₀ sr f g
  have p : Preserves M N := by
    apply v.mpr
    intro i hi out n t e lbl
    have hn := W.down d₀.bound lbl.1
    have ht := W.down d₀.bound lbl.2.1
    obtain ⟨_,hy⟩ := W.power (W.prod ht ht)
    obtain ⟨_,_,_,_,d,b,pr,gq,_⟩ :=
      (Rectangles.branches d₀ om o hi lbl B hn ht hy h b₀ sr f g).2 out
    obtain ⟨a,c,_⟩ := signed_preservation d₀ hi lbl B hn ht hy om o am ol lang h z d b _ gq
    exact ⟨_,pr,gq,a,c⟩
  obtain ⟨l,k,s,a,_⟩ := continuum_and_singulars d₀ om o B h b₀ sr f g z
  refine ⟨p,u.mp p,a.mpr p,s,?_,k⟩
  intro i hi n t e lbl
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi lbl
  exact ⟨(p.next W.down (W.down d₀.bound lbl.2.1)).mp nt,
    (p.next W.down (W.down d₀.bound lbl.2.2.1)).mp te,l _ hi _ _ _ lbl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
