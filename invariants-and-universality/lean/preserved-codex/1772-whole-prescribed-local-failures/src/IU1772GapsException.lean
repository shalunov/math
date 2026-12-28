import IU1772GapsSuccessor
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
theorem drop_exact (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (rr : Regular M r) (d : Drop (extension b₀.forcing G) r I) :
    ∃ i ∈ D, ∃ n t e, Labels L V T E i n t e ∧ I = n ∧ r = t ∧
      ∃ im : insert i i ∈ M, ∃ sub : insert i i ⊆ D,
        let Q := b₀.left im sub
        let Gq := b₀.project im sub '' G
        Generic Q Gq ∧ ∃ w : Code Q, Cofinal n t (w.get Gq) := by
  have W := d₀.space
  have l := drop_below d₀ om o B h b₀ sr f g rm rr d
  obtain ⟨i,hi,a,b,c,v,k,u⟩ := first_large d₀ l
  obtain ⟨j,m,w⟩ := drop_successor d₀ om o hi v B h b₀ sr f g rm rr d k u
  subst i
  have od := h.cf.1
  have hj := od.1 _ hi _ m
  have im := W.down d₀.dom hi
  have sub : insert j j ⊆ D := od.1 _ hi
  obtain ⟨n,t,e,p⟩ := d₀.labels hj
  have ni := u _ m _ _ _ p
  obtain ⟨_,rn,nt,te⟩ := d₀.true_labels hj p
  obtain ⟨gp,_,agr,_,read⟩ := at_cut d₀ om o hi v B h b₀ sr f g im sub
  have small : ¬ e ⊆ r := by
    intro s
    exact move_agreement agr rm (inclusive_regular d₀ om o hj p B h b₀ sr f g im sub rm rr s)
      d.1 k d.2.2.1
  have rt : r = t := by
    rcases cases_site nt te rr.1 with m|m|m|m
    · exact (mem_irrefl _ (ni (m d.1))).elim
    · exact m
    · exact (small (fun _ z => m.symm ▸ z)).elim
    exact (small (rr.1.1.1 _ m)).elim
  subst r
  have ri := drop_length B g rm rr d
  have a₁ : I = n := by
    by_contra ne
    exact nt.2.2 _ d.1 ⟨ord_cut rn.1.1 ri.1.1 ni (Ne.symm ne),ri.1⟩
  subst I
  obtain ⟨z,tz,q⟩ := d.2.2.1
  obtain ⟨y,r⟩ := read _ k _ rm _ tz q.1
  exact ⟨j,hj,n,t,e,p,rfl,rfl,im,sub,gp,y,by rwa [r]⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
