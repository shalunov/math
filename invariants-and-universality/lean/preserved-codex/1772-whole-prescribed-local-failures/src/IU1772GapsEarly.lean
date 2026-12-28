import IU1772GapsRegular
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
def Early (L V T E i I : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ a b c, Labels L V T E j a b c → a ⊆ I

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

include d₀ in
theorem first_large (il : I ∈ L) :
    ∃ i ∈ D, ∃ n t e, Labels L V T E i n t e ∧ I ∈ n ∧ Early L V T E i I := by
  obtain ⟨j,m,x,_,p,l⟩ := d₀.scale.1.2.2 _ il
  obtain ⟨n,t,e,q⟩ := d₀.labels m
  have d := (d₀.true_labels m q).1
  have od := (d₀.ordinal.sub q.1).sub d
  let A₁ := fun i => ∃ n t e, Labels L V T E i n t e ∧ I ∈ n
  have y := (d₀.scale.1.1.2 _ m).unique p q.2.2.2.1
  obtain ⟨i,⟨u,⟨a,b,c,w,v⟩,k⟩,_⟩ := od.least (d := A₁) ⟨j,m,_,_,_,q,y ▸ l⟩
  refine ⟨i,u,a,b,c,w,v,?_⟩
  intro r z s t' e' h
  rcases comparable (d₀.ordinal.sub h.1) (d₀.ordinal.sub il) with g|g
  · exact g
  by_cases a : I = s
  · exact fun _ m => a.symm ▸ m
  exact (k _ z ⟨_,_,_,h,ord_cut (d₀.ordinal.sub il) (d₀.ordinal.sub h.1) g a⟩).elim

include d₀ hi lbl in
theorem limit_early (lim : Limit i) (k : Early L V T E i I) (ji : j ∈ i)
    (u : Labels L V T E j a b c) : c ∈ I := by
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi lbl
  have od := rn.1.1.sub dn
  obtain ⟨s,m,l⟩ := lim.2 j ji
  obtain ⟨_,_,_,p⟩ := d₀.labels (od.1 _ hi _ m)
  exact k _ m _ _ _ p (spaced d₀ (od.1 _ hi _ m) p (od.1 _ hi _ ji) u l).2.2
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
