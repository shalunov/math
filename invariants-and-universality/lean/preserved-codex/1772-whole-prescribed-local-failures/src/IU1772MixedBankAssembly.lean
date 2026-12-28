import IU1772MixedBankDefault
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y)
variable (B : GroundZF M) (om : O ∈ M) (o : Digits O) (am : A ∈ M)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Loc" => Location (Data.space d₀) φ L V T E Res Allowed Ord₀ O A
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool

theorem realized (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (hi : i ∈ D) (out : i ∉ S) :
    ∃ P : InternalForcing M, P.carrier ⊆ Pool ∧
      pair i (pair P.carrier P.orderCode) ∈ F ∧
      (∀ q, pair i q ∈ F → q = pair P.carrier P.orderCode) ∧ Greatest P extendedPoint := by
  obtain ⟨n,t,e,l⟩ := d₀.labels hi
  have W := d₀.space
  have hn := W.down d₀.bound l.1
  have ht := W.down d₀.bound l.2.1
  obtain ⟨Y',hy⟩ := W.power (W.prod ht ht)
  obtain ⟨_,_,_,_,d,_,k,u⟩ := recover d₀ hi l hn ht hy om o out f
  exact ⟨Prefix.stage d d.em,fun _ h =>
    SiteFamily.enclosed d₀ hi l hn ht hy sr (bounded d (im := d.em) h),
    k,u,iteration_top d₀ hi l hn ht hy d⟩

theorem assembled (sm : S ∈ M) (sr : Pow M (prod L (prod L L)) Ξ)
    (fm : F ∈ M) (f : Fam F) :
    ∃ b : Bank M D V₁ Y₁ Z₁, Greatest b.forcing (initialGraph D V₁ S) := by
  have W := d₀.space
  have km : Pool ∈ M := W.prod (W.prod d₀.res (W.prod d₀.supports.1 d₀.incidences.1)) sr.1
  have r := fun i hi out => realized d₀ om o sr f (i := i) hi out
  have a : Assigned M D S Pool F := by
    intro i hi out
    obtain ⟨P,l,k,u,_⟩ := r i hi out
    exact ⟨P,l,k,u⟩
  have b := mixed d₀.bank km sm fm a
  refine ⟨b,initial_top b sm ?_⟩
  intro i hi
  by_cases si : i ∈ S
  · rw [initialValue,ite_eq_left si]
    obtain ⟨n,t,e,l⟩ := d₀.labels hi
    exact max_link (stopped d₀.bank km hi si) (prep_top d₀ hi l)
  rw [initialValue,ite_eq_right si]
  obtain ⟨P,l,k,u,m⟩ := r i hi si
  exact max_link (continued d₀.bank km hi si P l k u) m
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
