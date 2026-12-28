import IU1772RectangleMarksAugment
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
    (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "Q₀" => firstOrder W hn ht hy
local notation "Np" => extension P G
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "H₀" => host M t C₀
local notation "H₁" => pull M (prod t t) C₁ H₀
local notation "p₀" => pair p (pair a b)
local notation "p₁" => pair p₀ f
variable (se : i ⊆ e) (oi : OrdinalSet i)
local notation "Cs" => InternalForcing.carrier S₁
local notation "Os" => InternalForcing.orderCode S₁
local notation "Rs" => roster d im


theorem inherit_support (sup : ∀ q ∈ Cs, q ∈ Rs → Supported d im se q)
    (mp : pair a f ∈ Cs) (m : Banner Cs Os Rs t (pair a f)) :
    Supported d im se (pair a f) := by
  obtain ⟨q,mq,r,l,bn⟩ := banner_image m
  have v := ((is_live W P Q₀ d im B g₀ _).mp mq).1
  obtain ⟨b,_,g,_,rfl⟩ := mem_prod.mp (Prefix.bounded d v)
  intro a' f' e j ji K kk R x xt z zt k y yt w wt u le
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨r,rm,lu,dv,lo⟩ := sup _ mq r _ _ rfl j ji K kk x xt z zt (mark.mp (bn _ _ _ xt k))
    y yt w wt (mark.mp (bn _ _ _ yt u)) le
  have pm := ((is_live W P Q₀ d im B g₀ _).mp mp).1
  exact ⟨r,rm,lu,dv,(Q₁).trans (p := ⟨_,pm⟩) (q := ⟨_,v⟩) (r := ⟨_,(rel_pair.mp lo).2.1⟩)
    ((slice_le W P Q₀ d im B g₀ mp mq).mp l) lo⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
