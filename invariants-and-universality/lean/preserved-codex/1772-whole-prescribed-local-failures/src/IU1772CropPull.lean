import IU1772CropEvent
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => Quotient.graph M C₁ (InternalForcing.carrier P)
variable (B : GroundZF M) {G : Set P.Conditions} (g₀ : Generic P G)
local notation "F₂" => graph_mem W (InternalForcing.carrier_mem Q₁) (InternalForcing.carrier_mem P)
local notation "S₁" => slice P Q₁ B F₂ g₀
local notation "Fg" => filterSet P G
local notation "A₀" => together W P Q
variable (ht : t ∈ M) (N₁ : Code P)
local notation "T₁" => heights P B ht N₁
local notation "R₁" => lifted W P Q n t T₁
local notation "U₁" => pull M (prod t t) C₁ R₁
local notation "W₁" => windows M (InternalForcing.carrier P) n t T₁

theorem base_strength (m : pair (pair p b) f ∈ C₁) (k : pair (pair q c) g ∈ C₁)
    (l : pair (pair (pair p b) f) (pair (pair q c) g) ∈ O₁) :
    pair p q ∈ P.orderCode := by
  obtain ⟨pm,bm⟩ := pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m)).1
  obtain ⟨qm,cm⟩ := pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d k)).1
  exact ((together_le W P Q pm bm qm cm).mp ((stage_order d m k).mp l).1).1

theorem split_stage (m : a ∈ C₁) :
    ∃ p ∈ P.carrier, ∃ b f, a = pair (pair p b) f := by
  obtain ⟨r,rm,f,_,rfl⟩ := mem_prod.mp (Prefix.bounded d m)
  obtain ⟨p,pm,b,_,rfl⟩ := mem_prod.mp rm
  exact ⟨p,pm,b,f,rfl⟩

theorem transfer_yes (s : i ⊆ e) (o : OrdinalSet i) (hx : x ∈ t) (hz : z ∈ t)
    (m : pair (pair p b) f ∈ C₁) (k : pair (pair p c) g ∈ C₁)
    (h : Yes C₁ O₁ U₁ (pair x z) (pair (pair p b) f)) :
    Yes C₁ O₁ U₁ (pair x z) (pair (pair p c) g) := by
  have pm := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m)).1).1
  intro a am l neg
  obtain ⟨r,rm,u,v,rfl⟩ := split_stage W P Q d im am
  have rp := base_strength W P Q d im am k l
  obtain ⟨n,nl⟩ := Quotient.swap W P Q d im s o pm rm rp m
  apply h _ n nl
  rintro a ha an ⟨y,hy,ay,ev⟩
  obtain ⟨t',tm,j,w,rfl⟩ := split_stage W P Q d im ha
  obtain ⟨q,qm,K,z',rfl⟩ := split_stage W P Q d im hy
  have tr := base_strength W P Q d im ha n an
  have tq := base_strength W P Q d im ha hy ay
  have v₁ := (at_prep W P Q d im B ht N₁ hx hz (p := ⟨q,qm⟩) hy).mp ev
  have v₂ := window_down W P B ht N₁ hx hz (p := ⟨q,qm⟩) (r := ⟨t',tm⟩) tq v₁
  obtain ⟨b',bl⟩ := Quotient.swap W P Q d im s o rm tm tr am
  exact neg _ b' bl ⟨_,b',(Q₁).refl ⟨_,b'⟩,
    (at_prep W P Q d im B ht N₁ hx hz (p := ⟨t',tm⟩) b').mpr v₂⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
