import IU1772CropRestrict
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
local notation "b₀" => pair p (pair (a ∩ Z) (links a b Z))
local notation "b₁" => cropped e t p a b f Z
variable (s : i ⊆ e) (o : OrdinalSet i) (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (s ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Wⱼ" => wire M (prod t t) Cⱼ R j
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pⱼ" => pair p₀ (trim j t f)
local notation "bⱼ" => pair b₀ (trim j t (strip e t f Z))
include jk o in
theorem ordered_pair (oz : OrdinalSet Z)
    (m : p₁ ∈ C₁) (h : Supported d im s p₁) (pa : touch f t ⊆ a)
    (m' : bⱼ ∈ Cⱼ)
    (x₀ : x ∈ t) (z₀ : z ∈ t) (u : pair j (image x z) ∈ strip e t f Z)
    (y₀ : y ∈ t) (w₀ : w ∈ t) (v : pair j (image y w) ∈ strip e t f Z) (wz : w ⊆ z) :
    Two M Cⱼ Oⱼ Gⱼ Hⱼ t bⱼ (image x z) (image y w) ∧
      Two M Cⱼ Oⱼ Gⱼ Hⱼ t bⱼ (image y w) (image x z) := by
  have ux := strip_sub u
  have vy := strip_sub v
  have zz := strip_target u
  have ww := strip_target v
  have za := pa (touches ux z₀)
  have wa := pa (touches vy w₀)
  have x₁ : image x z ∈ letters t := shapes.mpr (.inl ⟨_,x₀,_,z₀,rfl⟩)
  have y₁ : image y w ∈ letters t := shapes.mpr (.inl ⟨_,y₀,_,w₀,rfl⟩)
  have k := restrict_stage d s jm (o.sub ji) (o.1 _ ji) m
  obtain ⟨r,l,bound,sign,below⟩ := h _ _ rfl _ ji K jk x x₀ z z₀ ux y y₀ w w₀ vy wz
  have le := horizontal d im s jm (o.1 _ ji) m k l below
  have q' := m'
  rw [strip_restrict] at q'
  have le' := retain W P hn ht hy d jm k q' l le (under_mono (oz.1 _ zz) bound)
  change pair (pair b₀ (strip e t (trim j t f) Z)) r ∈ Oⱼ at le'
  rw [← strip_restrict] at le'
  obtain ⟨s₁,s₂,s₃⟩ := transfer_verdict (P := Qⱼ) (a := ⟨_,k⟩) (b := ⟨_,m'⟩)
    (r := ⟨_,l⟩) le le' sign
  have adm := ((stage_iff d im s).mp m).2.2.2 _ ji _ jk
  obtain ⟨eq,ag⟩ := (two_images W ht x₀ y₀ z₀ w₀).mp ((adm _ x₁ ux).2 _ y₁ vy)
  have e := sign_of_agree W P hn ht hy d jm k za wa ag s₁
  have z' := mem_inter.mpr ⟨za,zz⟩
  have w' := mem_inter.mpr ⟨wa,ww⟩
  exact compare_edges W P hn ht hy d (s ji) m' x₀ y₀ z' w' eq s₂
    ((links_at z' w').trans (e.trans s₃))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
