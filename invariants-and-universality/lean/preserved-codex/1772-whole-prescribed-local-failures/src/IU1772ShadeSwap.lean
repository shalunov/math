import IU1772ShadeMerge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits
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


variable {p₂ a₂ b₂ f₂ p₃ a₃ b₃ f₃ : ZFSet.{u}}
local notation "L₂" => pair (pair p₂ (pair a₂ b₂)) f₂
local notation "L₃" => pair (pair p₃ (pair a₃ b₃)) f₃
local notation "D₁" => raw M C₀ n t e
local notation "lit" => light M D₁ V t Γ B₀ O₁
local notation "paint" => color M D₁ V t Γ B₀ O₁ i Z b₂ b₃ H f p₁
local notation "ink" => ZFSet.sep paint a

local notation "new₀" => pair p (pair (insert Z a) (plant Z b ink))
local notation "new₁" => pair new₀ (f ∪ column H Z)
variable (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (se ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Hⱼ" => pull M (prod t t) Cⱼ H₀
local notation "pj" => pair p₀ (trim j t f)
local notation "Wj" => wire M (prod t t) Cⱼ R j
local notation "nj" => pair new₀ (trim j t (f ∪ column H Z))

include oi jk in
theorem one_from (N₁ : Code P)
    (eq : Wj = pull M (prod t t) Cⱼ (lifted W P Q₀ n t (heights P B ht N₁)))
    (k : pair (pair q v) g ∈ C₁) (l : pair p q ∈ P.orderCode)
    (new : pair (pair p u) h ∈ Cⱼ) (xt : x ∈ t) (zt : Z ∈ t)
    (m : pair j (image x Z) ∈ g) :
    One M Cⱼ Oⱼ Wj t (pair (pair p u) h) (image x Z) := by
  have k' := restrict_stage d se jm (oi.sub ji) (oi.1 _ ji) k
  have cp := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d k')).1).1
  have pm := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d new)).1).1
  obtain ⟨swap,le⟩ := Quotient.swap W P Q₀ d jm (d.ord.1 _ (se ji)) (oi.sub ji) cp pm l k'
  have old := (((stage_iff d im se).mp k).2.2.2 _ ji _ jk _
    (shapes.mpr (.inl ⟨_,xt,_,zt,rfl⟩)) m).1
  have yes := (image_iff W ht xt zt).mp
    (one_mono (P := Qⱼ) (r := ⟨_,k'⟩) (s := ⟨_,swap⟩) le old)
  apply (image_iff W ht xt zt).mpr
  refine ⟨yes.1,?_⟩
  have hh := yes.2
  rw [eq] at hh ⊢
  exact transfer_yes W P Q₀ d jm B ht N₁ (d.ord.1 _ (se ji)) (oi.sub ji) xt zt swap new hh

end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
