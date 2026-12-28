import IU1772ShadeAgree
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

include oi in
theorem prescribed (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₁ : p₁ ∈ C₁) (m₂ : L₂ ∈ C₁) (m₃ : L₃ ∈ C₁)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (l₂ : pair p p₂ ∈ P.orderCode) (l₃ : pair p p₃ ∈ P.orderCode)
    (low : Under p₁ Z) (pa : Past H S Z a₂ b₂ a₃ b₃ a b f) (zt : Z ∈ t)
    (ot : OrdinalSet t) 
    (live : p₁ ∈ Cs)
    (j₀ : j ∈ i) (xt : x ∈ t) (yt : y ∈ t) (wt : w ∈ t)
    (u : pair j (image x Z) ∈ H) (v : pair j (image y w) ∈ f) :
    paint w ↔ lit j x y p₁ := by
  refine ⟨?_,fun h => .inr ⟨j,j₀,x,xt,y,yt,u,v,h⟩⟩
  rintro ((l|l)|⟨k,ki,x',xt',y',yt',u',v',h⟩)
  · obtain ⟨z₂,w₂⟩ := pair_mem_prod.mp (lay.left.2.2.1.1 l)
    exact (side_agree W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot j₀ xt yt wt u v z₂ w₂).mp l
  · obtain ⟨z₃,w₃⟩ := pair_mem_prod.mp (lay.right.2.2.1.1 l)
    exact (side_agree W P hn ht hy d im B g₀ se oi lay.flip m₁ m₃ m₂ s₃ s₂ l₃ l₂ low
    ⟨pa.1,pa.2.1,pa.2.2.2,pa.2.2.1⟩ zt ot j₀ xt yt wt u v z₃ w₃).mp l
  have rf := rigid d im se m₁
  by_cases eq : j = k
  · subst k
    have e₁ := lay.unique.1 _ _ _ _ u u'
    have e₂ := rf.1 _ _ _ _ v v'
    subst x' y'
    exact h
  have wz := field_pair.mp (field_pair.mp ((field_pair.mp low).2 _ v))
  have yes : paint w := .inr ⟨k,ki,x',xt',y',yt',u',v',h⟩
  rcases lay.overlap xt yt xt' yt' u v u' v' eq wt wz rf pa.2.1
    (fun _ l => ⟨_,live,mark.mpr l⟩) with ⟨z₂,w₂⟩|⟨z₃,w₃⟩
  · exact (side_agree W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot j₀ xt yt wt u v z₂ w₂).mp
      ((fixed_left W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot z₂ w₂).mp yes)
  exact (side_agree W P hn ht hy d im B g₀ se oi lay.flip m₁ m₃ m₂ s₃ s₂ l₃ l₂ low
    ⟨pa.1,pa.2.1,pa.2.2.2,pa.2.2.1⟩ zt ot j₀ xt yt wt u v z₃ w₃).mp
    ((fixed_right W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot z₃ w₃).mp yes)

theorem ink_mem (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m : p₁ ∈ C₁) (zt : Z ∈ t) : ink ∈ M := by
  have v := (pair_mem_prod.mp (Prefix.bounded d m))
  obtain ⟨_,am,_,_,_⟩ := (first_iff hy).mp (pair_mem_prod.mp v.1).2
  exact color_mem W (W.prod (A₀).carrier_mem (short_ground d)) d.power.1 ht d.code d.bm
    (Q₁).order_mem im (W.down ht zt) lay.left.2.1 lay.right.2.1 (short_iff.mp lay.slots).2.1
    (short_iff.mp v.2).2.1 (W.down (Q₁).carrier_mem m) am
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
