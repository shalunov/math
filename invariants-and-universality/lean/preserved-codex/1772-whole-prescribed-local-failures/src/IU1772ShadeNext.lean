import IU1772ShadeColumn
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

include oi in
theorem past_next (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₁ : p₁ ∈ C₁) (m₂ : L₂ ∈ C₁) (m₃ : L₃ ∈ C₁)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (l₂ : pair p p₂ ∈ P.orderCode) (l₃ : pair p p₃ ∈ P.orderCode)
    (low : Under p₁ Z) (pa : Past H S Z a₂ b₂ a₃ b₃ a b f) (zt : Z ∈ t)
    (ot : OrdinalSet t)  :
    Past H S (insert Z Z) a₂ b₂ a₃ b₃ (insert Z a) (plant Z b ink) (f ∪ column H Z) := by
  have fr : Z ∉ a := fun l => mem_irrefl _ (under_vertex low (vertex.mpr l))
  have ga := ((first_iff hy).mp (pair_mem_prod.mp
    (pair_mem_prod.mp (Prefix.bounded d m₁)).1).2).2.2.2.2
  have su : ink ⊆ a := fun _ l => (mem_sep.mp l).1
  refine ⟨?_,?_,faithful_next lay.left.2.2.1 ga fr su pa.2.2.1 ?_,
    faithful_next lay.right.2.2.1 ga fr su pa.2.2.2 ?_⟩
  · intro x xs xk
    rcases mem_insert_iff.mp xk with e|k
    · exact mem_insert_iff.mpr (.inl e)
    exact mem_insert_of_mem _ (pa.1 _ xs k)
  · intro j x w k v
    rcases mem_insert_iff.mp v with e|l
    · exact mem_union.mpr (.inr (column_at.mpr ⟨k,e.symm⟩))
    exact mem_union.mpr (.inl (pa.2.1 _ _ _ k l))
  · intro u w h k
    exact mem_sep.trans ((and_iff_right (pa.1 _ (lay.first h) k)).trans
      (fixed_left W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot u h))
  intro u w h k
  exact mem_sep.trans ((and_iff_right (pa.1 _ (lay.second h) k)).trans
    (fixed_right W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot u h))

theorem plant_base (hd : D ∈ M) (dn : D ∈ n) (id : l ∈ D)
    (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₁ : p₁ ∈ C₁) (low : Under p₁ Z) (zt : Z ∈ t) :
    new₀ ∈ C₀ ∧ pair new₀ p₀ ∈ O₀ := by
  have fr : Z ∉ a := fun l => mem_irrefl _ (under_vertex low (vertex.mpr l))
  obtain ⟨pm,bm⟩ := pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m₁)).1
  obtain ⟨v,l⟩ := plant_first W hd dn id hn d.reg ht hy bm
    (ink_mem W P hn ht hy d im B g₀ lay m₁ zt) (fun _ h => (mem_sep.mp h).1) zt fr
  exact ⟨pair_mem_prod.mpr ⟨pm,v⟩,(together_le W P Q₀ pm v pm bm).mpr ⟨P.refl ⟨_,pm⟩,l⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
