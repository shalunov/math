import IU1772ShadeCompare
import IU1772ShadeSwap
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
theorem legal_column (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₁ : p₁ ∈ C₁) (m₂ : L₂ ∈ C₁) (m₃ : L₃ ∈ C₁)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (l₂ : pair p p₂ ∈ P.orderCode) (l₃ : pair p p₃ ∈ P.orderCode)
    (low : Under p₁ Z) (pa : Past H S Z a₂ b₂ a₃ b₃ a b f) (zt : Z ∈ t)
    (ot : OrdinalSet t) 
    (live : p₁ ∈ Cs) (pad : touch f t ⊆ a) (rs : Resolved d i se H Z p₁)
    (N₁ : Code P)
    (eq : Wj = pull M (prod t t) Cⱼ (lifted W P Q₀ n t (heights P B ht N₁)))
    (new : nj ∈ Cⱼ) (le : pair nj pj ∈ Oⱼ) :
    Admitted d (se ji) K new₀ (f ∪ column H Z) := by
  have old := restrict_stage d se jm (oi.sub ji) (oi.1 _ ji) m₁
  have prev := ((stage_iff d im se).mp m₁).2.2.2 _ ji _ jk
  have go := Legal.lower (P := Qⱼ) (p := ⟨_,old⟩) (q := ⟨_,new⟩) le prev
  have bound (x w) (v : pair j (pair x w) ∈ f) : w ∈ Z := by
    have h := field_pair.mp (field_pair.mp ((field_pair.mp low).2 _ v))
    exact h
  refine merge_legal W ht go bound lay.unique ?_ ?_ ?_
  · intro x xt u
    rcases mem_union.mp (lay.origin _ _ _ xt u) with v|v
    · exact one_from W P hn ht hy d im B se oi ji jk N₁ eq m₂ l₂ new xt zt v
    exact one_from W P hn ht hy d im B se oi ji jk N₁ eq m₃ l₃ new xt zt v
  · intro x xt _
    have loop : Hit Cⱼ Oⱼ Gⱼ (pair x x) nj :=
      ⟨_,new,(Qⱼ).refl ⟨_,new⟩,(guest_bit W ht xt xt new).mpr (.inl rfl)⟩
    have mk := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d new)).1).2
    have vz : Z ∈ insert Z a := mem_insert _ _
    exact (compare_edges W P hn ht hy d (se ji) new xt xt vz vz (iff_of_true rfl rfl) (.inl loop)
      (iff_of_true (((first_iff hy).mp mk).2.2.2.2.2.1 _ vz) loop)).1
  intro x xt u y yt w wt v
  exact compare_mark W P hn ht hy d im B g₀ se oi ji jk lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot
    live pad rs new le xt u yt wt v
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
