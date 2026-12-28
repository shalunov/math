import IU1772ShadeGate
import IU1772ShadeExtend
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
theorem plant_column (hd : D ∈ M) (dn : D ∈ n) (id : l ∈ D)
    (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₁ : p₁ ∈ C₁) (m₂ : L₂ ∈ C₁) (m₃ : L₃ ∈ C₁)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (l₂ : pair p p₂ ∈ P.orderCode) (l₃ : pair p p₃ ∈ P.orderCode)
    (low : Under p₁ Z) (pa : Past H S Z a₂ b₂ a₃ b₃ a b f) (zt : Z ∈ t)
    (ot : OrdinalSet t) 
    (live : p₁ ∈ Cs) (pad : touch f t ⊆ a) (rs : Resolved d i se H Z p₁)
    (wires : ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
      let Q := Prefix.stage d (W.down d.em (se ji))
      ∃ N₁ : Code P, wire M (prod t t) Q.carrier R j =
        pull M (prod t t) Q.carrier (lifted W P Q₀ n t (heights P B ht N₁))) :
    new₁ ∈ Cs ∧ pair new₁ p₁ ∈ Os ∧ Under new₁ (insert Z Z) ∧
    Past H S (insert Z Z) a₂ b₂ a₃ b₃ (insert Z a) (plant Z b ink) (f ∪ column H Z) := by
  obtain ⟨u,k⟩ := plant_base W P hn ht hy d im B g₀ hd dn id lay m₁ low zt
  obtain ⟨sub,hm,sh⟩ := short_iff.mp lay.slots
  have cm := column_mem W hm (W.down ht zt)
  have c : column H Z ⊆ H := fun _ r => (mem_sep.mp r).1
  have sm := small_sub W hn sh cm c
  have v := short_iff.mpr ⟨show column H Z ⊆ entries i t from fun _ a => sub (c a),cm,sm⟩
  have step : new₁ ∈ C₁ ∧ pair new₁ p₁ ∈ O₁ := by
    apply extend_marks d im se oi m₁ u k v
    intro j ji K jk _ m l
    obtain ⟨N,eq⟩ := wires j ji K jk
    exact legal_column W P hn ht hy d im B g₀ se oi ji jk lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot
      live pad rs N eq m l
  have fg := field_pair.mp (field_pair.mp ((is_live W P Q₀ d im B g₀ _).mp live).2)
  have mv := (is_live W P Q₀ d im B g₀ _).mpr
    ⟨step.1,field_pair.mpr (field_pair.mpr fg)⟩
  refine ⟨mv,(slice_le W P Q₀ d im B g₀ mv live).mpr step.2,?_,
    past_next W P hn ht hy d im B g₀ se oi lay m₁ m₂ m₃ s₂ s₃ l₂ l₃ low pa zt ot⟩
  refine field_pair.mpr ⟨field_pair.mpr (field_pair.mpr ?_),?_⟩
  · intro z h
    rcases mem_insert_iff.mp h with rfl|v
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (under_vertex low (vertex.mpr v))
  intro x hx
  rcases mem_union.mp hx with y|y
  · obtain ⟨j,b,rfl,k,z,rfl,h⟩ := (field_pair.mp low).2 _ y
    exact field_pair.mpr (field_pair.mpr (mem_insert_of_mem _ h))
  obtain ⟨j,b,rfl,k,z,rfl,h⟩ := (mem_sep.mp y).2
  exact field_pair.mpr (field_pair.mpr (mem_insert_iff.mpr (.inl h.symm)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
