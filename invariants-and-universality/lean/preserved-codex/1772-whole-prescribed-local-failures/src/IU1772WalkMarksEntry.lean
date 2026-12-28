import IU1772WalkMarksRun
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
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
local notation "startAt" => fun q => pair (pair q (pair ∅ ∅)) ∅
local notation "hs" => History S₁ H S a₂ b₂ a₃ b₃
local notation "st" => Stand H S

include se in
theorem empty_live (dn : D ∈ n) (o : OrdinalSet D) (q : P.Conditions) (qg : q ∈ G) :
    startAt q.val ∈ Cs ∧ ∀ Z, Under (startAt q.val) Z := by
  have m := empty_mem W hn
  have c : startAt q.val ∈ C₁ := by
    refine (stage_iff d im se).mpr ⟨pair_mem_prod.mpr ⟨q.property,first_empty hy m o dn⟩,
      short_iff.mpr ⟨fun _ h => (notMem_empty _ h).elim,m,SmallIn.empty m o dn⟩,
      fun _ h => (notMem_empty _ h).elim,?_⟩
    intro j ji K jk x _ h
    exact (notMem_empty _ h).elim
  exact ⟨(is_live W P Q₀ d im B g₀ _).mpr
    ⟨c,field_pair.mpr (field_pair.mpr ((mem_filterSet P G q).mpr qg))⟩,
    fun _ => field_pair.mpr ⟨field_pair.mpr (field_pair.mpr
      (fun _ h => (notMem_empty _ h).elim)),fun _ h => (notMem_empty _ h).elim⟩⟩

theorem lower_start (m : p₁ ∈ Cs) (k : startAt q ∈ Cs)
    (le : pair p₁ (startAt q) ∈ Os) : pair p q ∈ P.orderCode :=
  base_strength W P Q₀ d im ((is_live W P Q₀ d im B g₀ _).mp m).1
    ((is_live W P Q₀ d im B g₀ _).mp k).1 ((slice_le W P Q₀ d im B g₀ m k).mp le)

theorem history_lower {u r : (S₁).Conditions} (l : (S₁).le r u)
    (h : hs Z u) : hs Z r := by
  intro x xs xz
  obtain ⟨v,w,k⟩ := h x xs xz
  exact ⟨v,(S₁).trans l w,k⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
