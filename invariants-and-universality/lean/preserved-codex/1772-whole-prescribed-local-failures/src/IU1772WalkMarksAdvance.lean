import IU1772WalkMarksHistory
import IU1772WalkMarksEntry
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

include oi in
theorem advance (hd : D ∈ M) (dn : D ∈ n) (id : l ∈ D)
    (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₂ : L₂ ∈ C₁) (m₃ : L₃ ∈ C₁)
    (s₂ : Supported d im se L₂) (s₃ : Supported d im se L₃)
    (l₂ : pair q p₂ ∈ P.orderCode) (l₃ : pair q p₃ ∈ P.orderCode)
    (ot : OrdinalSet t) (wires : ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
      let Q := Prefix.stage d (W.down d.em (se ji))
      ∃ N₁ : Code P, wire M (prod t t) Q.carrier R j =
        pull M (prod t t) Q.carrier (lifted W P Q₀ n t (heights P B ht N₁)))
    (prep : Prepares d i se S₁) (k : startAt q ∈ Cs) (zs : Z ∈ S)
    (r : (S₁).Conditions) (le : pair r.val (startAt q) ∈ Os) (low : Under r.val Z)
    (hist : hs Z r) :
    ∃ v, (S₁).le v r ∧ st (insert Z Z) a₂ b₂ a₃ b₃ v.val := by
  have zt := (short_iff.mp lay.points).1 zs
  obtain ⟨y,ym,lr,u,⟨c,f,rfl,p,a,b,rfl,pad⟩,rs⟩ :=
    prep H lay.slots (questions lay) Z zt _ r.property low
  let y : (S₁).Conditions := ⟨_,ym⟩
  have lx : (S₁).le y r := lr
  have lq : (S₁).le y ⟨_,k⟩ := (S₁).trans lx le
  have pq := lower_start W P hn ht hy d im B g₀ ym k lq
  have m₁ := ((is_live W P Q₀ d im B g₀ _).mp ym).1
  have pm := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m₁)).1).1
  have qm := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d
    ((is_live W P Q₀ d im B g₀ _).mp k).1)).1).1
  have m' := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m₂)).1).1
  have m'' := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m₃)).1).1
  have link (s) (sm : s ∈ P.carrier) (a : pair q s ∈ P.orderCode) : pair p s ∈ P.orderCode :=
    P.trans (p := ⟨p,pm⟩) (q := ⟨q,qm⟩) (r := ⟨s,sm⟩) pq a
  have hy' := history_lower W P hn ht hy d im B g₀ lx hist
  have pa := past_of_history W P hn ht hy d im B g₀ ot lay ym hy'
  obtain ⟨v,l',uz,pz⟩ := plant_column W P hn ht hy d im B g₀ se oi hd dn id lay m₁ m₂ m₃ s₂ s₃
    (link _ m' l₂) (link _ m'' l₃) u pa zt ot ym pad rs wires
  exact ⟨⟨_,v⟩,(S₁).trans l' lx,stand_iff.mpr ⟨uz,pz⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
