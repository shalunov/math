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

theorem past_below (m : p₁ ∈ C₁) (k : L₂ ∈ C₁)
    (l : pair p p₂ ∈ P.orderCode)
    (pr : Faithful t a₂ b₂ a b) (old : Old H t f) (s : f₂ ⊆ H) :
    pair p₁ L₂ ∈ O₁ := by
  obtain ⟨pm,ab⟩ := pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m)).1
  obtain ⟨c,v⟩ := pair_mem_prod.mp (Prefix.bounded d k)
  obtain ⟨qm,kb⟩ := pair_mem_prod.mp c
  obtain ⟨_,am,_,bm,_⟩ := (first_iff hy).mp ab
  obtain ⟨sub,vm,_,gm,_⟩ := (first_iff hy).mp kb
  refine (stage_order d m k).mpr ⟨(together_le W P Q₀ pm ab qm kb).mpr ⟨l,
    rel_pair.mpr ⟨ab,kb,(cmp_iff am bm vm gm).mpr
      ⟨fun _ h => pr.1 _ h (sub h),fun _ h _ k => pr.2 _ h (sub h) _ k (sub k)⟩⟩⟩,?_⟩
  intro u h
  obtain ⟨j,_,v,l',rfl⟩ := mem_prod.mp ((short_iff.mp v).1 h)
  obtain ⟨x,_,z,zt,rfl⟩ := mem_prod.mp l'
  exact old _ _ _ (s h) zt

theorem finish_pair (lay : Layout M Cs n t i a₂ b₂ f₂ a₃ b₃ f₃ S H)
    (m₂ : L₂ ∈ Cs) (m₃ : L₃ ∈ Cs)
    (l₂ : pair q p₂ ∈ P.orderCode) (l₃ : pair q p₃ ∈ P.orderCode)
    (ot : OrdinalSet t) (shape : Shaped Cs) (k : startAt q ∈ Cs)
    (r : (S₁).Conditions) (l : pair r.val (startAt q) ∈ Os)
    (hist : hs t r) : pair r.val L₂ ∈ Os ∧ pair r.val L₃ ∈ Os := by
  obtain ⟨rv,rm⟩ := r
  obtain ⟨p,a,b,f,rfl⟩ := shape _ rm
  have pq := lower_start W P hn ht hy d im B g₀ rm k l
  have m₁ := ((is_live W P Q₀ d im B g₀ _).mp rm).1
  have u := ((is_live W P Q₀ d im B g₀ _).mp m₂).1
  have v := ((is_live W P Q₀ d im B g₀ _).mp m₃).1
  have pm := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d m₁)).1).1
  have qm := (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d
    ((is_live W P Q₀ d im B g₀ _).mp k).1)).1).1
  have link (s) (sm : s ∈ P.carrier) (a : pair q s ∈ P.orderCode) : pair p s ∈ P.orderCode :=
    P.trans (p := ⟨p,pm⟩) (q := ⟨q,qm⟩) (r := ⟨s,sm⟩) pq a
  obtain ⟨_,old,p₂,p₃⟩ := past_of_history W P hn ht hy d im B g₀ ot lay rm hist
  exact ⟨(slice_le W P Q₀ d im B g₀ rm m₂).mpr (past_below W P hn ht hy d im m₁ u
    (link _ (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d u)).1).1 l₂) p₂ old lay.include₁),
    (slice_le W P Q₀ d im B g₀ rm m₃).mpr (past_below W P hn ht hy d im m₁ v
    (link _ (pair_mem_prod.mp (pair_mem_prod.mp (Prefix.bounded d v)).1).1 l₃) p₃ old lay.include₂)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
