import IU1772RectangleMarksGuard
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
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

include se oi in
theorem augment (h : Hyp M D L) (idx : Indexed M n) (scr : Screens M Cs n t i)
    (k : p₁ ∈ Cs) (u : p₁ ∈ Rs) :
    ∃ q ∈ Cs, pair q p₁ ∈ Os ∧ Marked Cs Os Rs t q := by
  obtain ⟨m,live⟩ := (is_live W P Q₀ d im B g₀ _).mp k
  obtain ⟨_,lf,sf,_⟩ := (stage_iff d im se).mp m
  obtain ⟨_,fm,sm⟩ := short_iff.mp lf
  have local' : f ∈ Short M n (entries i t) := short_iff.mpr ⟨sf,fm,sm⟩
  obtain ⟨A,am,sa,sub,safe,sep⟩ := scr _ local' (fun _ l => ⟨_,k,mark.mpr l⟩)
  have tm := touch_mem W fm ht
  have st := touch_small W idx d.reg.1.1 ht fm sm
  let c := A ∪ touch f t
  have cm := W.union am tm
  have sc := small_union W hn d.reg am tm sa st
  have ct : c ⊆ t := fun _ l => (mem_union.mp l).elim (fun u => sub u) (fun u => (mem_sep.mp u).1)
  have right : A ⊆ a ∪ c := fun _ l => mem_union.mpr (.inr (mem_union.mpr (.inl l)))
  have pad : touch f t ⊆ a ∪ c := fun _ l => mem_union.mpr (.inr (mem_union.mpr (.inr l)))
  obtain ⟨r,v,y⟩ := extend_graph W P hn ht hy d im se oi m cm ct sc
  have pp := field_pair.mp (field_pair.mp live)
  have q := (is_live W P Q₀ d im B g₀ _).mpr ⟨v,⟨_,_,rfl,_,_,rfl,pp⟩⟩
  have z := (slice_le W P Q₀ d im B g₀ q k).mpr y
  have cap := banner_extend (P := S₁) k q z (fresh_banner W P hn ht hy d im B g₀ k u)
    (fun _ l => .inl l)
  have s₁ : Safeguard Cs t (a ∪ c) f :=
    fun _ _ _ l x _ y v => right (safe _ _ _ l x _ y v)
  have s₂ : Separate Cs t (a ∪ c) f :=
    fun _ _ l x y _ v _ r _ w k m => right (sep _ _ l x y _ v _ r _ w k m)
  obtain ⟨l,x,y,m⟩ := guard W P hn ht hy d im B g₀ se oi h idx q cap pad s₁ s₂
  exact ⟨_,x,(S₁).trans (p := ⟨_,x⟩) (q := ⟨_,q⟩) (r := ⟨_,k⟩) y z,m⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
