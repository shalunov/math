import IU1772CropPull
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

theorem sign_of_agree (m : p₁ ∈ C₁) (hz : z ∈ a) (hw : w ∈ a)
    (a₁ : Agree C₁ O₁ F r H₁ (pair z w) p₁) (v : Decided C₁ O₁ F r p₁) :
    pair z w ∈ b ↔ Hit C₁ O₁ F r p₁ := by
  have cp := (pair_mem_prod.mp (Prefix.bounded d m)).1
  have refl := (Q₁).refl ⟨_,m⟩
  constructor
  · intro e
    obtain ⟨q,k⟩ := pair_mem_prod.mp cp
    obtain ⟨sub,l,_,bm,_⟩ := (first_iff hy).mp k
    have x := pair_mem_prod.mpr ⟨sub hz,sub hw⟩
    have ev := (host_bit W x cp (W.down P.carrier_mem q) l bm).mpr e
    have u : pair (pair z w) p₁ ∈ H₁ := rel_pair.mpr ⟨x,m,split_iff.mpr
      ⟨W.down (A₀).carrier_mem cp,W.down (short_ground d) (pair_mem_prod.mp (Prefix.bounded d m)).2,ev⟩⟩
    exact v.resolve_right (fun neg => a₁.2 _ m refl ⟨⟨_,m,refl,u⟩,neg⟩)
  intro hit
  by_contra neg
  exact a₁.1 _ m refl ⟨hit,negative_pull d m (host_negative W P hn ht hy cp hz hw neg)⟩

theorem transfer_verdict {P : InternalForcing M} {a b r : P.Conditions}
    (l : P.le a r) (k : P.le b r)
    (v : Verdict P.carrier P.orderCode F x y r.val) :
    Decided P.carrier P.orderCode F (pair x y) a.val ∧
    Decided P.carrier P.orderCode F (pair x y) b.val ∧
    (Hit P.carrier P.orderCode F (pair x y) a.val ↔
      Hit P.carrier P.orderCode F (pair x y) b.val) := by
  refine ⟨decided_mono l v,decided_mono k v,?_⟩
  rcases v with pos|neg
  · exact iff_of_true (hit_mono l pos) (hit_mono k pos)
  exact iff_of_false (neg _ a.property l) (neg _ b.property k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
