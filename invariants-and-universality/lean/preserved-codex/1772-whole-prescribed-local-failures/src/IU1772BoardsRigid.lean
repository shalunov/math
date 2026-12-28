import IU1772ObservationsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Rigid (t f : ZFSet.{u}) :=
  (∀ j x y z, pair j (pair x z) ∈ f → pair j (pair y z) ∈ f → x = y) ∧
  ∀ j x z w, x ∈ t → pair j (image x z) ∈ f → pair j (image x w) ∈ f → z = w

def Panel (M C n t I a b f : ZFSet.{u}) :=
  a ∈ Short M n t ∧ b ∈ M ∧ Graph a b ∧ f ∈ Short M n (entries I t) ∧
    Carries C f ∧ Rigid t f ∧ Clean C t a f

theorem rigid {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ)
    (im : I ∈ M) (s : I ⊆ e) (m : pair p f ∈ (Prefix.stage d im).carrier) :
    Rigid t f := by
  obtain ⟨_,_,sub,l⟩ := (stage_iff d im s).mp m
  have W := d.space
  have ht := d.tm
  constructor
  · intro j x y z h k
    obtain ⟨ji,a⟩ := pair_mem_prod.mp (sub h)
    have b := (pair_mem_prod.mp (sub k)).2
    obtain ⟨u,zt⟩ := pair_mem_prod.mp a
    have v := (pair_mem_prod.mp b).1
    obtain ⟨K,w,_⟩ := d.schedule.1.2 _ (s ji)
    have two' := (l j ji K w _ a h).2 _ b k
    rcases mem_insert_iff.mp u with rfl|r <;> rcases mem_insert_iff.mp v with rfl|q
    · rfl
    · exact ((mixed_iff W ht q zt zt).2.mp two' rfl).elim
    · exact ((mixed_iff W ht r zt zt).1.mp two' rfl).elim
    exact ((two_images W ht r q zt zt).mp two').1.mpr rfl
  intro j x z w xt h k
  obtain ⟨ji,a⟩ := pair_mem_prod.mp (sub h)
  have b := (pair_mem_prod.mp (sub k)).2
  obtain ⟨K,u,_⟩ := d.schedule.1.2 _ (s ji)
  have two' := (l j ji K u _ a h).2 _ b k
  exact ((two_images W ht xt xt (pair_mem_prod.mp a).2 (pair_mem_prod.mp b).2).mp two').1.mp rfl

theorem clean_pair (k : Marked C O R t (pair (pair p (pair a b)) f)) : Clean C t a f := by
  obtain ⟨_,q,v,c,g,eq,l⟩ := k
  obtain ⟨u,rfl⟩ := pair_inj.mp eq
  obtain ⟨_,r⟩ := pair_inj.mp u
  obtain ⟨rfl,_⟩ := pair_inj.mp r
  exact l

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


theorem panel (m : p₁ ∈ Cs) (l : Marked Cs Os Rs t p₁) (s : i ⊆ e) :
    Panel M Cs n t i a b f := by
  have v := ((is_live W P Q₀ d im B g₀ _).mp m).1
  obtain ⟨u,k,r,_⟩ := (stage_iff d im s).mp v
  obtain ⟨at',am,sa,bm,g⟩ := (first_iff hy).mp (pair_mem_prod.mp u).2
  exact ⟨short_iff.mpr ⟨at',am,sa⟩,bm,g,short_iff.mpr ⟨r,(short_iff.mp k).2⟩,
    fun _ h => ⟨_,m,mark.mpr h⟩,rigid d im s v,clean_pair l⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
end
