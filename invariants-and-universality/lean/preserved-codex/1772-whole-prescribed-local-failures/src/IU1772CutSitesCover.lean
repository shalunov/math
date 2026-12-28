import IU1772CutSitesPredense
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem under_mono (sub : x ⊆ y) (a : Under p x) : Under p y := by
  obtain ⟨b,f,rfl,⟨w,r,rfl,u,q,rfl,l⟩,k⟩ := a
  refine field_pair.mpr ⟨field_pair.mpr (field_pair.mpr (fun _ e => sub (l _ e))),?_⟩
  intro a m
  obtain ⟨v,b,rfl,g,h,rfl,e⟩ := k _ m
  exact field_pair.mpr (field_pair.mpr (sub e))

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

theorem covered (s : i ⊆ e) (o : OrdinalSet i)
    (rm : K ∈ M) (xm : x ∈ M) (ym : y ∈ M)
    (it : Indexed M t) (rt : Regular M t) (nt : n ∈ t)
    (ic : Indexed Np (S₁).carrier) (it' : Indexed Np t) (rt' : Regular Np t)
    (nx : Next Np n t) (cc : ChainCondition S₁ t) :
    ∃ c ∈ t, CoversAt C₁ O₁ K Fg x y c := by
  obtain ⟨A,am,b,f,q⟩ := predense W P hn ht hy d im B g₀ s o rm xm ym ic nx cc
  have U := generic_space B g₀
  have tr : Transitive Np := fun _ v _ m => U.down v m
  let Z := pairSep Under A t
  have v := two am it'.1
  have l : Z ∈ Np := relation U am it'.1 v _ (underTest tr Slot.new.up Slot.new)
  have u (a) (k : a ∈ A) : ∃ z ∈ t, pair a z ∈ Z := by
    have a₀ := ((is_live W P Q₀ d im B g₀ a).mp (f _ k).1).1
    obtain ⟨z,m,w⟩ := small_targets W P hn ht hy d im it rt nt ⟨a,a₀⟩
    exact ⟨z,m,rel_pair.mpr ⟨k,m,w⟩⟩
  obtain ⟨c,ct,w⟩ := choose_bound U it' rt' am ⟨n,nt,rt.1.1.sub nt,b⟩ l u
  refine ⟨c,ct,?_⟩
  intro a m e
  obtain ⟨r,k,p,h,d₁,d₂⟩ := q _ ((is_live W P Q₀ d im B g₀ a).mpr ⟨m,e⟩)
  obtain ⟨z,kz,r₁⟩ := w r k
  obtain ⟨y₁,y₂⟩ := (is_live W P Q₀ d im B g₀ r).mp (f _ k).1
  obtain ⟨u₁,u₂⟩ := (is_live W P Q₀ d im B g₀ p).mp h
  exact ⟨r,y₁,y₂,(f _ k).2,under_mono ((rt.1.1.sub ct).1 _ kz)
    (rel_pair.mp r₁).2.2,p,u₁,u₂,d₁,d₂⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
