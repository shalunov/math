import IU1772ResolveBitsPad
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards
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

local notation "T₃" => tickets M (raw M (InternalForcing.carrier A₀) n t e) V t
  (InternalForcing.orderCode A₀) B₀ Γ O₁ (entries e t) C₁
local notation "V₀" => generic_space B g₀
variable (zm : Z ∈ M)
local notation "zm₀" => ground_subset_extension P (ModelsGround.checkFragment P (GroundZF.basic B)) g₀ zm
local notation "L₀" => lowOrder V₀ S₁ zm₀
local notation "Cl" => InternalForcing.carrier L₀
local notation "Ol" => InternalForcing.orderCode L₀
variable (ji : j ∈ i) (jk : pair j K ∈ B₀)
local notation "jm" => Space.down W (Iteration.em d) (se ji)
local notation "Qⱼ" => Prefix.stage d jm
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "Mⱼ" => graph_mem W (InternalForcing.carrier_mem Qⱼ) (InternalForcing.carrier_mem P)
local notation "Sⱼ" => slice P Qⱼ B Mⱼ g₀
local notation "task" => pair (pair j (image x Z)) (pair j (image y w))

include oi jk in
theorem grant_read (N₁ : Code P)
    (eq : wire M (prod t t) Cⱼ R j =
      pull M (prod t t) Cⱼ (lifted W P Q₀ n t (heights P B ht N₁)))
    (xt : x ∈ t) (zt : z ∈ t) (h : Grant Cs j x z) :
    Wires.Actual M Np n t (N₁.get G) x z := by
  obtain ⟨p,pm,a,f,rfl,m⟩ := h
  obtain ⟨k,l⟩ := (is_live W P Q₀ d im B g₀ _).mp pm
  exact read_mark W P Q₀ d im B g₀ ht N₁ se oi ji jk eq k l xt zt m

include oi jk in
theorem at_grant (ot : OrdinalSet t) (N₁ : Code P)
    (eq : wire M (prod t t) Cⱼ R j =
      pull M (prod t t) Cⱼ (lifted W P Q₀ n t (heights P B ht N₁)))
    (dec : ∀ v ∈ t, ∀ Z ∈ t, TraceAt Np t (N₁.get G) v Z →
        ∀ x ∈ Z, ∀ y ∈ Z, ∀ a : (Sⱼ).Conditions, Under a.val Z →
          ∃ r, (Sⱼ).le r a ∧ Under r.val Z ∧ Verdict Cⱼ Oⱼ Gⱼ x y r.val)
    (xt : x ∈ t) (zt : Z ∈ t) (h : Grant Cs j x Z)
    (yt : y ∈ t) (wt : w ∈ t)
    (k : pair a f ∈ Cl) (u : pair j (image y w) ∈ f)
    (r : Decided Cl Ol T₃ task (pair a f)) :
    Verdict Cⱼ Oⱼ Gⱼ x y (pair a (trim j t f)) := by
  obtain ⟨xz,v,vt,_,tr⟩ := grant_read W P hn ht hy d im B g₀ se oi ji jk N₁ eq xt zt h
  obtain ⟨m,l⟩ := (low_mem V₀ S₁ zm₀ _).mp k
  have wz := field_pair.mp (field_pair.mp ((field_pair.mp l).2 _ u))
  have yw := (grant_read W P hn ht hy d im B g₀ se oi ji jk N₁ eq yt wt ⟨_,m,mark.mpr u⟩).1
  exact solve W P hn ht hy d im B g₀ se oi zm ji jk xt yt zt wt
    (dec _ vt _ zt tr x xz y (ot.2.1 _ zt _ wz _ yw)) k r
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end
