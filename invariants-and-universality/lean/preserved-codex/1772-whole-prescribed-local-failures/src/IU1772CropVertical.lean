import IU1772CropPadded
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
def Vertical (M C A : ZFSet.{u}) (S : InternalForcing N) :=
  ∀ p : S.Conditions, ∃ q, S.le q p ∧
    ∀ Z ∈ M, OrdinalSet Z → ∃ r : S.Conditions, S.le q r ∧ Under r.val Z ∧
      ∀ b ∈ C, Under b Z → pair q.val b ∈ A → pair r.val b ∈ A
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
local notation "b₀" => pair p (pair (a ∩ Z) (links a b Z))
local notation "b₁" => cropped e t p a b f Z
variable (s : i ⊆ e) (o : OrdinalSet i)
include o in
theorem vertical (reps : ∀ j (je : j ∈ e), let Q := Prefix.stage d (W.down d.em je)
      ∃ N : Code P, wire M (prod t t) Q.carrier R j = pull M (prod t t) Q.carrier
        (lifted W P Q₀ n t (heights P B ht N)))
(idx : Indexed M n)
    (ds : DenseAt (S₁).carrier (S₁).orderCode (roster d im))
    (sup : ∀ p ∈ (S₁).carrier, p ∈ roster d im → Supported d im s p) :
    Vertical M C₁ O₁ S₁ := by
  intro q
  obtain ⟨p,a,b,f,k,l,pa,h⟩ := padded W P hn ht hy d im B g₀ s o idx ds sup q
  refine ⟨⟨_,k⟩,l,?_⟩
  intro Z zm oz
  obtain ⟨m,live⟩ := (is_live W P Q₀ d im B g₀ _).mp k
  obtain ⟨v,_,_,u,le,keep⟩ := crop_bound W P hn ht hy d im B s o reps zm oz m h pa
  have pp := field_pair.mp (field_pair.mp live)
  have vr := (is_live W P Q₀ d im B g₀ _).mpr ⟨v,⟨_,_,rfl,_,_,rfl,pp⟩⟩
  exact ⟨⟨_,vr⟩,(slice_le W P Q₀ d im B g₀ k vr).mpr le,u,keep⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
