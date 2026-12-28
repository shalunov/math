import IU1772ResolveBitsSolve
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
def Questions (C t H : ZFSet.{u}) :=
  ∀ j x z, x ∈ t → pair j (image x z) ∈ H → Grant C j x z

def Resolved {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ) (i : ZFSet.{u})
    (s : i ⊆ e) (H Z p : ZFSet.{u}) :=
  ∀ a f, p = pair a f → ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
    let Q := Prefix.stage d (d.space.down d.em (s ji))
    ∀ x ∈ t, pair j (image x Z) ∈ H → ∀ y ∈ t, ∀ w ∈ t, pair j (image y w) ∈ f →
      Verdict Q.carrier Q.orderCode (guest M t Q.carrier K) x y (pair a (trim j t f))

def Prepares {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ) (i : ZFSet.{u})
    (s : i ⊆ e) (Q : InternalForcing N) :=
  ∀ H ∈ Short M n (entries i t), Questions Q.carrier t H →
    ∀ Z ∈ t, ∀ p ∈ Q.carrier, Under p Z →
      ∃ q ∈ Q.carrier, pair q p ∈ Q.orderCode ∧ Under q Z ∧
        (∃ a f, q = pair a f ∧ ∃ r v b, a = pair r (pair v b) ∧ touch f t ⊆ v) ∧
        Resolved d i s H Z q

theorem questions (l : Layout M C n t I a b f v c g S H) : Questions C t H := by
  intro j x z xt k
  rcases mem_union.mp (l.origin _ _ _ xt k) with r|r
  · exact l.left.2.2.2.2.1 _ r
  exact l.right.2.2.2.2.1 _ r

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
include se oi in
theorem pad_below (idx : Indexed M n) (q : (L₀).Conditions)
    (all : ∀ x ∈ H, ∀ y, Mark q.val y → Decided Cl Ol T₃ (pair x y) q.val) :
    ∃ p a b f, pair (pair p (pair a b)) f ∈ Cl ∧ pair (pair (pair p (pair a b)) f) q.val ∈ Ol ∧ touch f t ⊆ a ∧
      ∀ x ∈ H, ∀ y ∈ f, Decided Cl Ol T₃ (pair x y) (pair (pair p (pair a b)) f) := by
  obtain ⟨m,u⟩ := (low_mem V₀ S₁ zm₀ _).mp q.property
  obtain ⟨k,l⟩ := (is_live W P Q₀ d im B g₀ _).mp m
  obtain ⟨a,ma,f,_,eq⟩ := mem_prod.mp (Prefix.bounded d k)
  obtain ⟨p,_,v,b,_,rfl⟩ := decompose W P hn ht hy ma
  rw [eq] at k l u
  obtain ⟨g,v',le⟩ := pad W P hn ht hy d im se oi idx k
  have pp := field_pair.mp (field_pair.mp l)
  have m' := (is_live W P Q₀ d im B g₀ _).mpr ⟨v',⟨_,_,rfl,_,_,rfl,pp⟩⟩
  have sub : touch f t ⊆ Z := by
    intro z h
    obtain ⟨_,x,r,w⟩ := mem_sep.mp h
    obtain ⟨j,y,rfl,c,z',rfl,rfl⟩ := w
    have z₁ := field_pair.mp (field_pair.mp ((field_pair.mp u).2 _ r))
    exact z₁
  have u' : Under (pair (pair p (pair (v ∪ touch f t) g)) f) Z := by
    have vp := field_pair.mp (field_pair.mp (field_pair.mp u).1)
    exact field_pair.mpr ⟨field_pair.mpr (field_pair.mpr
      (fun _ k => (mem_union.mp k).elim (fun h => vp _ h) (fun h => sub h))),(field_pair.mp u).2⟩
  let z : (L₀).Conditions := ⟨_,(low_mem V₀ S₁ zm₀ _).mpr ⟨m',u'⟩⟩
  have zq : (L₀).le z q := (low_le V₀ S₁ zm₀ z q).mpr
    ((slice_le W P Q₀ d im B g₀ m' m).mpr (by rw [eq]; exact le))
  refine ⟨p,_,g,f,z.property,zq,fun _ k => mem_union.mpr (.inr k),?_⟩
  intro x xh y yf
  exact decided_mono zq (all _ xh _ (by rw [eq]; exact mark.mpr yf))
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end
