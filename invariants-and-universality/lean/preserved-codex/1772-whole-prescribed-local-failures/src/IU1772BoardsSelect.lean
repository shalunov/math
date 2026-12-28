import IU1772BoardsSides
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
def Selection (P : InternalForcing M) {G : Set P.Conditions}
    (Q : InternalForcing (extension P G)) (n t I : ZFSet.{u}) (r : ZFSet.{u} → Prop) :=
  ∀ F ∈ extension P G, IsFunc t Q.carrier F →
    ∃ i ∈ t, ∃ j ∈ t, i ∈ j ∧ ∃ p q x y : Q.Conditions, pair i p.val ∈ F ∧ pair j q.val ∈ F ∧
      Q.le x p ∧ Q.le y q ∧ r x.val ∧ r y.val ∧
      ∃ u v w : P.Conditions, w ∈ G ∧ P.le w u ∧ P.le w v ∧
        ∃ a b f c h g S H, x.val = pair (pair u.val (pair a b)) f ∧
          y.val = pair (pair v.val (pair c h)) g ∧ Layout M Q.carrier n t I a b f c h g S H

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


theorem lower_live (k : pair (pair p a) f ∈ Cs) :
    ∃ u ∈ G, u.val = p := by
  have l := field_pair.mp (field_pair.mp ((is_live W P Q₀ d im B g₀ _).mp k).2)
  rw [filterSet,mem_range] at l
  obtain ⟨y,rfl⟩ := l
  exact ⟨y.val,y.property,rfl⟩

theorem select_layout (h : Hyp M D L) (idx : Indexed M n) (ot : OrdinalSet t)
    (s : i ⊆ e) (scr : Screens M Cs n t i)
    (sel : Matches S₁ t (ZFSet.sep (Marked Cs Os Rs t) Cs))
    (sup : ∀ p ∈ ZFSet.sep (Marked Cs Os Rs t) Cs, Supported d im s p) :
    Selection P (G := G) S₁ n t i (Supported d im s) := by
  intro F fm fn
  obtain ⟨j,jt,k,kt,jk,p,q,x,y,l,r,pu,qv,xm,ym,
    u,a,b,f,v,c,w,g,m,n⟩ := sel F fm fn
  obtain ⟨eq,e⟩ := n
  refine ⟨j,jt,k,kt,jk,p,q,x,y,l,r,pu,qv,sup _ xm,sup _ ym,?_⟩
  rw [m] at xm
  rw [eq] at ym
  obtain ⟨xu,hx⟩ := mem_sep.mp xm
  obtain ⟨yu,hy'⟩ := mem_sep.mp ym
  obtain ⟨u',gu,rfl⟩ := lower_live W P hn ht hy d im B g₀ xu
  obtain ⟨v',gv,rfl⟩ := lower_live W P hn ht hy d im B g₀ yu
  obtain ⟨q',gq,l',r'⟩ := g₀.directed gu gv
  obtain ⟨S,H,h₀⟩ := layout W h idx d.reg ht ot im scr
    (panel W P hn ht hy d im B g₀ xu hx s) (panel W P hn ht hy d im B g₀ yu hy' s) e
  exact ⟨u',v',q',gq,l',r',a,b,f,c,w,g,S,H,m,eq,h₀⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
end
