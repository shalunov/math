import IU1772WalkMarksEarlier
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
variable (Q : InternalForcing N)
local notation "Q₁" => InternalForcing.carrier Q
local notation "O₁" => InternalForcing.orderCode Q
local notation "R₁" => Ribbon I Q₁ F H S v b w c
local notation "St" => Stand H S
local notation "StepR" => Through Q₁ O₁

theorem run (W : Space N) (hn : n ∈ N) (on' : OrdinalSet n) (ot : OrdinalSet t)
    (su : S ⊆ t) (hi : I ∈ n) (sf : Sorted I S F) (rm : R₁ ∈ N)
    (idx : Indexed N Q₁) (shape : Shaped Q₁) (cl : ExactClosed Q n)
    (p : Q.Conditions) (empty : ∀ a, Under p.val a)
    (step : ∀ Z ∈ S, ∀ q : Q.Conditions, Q.le q p → Under q.val Z →
      History Q H S v b w c Z q →
        ∃ r, Q.le r q ∧ Stand H S (insert Z Z) v b w c r.val) :
    ∃ q, Q.le q p ∧ History Q H S v b w c t q := by
  have oi := on'.sub hi
  have im := W.down hn hi
  have one (i) (k : i ∈ I) (f) (fm : f ∈ N) (g : Governed i Q₁ f (StepR p.val R₁)) :
      ∃ r ∈ Q₁, StepR p.val R₁ i f r := by
    obtain ⟨Z,z,_⟩ := sf.1.2 _ k
    have zs := (pair_mem_prod.mp (sf.1.1 z)).2
    have cov (x) (xs : x ∈ S) (xz : x ∈ Z) : ∃ j ∈ i, pair j x ∈ F := by
      obtain ⟨j,l,h⟩ := sf.2.1 _ xs
      rcases oi.2.2 _ l _ k with m|m|m
      · exact ⟨_,m,h⟩
      · subst j
        exact (mem_irrefl _ ((sf.1.2 _ k).unique h z ▸ xz)).elim
      exact (mem_asymm xz (sf.2.2 _ l _ m _ _ z h)).elim
    obtain ⟨q,l,u,r,y⟩ := earlier Q oi (ot.sub (su zs)) sf (oi.1 _ k)
      (fun j m x h => sf.2.2 _ k j m x Z h z) cov p empty shape cl (on'.1 _ hi _ k) fm g
    obtain ⟨a,aq,st⟩ := step Z zs q l u r
    refine ⟨_,a.property,Q.trans aq l,rel_pair.mpr ⟨k,a.property,_,zs,z,st⟩,?_⟩
    intro j m x xm h
    exact Q.trans (r := ⟨x,xm⟩) aq (y j m x xm h)
  obtain ⟨f,fm,g⟩ := recursive W im oi idx (through_defined W im p.property rm) one
  obtain ⟨q,l,_,r,_⟩ := earlier Q oi ot sf (fun _ h => h)
    (fun _ _ _ h => su (pair_mem_prod.mp (sf.1.1 h)).2)
    (fun _ xs _ => sf.2.1 _ xs) p empty shape cl hi fm g
  exact ⟨q,l,r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
