import IU13BMountCurrentDual
import RelayGameJoinAbiNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
open IU13B1.Skipped IU13B.ModelBT IU13B2.Dyadic.InternalTree.Rise

def Live (V : ZFCModel.{0}) (Clock Γ S f : V.obj) :=
  ∃ y, real V y ∧ ∃ p u, Read V Clock p (V.app f y) y ∧ Every V Γ S p u

/-- Feed the first strategy its extra opening move inside the receiving model.
The two actual plays are coupled on all remaining bits. -/
theorem coupled (a : LeadCausal M f) (b : LeadCausal M g)
    {drop : M.obj} (d : Drop M drop) :
    ∃ x y, real M x ∧ real M y ∧ M.app g y = x ∧ M.app drop (M.app f x) = y := by
  obtain ⟨k,km,eq⟩ := internal_real_compose a.1 d.1
  have r : ReplyCausal M k := by
    refine ⟨km,?_⟩
    intro i iw x y xr yr agree
    rw [eq _ xr,eq _ yr,d.2 _ (a.1.2 _ xr).1 _ iw,d.2 _ (a.1.2 _ yr).1 _ iw]
    exact a.2 _ (M.laws.infinity.1.2 _ iw) _ _ xr yr agree
  obtain ⟨x,y,xr,yr,l,h⟩ := internal_strategies_meet b r
  exact ⟨x,y,xr,yr,l,(eq _ xr).symm.trans h⟩

theorem TwoTrees.meet (b : TwoTrees M Clock Γ π κ U W Z Y)
    (cover : ¬MissingBranch M π κ U W)
    (a : LeadCausal M f) (c : LeadCausal M g) :
    Live M Clock Γ Z f ∨ Live M Clock Γ Y g := by
  obtain ⟨d,m,drop⟩ := dropBit_exists M
  have dm : Drop M d := ⟨m,drop⟩
  obtain ⟨x,y,xr,yr,l,h⟩ := coupled a c dm
  by_cases p : GameTreeProjects M π κ U x y
  · have fr := (a.1.2 _ xr).1
    obtain ⟨s,r⟩ := interleave b.1 (M.app f x) x
    obtain ⟨u,w⟩ := (b.2.2.1 d dm).2.1 _ _ _ fr xr r (by change GameTreeProjects M π κ U x (M.app d (M.app f x)); rwa [h])
    exact .inl ⟨x,xr,s,u,r,w⟩
  have q : GameTreeProjects M π κ W x y :=
    Classical.byContradiction fun no => cover ⟨x,y,xr,yr,p,no⟩
  obtain ⟨s,r⟩ := interleave b.1 x y
  obtain ⟨u,w⟩ := b.2.2.2.2.1 _ _ _ xr yr r q
  exact .inr ⟨y,yr,s,u,by rwa [l],w⟩

theorem Dual.collapse (b : Dual M δ κ Clock Γ B Z Y)
    {G : Set M.obj} (g : Generic (levyOrder M δ) G) :
    let A := levyPresentation M δ
    let E := extension A g
    let e := checkInclusion A g
    ∀ f h, LeadCausal E f → LeadCausal E h →
      Live E (e.j Clock) (e.j Γ) (e.j Z) f ∨ Live E (e.j Clock) (e.j Γ) (e.j Y) h := by
  obtain ⟨π,U,W,_,_,_,inc,gap⟩ := b
  exact fun _ _ a c => (inc (checkInclusion (levyPresentation M δ) g)).meet (gap _ g).1 a c
end Current
end Arena
end IU13B1.Neeman
