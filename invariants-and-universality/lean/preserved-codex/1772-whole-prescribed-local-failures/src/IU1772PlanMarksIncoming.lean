import IU1772PlanMarksGrants
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Allocation (M N C n t I T : ZFSet.{u}) :=
  ∀ j ∈ I, ∃ H ∈ N, (∃ U, IsFunc t U H) ∧ Successors N t H ∧
    ∀ x ∈ t, ∀ z ∈ t, Grant C j x z → Wires.Actual M N n t H x z ∧ pair j z ∈ T

def Carries (C f : ZFSet.{u}) := ∀ u ∈ f, ∃ p ∈ C, Mark p u


theorem prior_small (W : Space M) (V : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (h : Hyp M D L) (idx : Indexed M n) (reg : Regular M n) (it : Indexed M t)
    (ot : OrdinalSet t) (hn : Indexed N n) (cm : C ∈ N)
    (a : Allocation M N C n t I T)
    (fm : f ∈ M) (sm : SmallIn M n f) (s : f ⊆ entries I t) (u : Carries C f) :
    collect t f (incoming C t f) ∈ M ∧ SmallIn M n (collect t f (incoming C t f)) := by
  have rm := incoming_mem V cm (sub it.1) (sub fm)
  refine collect_small W V sub ns h idx reg it hn fm sm rm ?_
  intro r k
  have pm := payload_mem' V (sub it.1) rm (V.down (sub fm) k)
  obtain ⟨j,l,b,m,rfl⟩ := mem_prod.mp (s k)
  obtain ⟨x,_,z,zt,rfl⟩ := mem_prod.mp m
  have pred (y) (p : y ∈ payload t (incoming C t f) (pair j (image x z))) :=
    prior_iff.mp (rel_pair.mp (payload_iff.mp p).2).2.2
  by_cases hx : x ∈ t
  · obtain ⟨H,hm,⟨U,fn⟩,succ,grant⟩ := a _ l
    have g : Grant C j x z := u _ k
    refine earlier_small W V sub hn idx.1 reg.1.1 it.1 ot hm fn succ hx zt (grant _ hx _ zt g).1 pm ?_
    intro y p
    have q := pred _ p
    exact ⟨q.2.1,(grant x hx y (payload_iff.mp p).1 q.2.2).1⟩
  have eq : payload t (incoming C t f) (pair j (image x z)) = ∅ := by
    exact (eq_empty _).mpr (fun y v => hx (pred y v).1)
  change SmallIn N n (payload t (incoming C t f) (pair j (image x z)))
  rw [eq]
  obtain ⟨j,nj,_⟩ := sm
  exact SmallIn.empty (empty_mem V hn.1) (reg.1.1.sub nj) nj
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
