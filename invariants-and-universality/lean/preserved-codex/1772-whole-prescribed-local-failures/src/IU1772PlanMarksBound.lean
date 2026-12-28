import IU1772PlanMarksRead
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
theorem earlier_small (W : Space M) (V : Space N) (sub : M ⊆ N)
    (idx : Indexed N n) (nm : n ∈ M) (on' : OrdinalSet n) (tm : t ∈ M) (ot : OrdinalSet t)
    (hm : H ∈ N) (func : IsFunc t U H) (succ : Successors N t H)
    (xt : x ∈ t) (zt : z ∈ t) (mark : Wires.Actual M N n t H x z)
    (am : A ∈ N) (all : ∀ y ∈ A, Earlier M N n t H x z y) : SmallIn N n A := by
  obtain ⟨_,s,st,⟨g,gt,u,k,kn,p⟩,r⟩ := mark
  have km := sub (W.down nm kn)
  have fm := sub (offsets_mem W nm tm (W.down tm xt))
  have v := (two (sub tm) hm).cons fm
  let R := pairSep (AtTrace N t H (offsets M n t x)) A k
  have rm : R ∈ N := relation V am km v _ (atTraceTest V (parameter v 1).up.up
    (parameter v 2).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  have idx' := indexed_part V idx on' kn
  refine ⟨_,kn,on'.sub kn,thin_relation V am idx' rm ?_ ?_⟩
  · intro y m
    obtain ⟨l,b,c⟩ := strict_offset ot on' func succ gt st u kn p zt r (ot.1 _ zt _ (all y m).1)
      (all y m)
    exact ⟨l,b,rel_pair.mpr ⟨m,b,c⟩⟩
  intro y w l a b
  obtain ⟨yn,_,v⟩ := rel_pair.mp a
  obtain ⟨wn,_,u⟩ := rel_pair.mp b
  exact trace_unique ot func (ot.1 _ zt _ (all _ wn).1) (ot.1 _ zt _ (all _ yn).1) v u
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
