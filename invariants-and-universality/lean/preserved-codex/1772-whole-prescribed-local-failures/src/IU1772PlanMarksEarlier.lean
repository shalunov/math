import IU1772PlanMarksOffset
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
def Earlier (M N n t H x z y : ZFSet.{u}) :=
  y ∈ z ∧ Wires.Actual M N n t H x y

theorem trace_rise (ot : OrdinalSet t) (func : IsFunc t U H)
    (succ : Successors N t H) (gt : g ∈ t) (st : s ∈ t) (u : Step g s) (zt : z ∈ t)
    (v : TraceAt N t H s z) (ag : a ∈ g) (bt : b ∈ t) (w : Step a b)
    (yt : y ∈ t) (r : TraceAt N t H b y) : y ∈ z := by
  obtain ⟨h,m,k,_,z',l,c,p⟩ := succ _ gt _ st u
  have eq := unique_height ot l zt (fun _ _ k l => (func.2 _ st).unique k l)
    ⟨_,m,k,c⟩ v
  exact eq ▸ (c _ yt).mpr (p _ ag _ bt w _ yt r)

theorem strict_offset (ot : OrdinalSet t) (on' : OrdinalSet n)
    (func : IsFunc t U H) (succ : Successors N t H)
    (gt : g ∈ t) (st : s ∈ t) (u : Step g s) (kn : k ∈ n)
    (k₀ : AtOffset M n x g k) (zt : z ∈ t) (v : TraceAt N t H s z)
    (yt : y ∈ t) (e : Earlier M N n t H x z y) :
    ∃ l ∈ k, ∃ a ∈ t, pair a l ∈ offsets M n t x ∧
      ∃ b ∈ t, Step a b ∧ TraceAt N t H b y := by
  obtain ⟨yz,_,b,bt,⟨a,at',ab,l,ln,m⟩,r⟩ := e
  have ag : a ∈ g := by
    rcases ot.2.2 _ at' _ gt with w|w|w
    · exact w
    · subst a
      have eq := (step_one ab).trans (step_one u).symm
      subst b
      have h := unique_height ot yt zt (fun _ _ k l => (func.2 _ st).unique k l) r v
      exact (mem_irrefl z (h ▸ yz)).elim
    exact (mem_asymm yz (trace_rise ot func succ at' bt ab yt r w st u zt v)).elim
  have lk : l ∈ k := by
    rcases on'.2.2 _ ln _ kn with w|w|w
    · exact w
    · subst l
      exact (mem_irrefl a (order_inclusion ot gt at' k₀ m (fun _ q => q) ag)).elim
    exact (mem_irrefl a (order_inclusion ot gt at' k₀ m (on'.2.1 _ ln _ w) ag)).elim
  exact ⟨_,lk,_,at',rel_pair.mpr ⟨at',ln,m⟩,_,bt,ab,r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
