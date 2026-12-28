import IU1772PaddingList
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Miss (N : ZFSet.{u}) (kind : Kind) (r : ZFSet.{u}) :=
  ∀ I ∈ N, ∀ F ∈ N, Below N I r → Hosts N kind r I F →
    ∃ X ∈ N, ∃ D ∈ N, Guest N kind r X D ∧ ¬ Answered N kind I F X D

theorem count_all (d : LimitBase N r O) (sm : s ∈ N) (power : PowerSize N r s)
    (kind : Kind) : ∃ I ∈ N, ∃ F ∈ N, EqualSize N I s ∧ Covers N kind r I F := by
  obtain ⟨Y,py⟩ := d.space.power (d.space.prod d.rm d.rm)
  obtain ⟨F,fm,c⟩ := list_all d kind py
  exact ⟨_,py.1,_,fm,count_tables d.space d.rm d.square sm py power,c⟩

theorem maximum_iff (d : LimitBase N r O) (sm : s ∈ N) (rs : Next N r s)
    (power : PowerSize N r s) (kind : Kind) :
    Minimum N kind r s ↔ Miss N kind r := by
  constructor
  · intro m I im F fm b hosts
    by_contra! no
    have q := m.2 _ im _ fm ⟨hosts,fun X xm D dm => no X xm D dm⟩
    exact rs.2.1.2 _ rs.1 (compose_injections d.space sm im d.rm q b)
  intro fail
  refine ⟨count_all d sm power kind,?_⟩
  intro I im F fm c
  refine (split_size d.space (d.ac _ sm) rs (d.ac _ im)).resolve_right ?_
  intro b
  obtain ⟨X,xm,D,dm,q,n⟩ := fail I im F fm b c.1
  exact n (c.2 _ xm _ dm q)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
