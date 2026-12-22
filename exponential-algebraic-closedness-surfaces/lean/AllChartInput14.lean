module
public import CompletePlots14
public import SmoothPlots14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns Tame14 Capture14 Trace14 Product14 AffineCuts14
variable {p n r : ℕ} {b : Bool}

/-- Actual, definably uniform, jointly smooth almost everywhere in the
longitudinal coordinate, not an oracle giving smoothness for the chosen slots. -/
theorem genuine_smoothing (u : Scalar b) : Smoothing b p n :=
  fun hg hp m B hs hb => FibreJoint14.smooth_fibres u hg hp m B hs hb

/-- Unconditional for the semialgebraic language, this gives exact bounded
charts with a finite named catalogue over all parameter values. For the
principal-log language the sole remaining assumption is unary tameness. -/
theorem all_named_images [NeZero n] (un : Tameness b) (hp : 2≤p) (hr : 0<r) : NamedImages b p n r := by
  obtain ⟨q,eq⟩ : ∃q : ℕ, p=q+2 := ⟨p-2,by omega⟩
  subst p
  exact named_all un (fun k r _ _ => close_plots un.scalar (genuine_smoothing un.scalar) r) q r hr

theorem all_uniform_strong (un : Tameness b) (hp : 0<p) (r : ℕ) (A : Set (Set (Space n)))
    (hA : Family b A) (hd : ∀X∈A, DimLE p X) (hb : ∀X∈A, ∀z∈X, inBox z) :
    ∃K B, ∀X∈A, StrongCover p r K B X := by
  cases n with
  | zero =>
    refine ⟨1,0,fun X _ => ⟨fun _ _ => 0,fun _ j => j.elim0,fun z _ => ⟨0,fun _ => 1/2,?_,Subsingleton.elim _ _⟩⟩⟩
    exact fun _ => by norm_num
  | succ n =>
    by_cases h : 2≤p
    · exact named_strong (all_named_images un h (Nat.zero_lt_succ r)) A hA hd hb
    have e : p=1 := by omega
    subst p
    obtain ⟨B,Q⟩ := uniform_jets (n+1) (r:=r+1) (by omega)
    obtain ⟨K,H⟩ := Q un.scalar A hA hd hb
    exact ⟨K,B,fun X hx => strong_cover_higher (H X hx) (Nat.lt_succ_self r)⟩

theorem semialgebraic_all (hp : 0<p) (r : ℕ) (A : Set (Set (Space n))) (hA : Family false A)
    (hd : ∀X∈A, DimLE p X) (hb : ∀X∈A, ∀z∈X, inBox z) :
    ∃K B, ∀X∈A, StrongCover p r K B X := all_uniform_strong (b:=false) (by intro h;cases h) hp r A hA hd hb

theorem all_tame_charts (un : Local.Unary) (hp : 0<p) (r : ℕ) : StrongUnitCharts n p r :=
  fun A hA hd hb => all_uniform_strong (b:=true) (fun _ => un) hp r A hA hd hb
end EAC.ResultI.Count.HP.Uniform.Minor14

namespace EAC.ResultI.Count.HP.Path
/-- Exact equivalence to the *literal* parent input, not merely a sufficient
analytic hypothesis. No assertion of unary tameness of principal logs is hidden. -/
theorem chartInput_iff_unary : ChartInput ↔ Local.Unary := by
  constructor
  · intro h
    exact unary13 (h 3 1 (by decide) (by decide) 2 (by decide) (by decide))
  intro un k m _ _ p hp _
  exact (Uniform.Minor14.all_tame_charts un hp _).weak

theorem parent_unary (un : Local.Unary) : ¬Geo.Parent9 := parent12 (chartInput_iff_unary.mpr un)
theorem conditional_unary (un : Local.Unary) (components : RelativeComponents) (win : StrictGeometry) :
    Target := conditional_of_components (chartInput_iff_unary.mpr un) components win
end EAC.ResultI.Count.HP.Path
end
