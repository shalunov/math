import IU1772HistoriesFinite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem exception_free (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (h : ArithmeticPart N D V) (j : JumpRow N D L V T) (avoid : ¬ RangeAt D T r)
    (sv : IsFunc D L V) (a) (ar : a ∈ r) (ia : Infinite N a) :
    ∃ s ∈ N, s ⊆ r ∧ PowerSize N a s := by
  obtain ⟨s,sm,ns,hit,away⟩ := h a (W.down rm ar) ia
  have bound := next_below ir.1 ns ar
  by_cases k : RangeAt D V a
  · obtain ⟨e,em,ne,v⟩ := hit k
    obtain ⟨i,hi,mu⟩ := k
    obtain ⟨t,p,_⟩ := j.2.1.2 _ hi
    have z := (j.2.2 _ hi _ (pair_mem_prod.mp (sv.1 mu)).2 mu _ (pair_mem_prod.mp (j.2.1.1 p)).2).mp p
    obtain rfl := next_unique z ns
    have l := ord_cut ns.2.1.1 ir.1.1 bound (fun g => avoid ⟨i,hi,g ▸ p⟩)
    exact ⟨e,em,next_below ir.1 ne l,v⟩
  exact ⟨s,sm,bound,away k⟩

theorem narrow (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (sq : Below N (prod r r) r) (o : Digits O)
    (h : ∀ a ∈ r, Infinite N a → ∃ s ∈ N, s ⊆ r ∧ PowerSize N a s) : Narrow N r := by
  intro i l X p
  have im := W.down rm l
  obtain ⟨a,ar,ac,g,gm,gi,_⟩ := cardinalize W rm ir im
    ⟨i,l,identity_below W im (fun _ h => h)⟩
  have am := W.down rm ar
  obtain ⟨Y,y⟩ := W.power am
  have b := power_inj W im am p y ⟨_,gm,gi⟩
  refine compose_injections W p.1 y.1 rm b ?_
  by_cases f : FiniteOrdinal a
  · obtain ⟨t,rfl⟩ := finite_digit f
    exact finite_width W rm ir sq o t y
  obtain ⟨s,sm,k,Z,zm,read,u,um,uj,_⟩ := h _ ar ⟨ac,f⟩
  have eql : Y = Z := by
    apply ZFSet.ext
    intro x
    exact ⟨fun l => (read _ (W.down y.1 l)).mpr (fun _ h => ((y.2 _).mp l).2 h),
      fun l => (y.2 _).mpr ⟨W.down zm l,fun _ h => (read _ (W.down zm l)).mp l _ h⟩⟩
  subst Z
  exact compose_injections W y.1 sm rm ⟨_,um,uj⟩ (identity_below W sm k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end
