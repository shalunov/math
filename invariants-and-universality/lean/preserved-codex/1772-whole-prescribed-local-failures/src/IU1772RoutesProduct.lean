import IU1772RoutesExtend
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Meets (N O X D x y : ZFSet.{u}) :=
  ∃ i ∈ O, Relative.Walk N X D i x y

theorem meets_iff (W : Space N) (o : Digits O) (xm : X ∈ N) :
    Meets N O X D x y ↔ Joined (el X) (fun v w => pair v w ∈ D) x y := by
  constructor
  · rintro ⟨i,h,p⟩
    obtain ⟨k,rfl⟩ := (o.2 _).mp h
    clear h
    induction k generalizing y with
    | zero =>
      have e := zero_end p
      obtain ⟨_,_,_,_,_,fn,_,q,_⟩ := p
      rw [e]
      exact self (pair_mem_prod.mp (fn.1 q)).2
    | succ k ih =>
      have hy : y ∈ X := by
        obtain ⟨_,_,_,_,_,fn,_,q,_⟩ := p
        exact (pair_mem_prod.mp (fn.1 q)).2
      obtain ⟨z,hz,l,rfl|e⟩ := peel W xm p
      · exact ih l
      exact chain (ih l) (edge hz hy e)
  intro p
  refine p.2.2 (Meets N O X D x) ⟨_,o.mem 0,zero_walk W xm p.1⟩ ?_
  rintro i _ j hj ⟨a,b,h⟩ e
  obtain ⟨k,rfl⟩ := (o.2 _).mp b
  exact ⟨_,o.mem (k+1),follow W xm (o.1.sub (o.mem (k+1))) h (num_step k) hj (.inr e)⟩

theorem no_alternative (W : Space N) (om : O ∈ N) (o : Digits O) (xm : X ∈ N)
    (s : Simple X D) (a : Acyclic N X D) (sym : ∀ x y, pair x y ∈ R → pair y x ∈ R)
    (sub : R ⊆ D) (e : pair x y ∈ D) (p : Meets N O X R x y) : pair x y ∈ R := by
  exact bridge (leaves W om o xm a) s (R₁ := fun i j => pair i j ∈ R) sym
    (fun _ _ h => sub h) e ((meets_iff W o xm).mp p)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
