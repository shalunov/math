import IU1772RoutesJoin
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


variable {B B' Z' : Set ZFSet.{u}}
variable {R₁ R₂ : ZFSet.{u} → ZFSet.{u} → Prop}

theorem exit_edge (p : Joined B R₁ x y) (ne : x ≠ y) : ∃ z ∈ B, R₁ x z := by
  by_contra! no
  exact ne (p.2.2 (fun i => x = i) rfl (fun _ _ j h e k => (no j h (e.symm ▸ k)).elim))

theorem bridge (l : Leaves X D) (s : Simple X D) (rev : ∀ i j, R₁ i j → R₁ j i)
    (sub : ∀ i j, R₁ i j → pair i j ∈ D)
    (e : pair x y ∈ D) (p : Joined (el X) R₁ x y) : R₁ x y := by
  have ne : x ≠ y := fun k => (s.2 _ p.1).1 (k.symm ▸ e)
  have ey := ((s.2 _ p.1).2 _ p.2.1).mp e
  obtain ⟨B,h,m,u⟩ := finite_support p
  suffices q : B ⊆ el X → Joined B R₁ x y → R₁ x y from q m u
  refine finite_induction (P := fun B => B ⊆ el X → Joined B R₁ x y → R₁ x y) h ?_
  intro V fin ih vx a
  obtain ⟨z,hz,leaf⟩ := l V fin vx ⟨x,a.1⟩
  by_cases xx : x = z
  · subst z
    obtain ⟨i,hi,r⟩ := exit_edge a ne
    exact (leaf _ hi _ a.2.1 (sub _ _ r) e) ▸ r
  by_cases yy : y = z
  · subst z
    obtain ⟨i,hi,r⟩ := exit_edge (reversed rev a) (Ne.symm ne)
    exact rev y x ((leaf _ hi _ a.1 (sub _ _ r) ey) ▸ r)
  have vs : V \ {z} ⊂ V :=
    ⟨fun _ v => v.1,fun t => (t hz).2 (Set.mem_singleton z)⟩
  exact ih _ vs (fun _ k => vx k.1)
    (erase a xx yy rev (fun i hi j hj b c => leaf i hi j hj (sub _ _ b) (sub _ _ c)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
