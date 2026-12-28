import IU1772PlantingEquations
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem total_at {j : Nat} (f : pair x (num j) ∈ F) : ∃ u, pair x u ∈ E := by
  have d := pl.host
  have p := pl.marks
  have W := d.space
  obtain ⟨xr,no⟩ := pair_mem_prod.mp (p.fn.1 f)
  obtain ⟨m,l⟩ := (p.kf.2 _ xr).exists
  obtain ⟨s,h⟩ := (pl.hf.2 _ xr).exists
  have mr := (pair_mem_prod.mp (p.kf.1 l)).2
  have ss := (pair_mem_prod.mp (pl.hf.1 h)).2
  have nm := W.down d.om no
  have mm := W.down d.rm mr
  have sm := W.down (states_fit d.toStock).1 ss
  induction j generalizing x m s with
  | zero =>
    exact ⟨_,(pl.read _ _).mpr ⟨xr,pool_iff.mpr ⟨⟨no,xr⟩,mr,ss⟩,
      .inl (rows_iff.mpr ⟨nm,W.down d.rm xr,mm,sm,f,l,h,rfl,rfl⟩)⟩⟩
  | succ j ih =>
    obtain ⟨y,b,_⟩ := p.pf.2 _ xr
    obtain ⟨a,g⟩ := back_step p.toParents f b
    have yr := (pair_mem_prod.mp (p.pf.1 b)).2
    obtain ⟨m',l',_⟩ := p.kf.2 _ yr
    obtain ⟨s',h',_⟩ := pl.hf.2 _ yr
    have mr' := (pair_mem_prod.mp (p.kf.1 l')).2
    have ss' := (pair_mem_prod.mp (pl.hf.1 h')).2
    obtain ⟨u,v⟩ := ih g yr (d.digits.mem _) m' l' s' h' mr' ss' (W.down d.om (d.digits.mem _))
      (W.down d.rm mr') (W.down (states_fit d.toStock).1 ss')
    obtain ⟨q,k,_⟩ := d.inj.1.2 _ (pair_mem_prod.mp (pl.sub v)).2
    have qr := (pair_mem_prod.mp (d.inj.1.1 k)).2
    have ne : x ≠ y := fun eq => (p.simple.2 _ xr).1 (eq.symm ▸ a)
    exact ⟨_,(pl.read _ _).mpr ⟨xr,pool_iff.mpr ⟨⟨no,qr⟩,mr,ss⟩,
      .inr ⟨_,_,v,rows_iff.mpr ⟨nm,W.down d.rm qr,mm,sm,f,l,h,ne,b,k⟩⟩⟩⟩

theorem root_key (e : pair x (pack ∅ q m s) ∈ E) : q = x := by
  obtain ⟨f,_,_,l⟩ := parts pl e
  rcases l with h|⟨_,_,_,ne,pr,_⟩
  · exact h.2
  exact (ne (back_zero pl.marks.toParents f pr)).elim

theorem pred_key {j : Nat} (e : pair x (pack (num (j+1)) q m s) ∈ E) :
    ∃ y v, pair y v ∈ E ∧ y ≠ x ∧ pair x y ∈ P ∧ pair v q ∈ I ∧ pair y (num j) ∈ F := by
  obtain ⟨f,_,_,l⟩ := parts pl e
  rcases l with h|⟨y,v,a,ne,pr,k⟩
  · exact (notMem_empty _ (h.1 ▸ (num_step j).1)).elim
  exact ⟨_,_,a,ne.symm,pr,k,(back_step pl.marks.toParents f pr).2⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
