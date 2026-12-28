import IU1772RootingParents
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


variable {P : ZFSet.{u}}
def Adj (D P x y : ZFSet.{u}) :=
  pair x y ∈ D ∧ (pair x y ∈ P ∨ pair y x ∈ P)

theorem adj_sym (d : Parents N r O D F P) (h : Adj D P x y) : Adj D P y x := by
  obtain ⟨u,v⟩ := pair_mem_prod.mp (mem_prod.mpr (d.simple.1 _ h.1))
  exact ⟨((d.simple.2 _ u).2 _ v).mp h.1,h.2.symm⟩

theorem to_root (d : Parents N r O D F P) (zr : z ∈ r) (b : BaseAt N O r D x z)
    {n : Nat} (e : pair x (num n) ∈ F) : Joined (el r) (Adj D P) x z := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,yr,j,w,_⟩ := d.rank _ _ e
    have eq := (zero_end w).symm.trans (base_unique d.toLimitBase yr zr j b)
    rw [eq]
    exact Routes.self zr
  | succ n ih =>
    have xr := (pair_mem_prod.mp (d.fn.1 e)).1
    obtain ⟨y,k,_⟩ := d.pf.2 x xr
    have yr := (pair_mem_prod.mp (d.pf.1 k)).2
    obtain ⟨xy,f⟩ := back_step d e k
    exact chain (Routes.edge xr yr ⟨xy,.inl k⟩)
      (ih (shift_base d.toLimitBase d.simple xy b) f)

theorem oriented (d : Parents N r O D F P) (e : pair x y ∈ D) :
    pair x y ∈ P ∨ pair y x ∈ P := by
  have s := d.simple
  obtain ⟨xr,yr⟩ := pair_mem_prod.mp (mem_prod.mpr (s.1 _ e))
  obtain ⟨i,u,_⟩ := d.fn.2 _ xr
  obtain ⟨j,v,_⟩ := d.fn.2 _ yr
  obtain ⟨z,zr,b,_⟩ := d.rank _ _ u
  obtain ⟨m,rfl⟩ := (d.digits.2 _).mp (pair_mem_prod.mp (d.fn.1 u)).2
  obtain ⟨n,rfl⟩ := (d.digits.2 _).mp (pair_mem_prod.mp (d.fn.1 v)).2
  have a := to_root d zr b u
  have w := to_root d zr (shift_base d.toLimitBase s e b) v
  have sym : ∀ x y, Adj D P x y → Adj D P y x := fun _ _ => adj_sym d
  exact (bridge (leaves d.space d.om d.digits d.rm d.acyclic) s sym (fun _ _ h => h.1)
    e (chain a (reversed sym w))).2
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
end
