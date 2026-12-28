import IU1772BlocksLink
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


abbrev bits := num.{u} 2
def twins (U : ZFSet.{u}) := prod bits U
def doubled (U E : ZFSet.{u}) :=
  pairSep (fun p q => Field p fun i x => Field q fun j y => i ≠ j ∧ pair x y ∈ E)
    (twins U) (twins U)

theorem bit_cases (h : i ∈ bits) : i = num 0 ∨ i = num 1 := by
  rcases mem_insert_iff.mp h with k|k
  · exact .inr k
  rcases mem_insert_iff.mp k with u|u
  · exact .inl u
  exact (notMem_empty _ u).elim

theorem b0 : num.{u} 0 ∈ bits := mem_insert_iff.mpr (.inr (mem_insert_iff.mpr (.inl rfl)))
theorem b1 : num.{u} 1 ∈ bits := mem_insert_iff.mpr (.inl rfl)
theorem b01 : num.{u} 0 ≠ num 1 := by
  have h : num.{u} 0 ∈ num 1 := mem_insert_iff.mpr (.inl rfl)
  intro e
  exact notMem_empty _ (e.symm ▸ h)

theorem other_bit (h : i ∈ bits) : ∃ j ∈ bits, i ≠ j := by
  rcases bit_cases h with rfl|rfl
  · exact ⟨_,b1,b01⟩
  exact ⟨_,b0,Ne.symm b01⟩

theorem bit_flip (hi : i ∈ bits) (hj : j ∈ bits) (e : i ≠ j) :
    i = num 0 ↔ j ≠ num 0 := by
  rcases bit_cases hi with rfl|rfl
  · exact iff_of_true rfl (Ne.symm e)
  rcases bit_cases hj with rfl|rfl
  · exact iff_of_false (Ne.symm b01) (fun n => n rfl)
  exact (e rfl).elim

theorem doubled_mem (W : Space N) (bm : bits ∈ N) (um : U ∈ N) (em : E ∈ N) :
    doubled U E ∈ N := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  have v := two em um
  have m := W.prod bm um
  exact relation W m m v _
    (fieldTest tr Slot.new.up (fun a i x => Field a.1 fun j y => i ≠ j ∧ pair x y ∈ E)
      (fieldTest tr Slot.new.up.up (fun a j y => a.2.1 ≠ j ∧ pair a.1 y ∈ E)
        ((Test.eq Slot.new.up.up.up Slot.new.up).not.and
          (Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up.up.up.up))))

theorem doubled_pair : pair (pair i x) (pair j y) ∈ doubled U E ↔
    (i ∈ bits ∧ x ∈ U) ∧ (j ∈ bits ∧ y ∈ U) ∧ i ≠ j ∧ pair x y ∈ E := by
  simp only [doubled,twins,rel_pair,pair_mem_prod,field_pair]

theorem twice (rev : ∀ x y, pair x y ∈ E → pair y x ∈ E) : Simple (twins U) (doubled U E) := by
  refine ⟨fun _ k => mem_prod.mp (rel_sub k),?_⟩
  intro x hx
  obtain ⟨i,_,a,_,rfl⟩ := mem_prod.mp hx
  refine ⟨fun e => (doubled_pair.mp e).2.2.1 rfl,?_⟩
  intro y hy
  obtain ⟨j,_,b,_,rfl⟩ := mem_prod.mp hy
  rw [doubled_pair,doubled_pair]
  exact ⟨fun ⟨v,w,k,p⟩ => ⟨w,v,Ne.symm k,rev _ _ p⟩,
    fun ⟨v,w,k,p⟩ => ⟨w,v,Ne.symm k,rev _ _ p⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end
