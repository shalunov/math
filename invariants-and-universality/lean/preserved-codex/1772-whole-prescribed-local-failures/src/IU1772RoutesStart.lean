import IU1772RoutesBridge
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


theorem zero_unique (v : EmptySet x) : x = ∅ := by
  ext i
  exact iff_of_false (fun h => v ⟨_,h,rfl⟩) (notMem_empty i)

theorem prev_unique (p : Step i k) (q : Step j k) : i = j := by
  rcases p.2.2 j q.1 with a|a
  · rcases q.2.2 i p.1 with b|b
    · exact (mem_asymm a b).elim
    exact b
  exact a.symm

theorem zero_walk (W : Space N) (xm : X ∈ N) (hx : x ∈ X) :
    Relative.Walk N X D (num 0) x x := by
  have m := empty_mem W xm
  have hm := W.down xm hx
  have l : num.{u} 0 ∈ num 1 := (num_step 0).1
  have z (i : ZFSet.{u}) (h : i ∈ num 1) : i = ∅ :=
    (mem_insert_iff.mp h).resolve_right (notMem_empty _)
  refine ⟨_,insert_mem W m m,_,singleton_mem W (W.pairing m hm),num_step 0,
    ⟨?_,?_⟩,⟨_,l,fun ⟨_,h,_⟩ => (notMem_empty _ h),mem_singleton.mpr rfl⟩,
    mem_singleton.mpr rfl,?_⟩
  · intro p h
    rw [mem_singleton.mp h]
    exact pair_mem_prod.mpr ⟨l,hx⟩
  · intro i hi
    rw [z i hi]
    exact ⟨x,mem_singleton.mpr rfl,fun _ k => (pair_inj.mp (mem_singleton.mp k)).2⟩
  intro i _ j hj s
  exact (notMem_empty _ ((z j hj) ▸ s.1)).elim

theorem zero_end (h : Relative.Walk N X D ∅ x y) : x = y := by
  obtain ⟨j,_,f,_,s,fn,⟨w,_,v,e⟩,k,_⟩ := h
  exact (fn.2 _ s.1).unique (zero_unique v ▸ e) k

theorem append_func (fn : IsFunc i X f) (hx : x ∈ X) :
    IsFunc (insert i i) X (insert (pair i x) f) := by
  constructor
  · intro p k
    rcases mem_insert_iff.mp k with rfl|k
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,hx⟩
    obtain ⟨j,l,y,h,rfl⟩ := mem_prod.mp (fn.1 k)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ l,h⟩
  intro j k
  rcases mem_insert_iff.mp k with rfl|k
  · refine ⟨x,mem_insert _ _,?_⟩
    intro z u
    rcases mem_insert_iff.mp u with e|e
    · exact (pair_inj.mp e).2
    have p := (pair_mem_prod.mp (fn.1 e)).1
    exact (mem_asymm p p).elim
  obtain ⟨y,e,q⟩ := fn.2 _ k
  refine ⟨_,mem_insert_of_mem _ e,?_⟩
  intro z u
  rcases mem_insert_iff.mp u with a|a
  · have w : i ∈ i := (pair_inj.mp a).1 ▸ k
    exact (mem_asymm w w).elim
  exact q _ a
end MixedBV.Ground.Relative.Native.Signed.Fusion.Routes
end
