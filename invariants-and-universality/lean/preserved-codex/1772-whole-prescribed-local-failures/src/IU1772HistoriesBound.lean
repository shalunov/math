import IU1772HistoriesRows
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

theorem tree_bound (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (sq : Below N (prod r r) r) (py : Pow N r Y)
    (pr : Pow N (prod Y r) U) (idx : Indexed N U) (nr : Narrow N r) :
    Below N (Tree r Y) r := by
  obtain ⟨F,fm,fn,k⟩ := choose_rows W rm ir.1.1 py pr idx nr
  let A := Tree r Y
  let Q := pairSep (fun x y => ComparePairs N x y
    fun i a j z => i = j ∧ ∃ f ∈ U, pair i f ∈ F ∧ pair a z ∈ f) A (prod r r)
  have am := tree_mem W rm py.1
  have m := W.prod rm rm
  have v := two fm pr.1
  have qm : Q ∈ N := relation W am m v _
    (cmpTest W Slot.new.up Slot.new
      (fun _ i a j z => i = j ∧ ∃ f ∈ U, pair i f ∈ F ∧ pair a z ∈ f)
      ((Test.eq Slot.new.up.up.up Slot.new.up).and
        (Test.someIn W (parameter v 1).up.up.up.up.up.up
          ((Test.edge W Slot.new.up.up.up.up Slot.new (parameter v 0).up.up.up.up.up.up.up).and
            (Test.edge W Slot.new.up.up.up Slot.new.up Slot.new)))))
  have tr : Transitive N := fun _ h _ l => W.down h l
  refine compose_injections W am m rm (thin_relation W am (indexed_below W (self_index W rm ir) m sq) qm ?_ ?_) sq
  · intro x h
    obtain ⟨i,l,a,_,rfl⟩ := mem_prod.mp (rel_sub h)
    obtain ⟨_,a',s⟩ := (tree_pair ir.1.1 py).mp h
    obtain ⟨f,e,_⟩ := fn.2 _ l
    obtain ⟨b,p,g⟩ := k i f e
    obtain ⟨z,u,_⟩ := g.1.2 _ ((p.2 _).mpr ⟨a',s⟩)
    have zr := (pair_mem_prod.mp (g.1.1 u)).2
    have vr := pair_mem_prod.mpr ⟨l,zr⟩
    have im := W.down rm l
    exact ⟨_,vr,rel_pair.mpr ⟨h,vr,(cmp_iff im a' im (W.down rm zr)).mpr
      ⟨rfl,_,(pair_mem_prod.mp (fn.1 e)).2,e,u⟩⟩⟩
  intro x y z xz yz
  obtain ⟨xt,zt,xm⟩ := rel_pair.mp xz
  obtain ⟨yt,_,ym⟩ := rel_pair.mp yz
  obtain ⟨i,li,a,_,rfl⟩ := mem_prod.mp (rel_sub xt)
  obtain ⟨j,lj,b,_,rfl⟩ := mem_prod.mp (rel_sub yt)
  obtain ⟨d,ld,u,lu,rfl⟩ := mem_prod.mp zt
  obtain ⟨rfl,f,_,e,h⟩ := (cmp_iff (W.down rm li) (field_mem tr (W.down am xt)).2
    (W.down rm ld) (W.down rm lu)).mp xm
  obtain ⟨rfl,g,_,p,q⟩ := (cmp_iff (W.down rm lj) (field_mem tr (W.down am yt)).2
    (W.down rm li) (W.down rm lu)).mp ym
  obtain rfl := (fn.2 _ lj).unique e p
  obtain ⟨_,_,inj⟩ := k _ _ p
  rw [inj.2 _ _ _ h q]
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end
