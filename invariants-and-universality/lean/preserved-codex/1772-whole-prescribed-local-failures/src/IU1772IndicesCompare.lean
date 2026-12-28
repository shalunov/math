import IU1772IndicesChoice
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem alternatives (W : Space N) (idx : Indexed N t) (ot : OrdinalSet t)
    (ix : Indexed N X) : Below N t X ∨ SmallIn N t X := by
  by_cases sm : SmallIn N t X
  · exact .inr sm
  have code : Defined N t X Unused := by
    intro Y ym
    have v := two ix.1 idx.1
    exact relation W (W.prod idx.1 ym) ix.1 v _
      (splitTest W Slot.new.up
        (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => Unused i f w.1)
        (Test.every W Slot.new.up (Test.edge W Slot.new Slot.new.up.up.up Slot.new.up).not))
  have step (i) (it : i ∈ t) (f) (fm : f ∈ N) (g : Governed i X f Unused) :
      ∃ a ∈ X, Unused i f a := by
    by_contra! h
    apply sm
    exact ⟨i,it,ot.sub it,section_below W (indexed_part W idx ot it) ix.1 fm
      ⟨g.1,fun x hx => by
        by_contra! miss
        exact h _ hx miss⟩⟩
  obtain ⟨F,m,g⟩ := recursive W idx.1 ot ix code step
  refine .inl ⟨F,m,g.1,?_⟩
  intro i j a p q
  obtain ⟨it,ha⟩ := pair_mem_prod.mp (g.1.1 p)
  have jt := (pair_mem_prod.mp (g.1.1 q)).1
  rcases ot.2.2 _ it _ jt with k|k|k
  · exact (g.2 _ jt _ q _ k (part_pair.mpr ⟨p,k,ha⟩)).elim
  · exact k
  exact (g.2 _ it _ p _ k (part_pair.mpr ⟨q,k,ha⟩)).elim

theorem split_size (W : Space N) (idx : Indexed N t)
    (nt : Next N n t) (ix : Indexed N X) : Below N t X ∨ Below N X n := by
  rcases alternatives W idx nt.2.1.1 ix with h|⟨i,it,_,b⟩
  · exact .inl h
  exact .inr (compose_injections W ix.1 (W.down idx.1 it) (W.down idx.1 nt.1)
    b (previous W idx.1 nt it))

theorem internal_choice (W : Space N) (ac : Indexing N) (xm : X ∈ N) (ym : Y ∈ N)
    {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (rm : pairSep r X Y ∈ N)
    (all : ∀ x ∈ X, ∃ y ∈ Y, r x y) :
    ∃ f ∈ N, IsFunc X Y f ∧ ∀ x y, pair x y ∈ f → r x y := by
  obtain ⟨f,m,k,s,a⟩ := choose_relation W xm (ac _ ym) rm
  refine ⟨_,inter_mem W m (W.prod xm ym),⟨fun _ h => (mem_inter.mp h).2,?_⟩,
    fun _ _ h => (rel_pair.mp (s _ _ (mem_inter.mp h).1)).2.2⟩
  intro x hx
  obtain ⟨y,hy,z⟩ := all x hx
  obtain ⟨b,hb,w⟩ := a _ hx _ hy (rel_pair.mpr ⟨hx,hy,z⟩)
  exact ⟨_,part_pair.mpr ⟨w,hx,hb⟩,fun _ l => k _ _ _ (mem_inter.mp l).1 w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
end
