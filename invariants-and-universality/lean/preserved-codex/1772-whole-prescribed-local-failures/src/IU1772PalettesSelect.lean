import IU1772PalettesTrans
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Palettes
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem unrestricted {kind : Kind} (s : Hosts N kind r I F) : Hosts N .unrestricted r I F := by
  refine ⟨s.1,?_⟩
  intro i hi
  obtain ⟨X,xm,D,dm,k,h⟩ := s.2 _ hi
  refine ⟨_,xm,_,dm,k,?_⟩
  cases kind
  · exact h
  · exact (show LowGraph N r X D from h).1
  · exact h
  · exact (show LowGraph N r X D from h).1
  exact (show ForestGraph N r X D from h).1.1

def Rep (N F r i h : ZFSet.{u}) :=
  Simple r h ∧ ∃ X ∈ N, ∃ D ∈ N, ∃ f ∈ N, At N F i X D ∧ SameDegree N X D r h f

theorem replicas (W : Space N) (ac : Indexing N) (rm : r ∈ N) (im : I ∈ N) (fm : F ∈ N)
    (hosts : Hosts N .unrestricted r I F) (py : Pow N (prod r r) Y) :
    ∃ R ∈ N, IsFunc I Y R ∧ ∀ i h, pair i h ∈ R → Rep N F r i h := by
  let v := two rm fm
  have m : pairSep (Rep N F r) I Y ∈ N := relation W im py.1 v _
    ((Test.Simple W (parameter v 0).up.up Slot.new).and
      ((Test.At W (parameter v 1).up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up Slot.new.up).and
        (Test.SameDegree W Slot.new.up.up Slot.new.up (parameter v 0).up.up.up.up.up
          Slot.new.up.up.up Slot.new)).ex.ex.ex)
  refine internal_choice W ac im py.1 m ?_
  intro i k
  obtain ⟨X,xm,D,dm,q,g⟩ := hosts.2 i k
  obtain ⟨s,f,l,b⟩ := (show BoundedGraph N r X D from g)
  have p := pad_simple s b
  exact ⟨_,(py.2 _).mpr ⟨pad_mem W xm dm rm l,fun _ z => mem_prod.mpr (p.1 _ z)⟩,
    p,_,xm,_,dm,_,l,q,degree W xm dm rm l b⟩

theorem induced_rep (h : ∀ i y, pair i y ∈ R → Rep N F r i y) :
    ∀ i y, pair i y ∈ R → Pads N F r i y := by
  intro i y v
  obtain ⟨s,X,xm,D,dm,f,l,q,b⟩ := h _ _ v
  exact ⟨s,_,xm,_,dm,_,l,q,b.1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Palettes
end
