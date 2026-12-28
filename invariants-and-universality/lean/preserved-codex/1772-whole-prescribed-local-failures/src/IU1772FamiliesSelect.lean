import IU1772IndicesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Families
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Pads (N F t i y : ZFSet.{u}) :=
  Simple t y ∧ ∃ X ∈ N, ∃ D ∈ N, ∃ f ∈ N, At N F i X D ∧ Relative.Induced N X D t y f

theorem pads_mem (W : Space N) (tm : t ∈ N) (im : I ∈ N) (fm : F ∈ N) (ym : Y ∈ N) :
    pairSep (Pads N F t) I Y ∈ N := by
  let v := two tm fm
  exact relation W im ym v _
    ((Test.Simple W (parameter v 0).up.up Slot.new).and
      ((Test.At W (parameter v 1).up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up Slot.new.up).and
        (Test.Induced W Slot.new.up.up Slot.new.up (parameter v 0).up.up.up.up.up
          Slot.new.up.up.up Slot.new)).ex.ex.ex)

theorem select_pads (W : Space N) (ac : Indexing N) (tm : t ∈ N)
    (im : I ∈ N) (fm : F ∈ N) (u : Hosts N .unrestricted t I F)
    (py : Pow N (prod t t) Y) :
    ∃ R ∈ N, IsFunc I Y R ∧ ∀ i y, pair i y ∈ R → Pads N F t i y := by
  refine internal_choice W ac im py.1 (pads_mem W tm im fm py.1) ?_
  intro i k
  obtain ⟨X,xm,D,dm,q,g⟩ := u.2 i k
  obtain ⟨s,f,m,b⟩ := (show BoundedGraph N t X D from g)
  have p := pad_simple s b
  exact ⟨_,(py.2 _).mpr ⟨pad_mem W xm dm tm m,fun _ l => mem_prod.mpr (p.1 _ l)⟩,
    p,_,xm,_,dm,_,m,q,pad_induced b⟩

theorem at_unique (u : Hosts N .unrestricted t I F) (a : At N F i X D)
    (b : At N F i Y E) : X = Y ∧ D = E := by
  obtain ⟨_,_,rfl,h⟩ := a
  obtain ⟨_,_,rfl,k⟩ := b
  obtain ⟨_,_,fn⟩ := u.1
  exact pair_inj.mp (single_value fn h k)

theorem answers_on_t (W : Space N) (tm : t ∈ N) (cov : Covers N .unrestricted t I F)
    (fn : IsFunc I Y R) (p : ∀ i y, pair i y ∈ R → Pads N F t i y)
    (dm : D ∈ N) (s : Simple t D) :
    ∃ i ∈ I, ∃ y ∈ Y, pair i y ∈ R ∧ ∃ g ∈ N, Relative.Induced N t D t y g := by
  obtain ⟨i,j,X,xm,H,_,f,m,k,d⟩ := cov.2 t tm D dm
    (show BoundedGraph N t t D from ⟨s,identity_below W tm (fun _ z => z)⟩)
  obtain ⟨y,h,_⟩ := fn.2 _ j
  obtain ⟨_,_,_,_,_,g,l,a,b⟩ := p i y h
  obtain ⟨rfl,rfl⟩ := at_unique cov.1 k a
  exact ⟨_,j,_,(pair_mem_prod.mp (fn.1 h)).2,h,Localmin.trans W tm xm tm m l d b⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Families
end
