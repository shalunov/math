import IU1772IsometriesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


structure Size (N b : ZFSet.{u}) : Prop where
  space : Space N
  ac : Indexing N
  bm : b ∈ N
  inf : Infinite N b
  reg : Regular N b
  sq : Below N (prod b b) b

variable (d : Size N b)
include d

theorem small_cover (cm : c ∈ N) (sub : c ⊆ b) (xm : X ∈ N) (bound : Below N X b)
    (h : ∀ k ∈ b, ∀ U ∈ N, Below N U k → Below N (Short N c U) b) :
    Below N (Short N c X) b := by
  have W := d.space
  have bm := d.bm
  have o := d.inf.1.1
  have sm := short_mem W cm xm
  obtain ⟨F,fm,fn⟩ := bound
  let R := pairSep (fun k x => ∀ v ∈ x, ∃ y ∈ k, pair v y ∈ F) b (Short N c X)
  have v := two fm xm
  have rm : R ∈ N := relation W bm sm v _
    (Test.every W Slot.new (Test.someIn W Slot.new.up.up
      (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up.up.up)))
  have size (k) (kb : k ∈ b) : Below N (payload (Short N c X) R k) b := by
    have km := W.down bm kb
    have pm := payload_mem' W sm rm km
    let U := ZFSet.sep (fun x => ∃ y ∈ k, pair x y ∈ F) X
    have p := two fm km
    have um : U ∈ N := sep_mem W xm p _ (Test.someIn W (parameter p 1)
      (Test.edge W input.up Slot.new (parameter p 0).up))
    have bu : Below N U k := thin_relation W um (d.ac _ km) fm (fun _ g => (mem_sep.mp g).2) fn.2
    refine restrict_below W pm (short_mem W cm um) bm ?_ (h k kb U um bu)
    intro x m
    obtain ⟨s,e⟩ := payload_iff.mp m
    exact short_iff.mpr ⟨fun _ l => mem_sep.mpr ⟨(short_iff.mp s).1 l,
      (rel_pair.mp e).2.2 _ l⟩,(short_iff.mp s).2⟩
  have w := Regions.combine W d.ac bm d.sq bm (identity_below W bm (fun _ g => g)) sm rm size
  refine restrict_below W sm (collect_mem W sm bm rm) bm ?_ w
  intro x hx
  obtain ⟨p,m,i,l,j,g⟩ := short_iff.mp hx
  have nonempty : ∃ k, k ∈ b := by
    by_contra! e
    exact d.inf.2 ⟨o,fun u => (u.elim fun _ h => (e _ h.1).elim),
      fun _ h => (e _ h).elim⟩
  obtain ⟨k,hk,w⟩ := press W bm (d.ac _ bm) o d.reg.2 nonempty m ⟨i,sub l,j,g⟩ fm
    (fun _ u _ _ _ _ e t => single_value fn.1 e t)
  refine collect_iff.mpr ⟨hx,k,hk,rel_pair.mpr ⟨hk,hx,?_⟩⟩
  intro z u
  obtain ⟨y,e,_⟩ := fn.1.2 _ (p u)
  exact ⟨y,w _ u _ (pair_mem_prod.mp (fn.1.1 e)).2 e,e⟩

theorem full (h : Histories.Narrow N b) (xm : X ∈ N) (bound : Below N X b) :
    Below N (Short N b X) b := by
  have W := d.space
  refine small_cover d d.bm (fun _ h => h) xm bound ?_
  intro k kb U um u
  have km := W.down d.bm kb
  obtain ⟨Y,y⟩ := W.power km
  obtain ⟨Z,z⟩ := W.power um
  refine restrict_below W (short_mem W d.bm um) z.1 d.bm ?_
    (compose_injections W z.1 y.1 d.bm (power_inj W um km z y u) (h _ kb _ y))
  exact fun _ g => (z.2 _).mpr ⟨(short_iff.mp g).2.1,(short_iff.mp g).1⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end
