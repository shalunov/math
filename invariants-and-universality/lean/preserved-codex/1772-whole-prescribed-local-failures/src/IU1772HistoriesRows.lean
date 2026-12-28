import IU1772HistoriesListing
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

def Narrow (N r : ZFSet.{u}) :=
  ∀ i ∈ r, ∀ a, Pow N i a → Below N a r

def CodeAt (N r i f : ZFSet.{u}) :=
  ∃ a ∈ N, (∀ x ∈ N, x ∈ a ↔ Sub x i) ∧ Injects a r f

theorem at_power (W : Space N) : CodeAt N r i f ↔ ∃ a, Pow N i a ∧ Injects a r f := by
  constructor
  · rintro ⟨a,am,p,l⟩
    refine ⟨a,⟨am,fun x => ?_⟩,l⟩
    exact ⟨fun k => ⟨W.down am k,fun _ v => (p _ (W.down am k)).mp k _ v⟩,
      fun k => (p _ k.1).mpr fun _ v => k.2 v⟩
  rintro ⟨a,p,l⟩
  exact ⟨a,p.1,fun x m => ⟨fun k _ v => ((p.2 _).mp k).2 v,
    fun k => (p.2 _).mpr ⟨m,fun _ v => k _ v⟩⟩,l⟩

theorem choose_rows (W : Space N) (rm : r ∈ N) (o : OrdinalSet r) (py : Pow N r Y)
    (pr : Pow N (prod Y r) U) (idx : Indexed N U) (nr : Narrow N r) :
    ∃ F ∈ N, IsFunc r U F ∧ ∀ i f, pair i f ∈ F → ∃ a, Pow N i a ∧ Injects a r f := by
  let Q := pairSep (CodeAt N r) r U
  have v := two rm pr.1
  have qm : Q ∈ N := relation W rm pr.1 v _
    (((((Test.mem Slot.new Slot.new.up).iff (Test.Sub W Slot.new Slot.new.up.up.up)).all).and
      (Test.inj W Slot.new (parameter v 0).up.up.up Slot.new.up)).ex)
  obtain ⟨F,fm,s,k,total⟩ := choose_relation W rm idx qm
  refine ⟨F ∩ prod r U,inter_mem W fm (W.prod rm pr.1),
    ⟨fun _ h => (mem_inter.mp h).2,?_⟩,
    fun _ _ h => (at_power W).mp (rel_pair.mp (k _ _ (mem_inter.mp h).1)).2.2⟩
  intro i ir
  obtain ⟨a,p⟩ := W.power (W.down rm ir)
  obtain ⟨f,m,b⟩ := nr _ ir _ p
  have fu : f ∈ U := by
    refine (pr.2 _).mpr ⟨m,?_⟩
    intro x l
    obtain ⟨y,ya,z,zr,rfl⟩ := mem_prod.mp (b.1.1 l)
    obtain ⟨ym,t⟩ := (p.2 _).mp ya
    exact pair_mem_prod.mpr ⟨(py.2 _).mpr ⟨ym,fun _ h => o.1 _ ir _ (t h)⟩,zr⟩
  obtain ⟨g,gu,h⟩ := total _ ir _ fu (rel_pair.mpr ⟨ir,fu,(at_power W).mpr ⟨a,p,b⟩⟩)
  exact ⟨g,part_pair.mpr ⟨h,ir,gu⟩,fun _ l => s _ _ _ (mem_inter.mp l).1 h⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end
