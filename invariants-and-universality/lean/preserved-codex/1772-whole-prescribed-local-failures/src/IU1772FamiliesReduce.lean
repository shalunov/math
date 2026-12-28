import IU1772FamiliesUnion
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

theorem combine_hosts (W : Space N) (ac : Indexing N) (tm : t ∈ N)
    (im : I ∈ N) (fm : F ∈ N) (cov : Covers N .unrestricted t I F)
    (b : Below N I t) (sq : Below N (prod t t) t) : ∃ U ∈ N, Universal N t U := by
  obtain ⟨Y,py⟩ := W.power (W.prod tm tm)
  obtain ⟨R,rm,fn,r⟩ := select_pads W ac tm im fm cov.1 py
  have z := (show Fits N t I from ⟨im,b⟩).prod W tm sq
    (show Fits N t t from ⟨tm,identity_below W tm (fun _ l => l)⟩)
  obtain ⟨p,m,u⟩ := z.2
  have k := stack_mem W im tm rm py.1
  refine ⟨_,pad_mem W z.1 k tm m,pad_simple (stack_simple r) u,?_⟩
  intro D dm s
  obtain ⟨i,hi,y,_,q,g,gm,ge⟩ := answers_on_t W tm cov fn r dm s
  obtain ⟨h,hm,l⟩ := copy_in W tm im fn hi q
  obtain ⟨a,am,w⟩ := Localmin.trans W tm tm z.1 gm hm ge l
  exact Localmin.trans W tm z.1 tm am m w (pad_induced u)

theorem diagonal (W : Space N) (tm : t ∈ N) :
    Below N t (prod t t) := by
  have m := relation W tm (W.prod tm tm) (two tm tm) (fun x a => a = pair x x)
    (Test.pairIs W Slot.new.up Slot.new.up Slot.new)
  refine ⟨_,m,⟨rel_sub,?_⟩,?_⟩
  · intro x hx
    exact ⟨_,rel_pair.mpr ⟨hx,pair_mem_prod.mpr ⟨hx,hx⟩,rfl⟩,fun _ l => (rel_pair.mp l).2.2⟩
  intro x y a k l
  exact (pair_inj.mp ((rel_pair.mp k).2.2.symm.trans (rel_pair.mp l).2.2)).1

theorem count_tables (W : Space N) (tm : t ∈ N) (sq : Below N (prod t t) t)
    (em : e ∈ N) (py : Pow N (prod t t) Y) (pow : PowerSize N t e) : EqualSize N Y e := by
  obtain ⟨X,xm,l,k⟩ := pow
  have px : Pow N t X := ⟨xm,fun z => ⟨fun h =>
    ⟨W.down xm h,fun _ u => (l _ (W.down xm h)).mp h _ u⟩,fun ⟨m,d⟩ => (l _ m).mpr fun _ u => d u⟩⟩
  have z := EqualSize.reverse W xm em k
  obtain ⟨_,m,c,_⟩ := k
  exact bernstein W py.1 em
    (compose_injections W py.1 xm em (power_inj W (W.prod tm tm) tm py px sq) ⟨_,m,c⟩)
    (compose_injections W em xm py.1 z (power_inj W tm (W.prod tm tm) px py (diagonal W tm)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Families
end
