import IU1772FlipsSeed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Clash (C O W K n p : ZFSet.{u}) :=
  ∃ z ∈ n, (Hit C O W z p ∧ Neg C O K z p) ∨ (Hit C O K z p ∧ Neg C O W z p)

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem clash_mem (V : Space M) (wm : w ∈ M) (km : K ∈ M) (nm : n ∈ M) :
    ZFSet.sep (Clash P.carrier P.orderCode w K n) P.carrier ∈ M := by
  let v := (((two P.carrier_mem P.order_mem).cons wm).cons km).cons nm
  let a := (parameter v 3).up
  let b := (parameter v 4).up
  have i := hitTest V a b (parameter v 2).up Slot.new input.up
  have j := hitTest V a b (parameter v 1).up Slot.new input.up
  have d := negTest V a b (parameter v 2).up Slot.new input.up
  have e' := negTest V a b (parameter v 1).up Slot.new input.up
  exact sep_mem V P.carrier_mem v _ (Test.someIn V (parameter v 0) ((i.and e').or (j.and d)))

def Seen (P : InternalForcing M) (G : Set P.Conditions) (w z : ZFSet.{u}) :=
  ∃ p ∈ G, pair z p.val ∈ w

theorem incompatible (gen : Generic P G) {p : P.Conditions} (hp : p ∈ G)
    (h : Hit P.carrier P.orderCode w z p.val) (k : Neg P.carrier P.orderCode K z p.val)
    (eq : Seen P G w z → Seen P G K z) : False := by
  obtain ⟨q,a,b,d⟩ := h
  obtain ⟨r,m,l⟩ := eq ⟨⟨q,a⟩,gen.upward hp b,d⟩
  obtain ⟨s,_,u,v⟩ := gen.directed hp m
  exact k _ s.property u ⟨_,r.property,v,l⟩

theorem no_clash (V : Space M) (gen : Generic P G) (wm : w ∈ M) (km : K ∈ M)
    (nm : n ∈ M) (eq : ∀ z ∈ n, Seen P G w z ↔ Seen P G K z) :
    ∃ p ∈ G, ∀ q : P.Conditions, P.le q p → ¬ Clash P.carrier P.orderCode w K n q.val := by
  obtain ⟨p,hp,l|l⟩ := Thin.meet_or_avoid V gen (clash_mem (P := P) V wm km nm)
  · obtain ⟨z,zn,r⟩ := (mem_sep.mp l).2
    exact False.elim (r.elim (fun a => incompatible gen hp a.1 a.2 (eq z zn).mp)
      (fun a => incompatible gen hp a.1 a.2 (eq z zn).mpr))
  exact ⟨p,hp,fun q k r => l q k (mem_sep.mpr ⟨q.property,r⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
