import IU1772WidthsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def ring (X D x : ZFSet.{u}) := insert x (payload X D x)

def Sheet (N X D x w : ZFSet.{u}) :=
  Field w fun b k => ∃ B ∈ N, (∀ z ∈ N, z ∈ B ↔ z = x ∨ z ∈ X ∧ pair x z ∈ D) ∧ Injects B b k

theorem sheet_mem (W : Space N) (xm : X ∈ N) (dm : D ∈ N) (ym : Y ∈ N) :
    pairSep (Sheet N X D) X Y ∈ N := by
  let v := two xm dm
  have tr : Transitive N := fun _ k _ w => W.down k w
  refine relation W xm ym v _ ?_
  refine fieldTest tr Slot.new (fun (i : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) b k => ∃ B ∈ N,
    (∀ z ∈ N, z ∈ B ↔ z = i.2.1 ∨ z ∈ X ∧ pair i.2.1 z ∈ D) ∧ Injects B b k) ?_
  exact Test.ex ((Test.all ((Test.mem Slot.new Slot.new.up).iff
    ((Test.eq Slot.new Slot.new.up.up.up.up.up).or
      ((Test.mem Slot.new (parameter v 0).up.up.up.up.up.up).and
        (Test.edge W Slot.new.up.up.up.up.up Slot.new (parameter v 1).up.up.up.up.up.up))))).and
    (Test.inj W Slot.new Slot.new.up.up Slot.new.up))

theorem ring_mem (W : Space N) (xm : X ∈ N) (dm : D ∈ N) (k : x ∈ X) : ring X D x ∈ N :=
  insert_mem W (W.down xm k) (payload_mem' W xm dm (W.down xm k))

theorem ring_iff : z ∈ ring X D x ↔ z = x ∨ z ∈ X ∧ pair x z ∈ D :=
  mem_insert_iff.trans (or_congr Iff.rfl payload_iff)

theorem sheet_iff (W : Space N) (xm : X ∈ N) (dm : D ∈ N) (k : x ∈ X) :
    Sheet N X D x (pair b g) ↔ Injects (ring X D x) b g := by
  unfold Sheet
  rw [field_pair]
  constructor
  · rintro ⟨B,bm,m,i⟩
    have e : B = ring X D x := by
      ext z
      exact ⟨fun h => ring_iff.mpr ((m z (W.down bm h)).mp h),
        fun h => (m z (W.down (ring_mem W xm dm k) h)).mpr (ring_iff.mp h)⟩
    exact e ▸ i
  exact fun i => ⟨_,ring_mem W xm dm k,fun _ _ => ring_iff,i⟩

theorem ring_short (d : LimitBase N r O) (xm : X ∈ N) (cap : Cap N r X D) (k : x ∈ X) :
    SmallIn N r (ring X D x) := by
  obtain ⟨B,bm,b,br,nb,i⟩ := cap x k
  have e : B = payload X D x := by
    ext z
    exact ⟨fun h => payload_iff.mpr ⟨nb.1 _ h,(nb.2 z (nb.1 _ h)).mp h⟩,
      fun h => (nb.2 z (payload_iff.mp h).1).mpr (payload_iff.mp h).2⟩
  rw [ring,← e]
  exact extend_small d bm ⟨b,br,d.sing.1.1.1.sub br,i⟩ (d.space.down xm k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end
