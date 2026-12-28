import IU1772BallsDecoder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Sweep (N r H b U V : ZFSet.{u}) :=
  Sub V r ∧ ∀ y ∈ r, y ∈ V ↔ ∃ x ∈ U,
    x ∈ r ∧ Light N r H b x ∧ (x = y ∨ pair x y ∈ H)

variable {α : Type (u+1)} {ctx : Env N α} {r' h' b' u' v' a' : α → ZFSet.{u}}

def sweepTest (W : Space N) (r : Slot ctx r') (H : Slot ctx h') (b : Slot ctx b')
    (U : Slot ctx u') (V : Slot ctx v') :
    Test ctx (fun i => Sweep N (r' i) (h' i) (b' i) (u' i) (v' i)) :=
  (Test.and (Test.Sub W V r) (Test.every W r (Test.iff (Test.mem Slot.new V.up) (Test.someIn W U.up (Test.and (Test.mem Slot.new r.up.up) (Test.and (lightTest W r.up.up H.up.up b.up.up Slot.new) (Test.or (Test.eq Slot.new Slot.new.up) (Test.edge W Slot.new Slot.new.up H.up.up))))))))

theorem sweep_iff : Sweep N r H b U V ↔ V = collect r U (lanes N r H b) := by
  constructor
  · intro s
    ext y
    constructor
    · intro p
      have yr := s.1 y p
      obtain ⟨x,k,xr,l⟩ := (s.2 _ yr).mp p
      exact collect_iff.mpr ⟨yr,_,k,rel_pair.mpr ⟨xr,yr,l⟩⟩
    intro p
    obtain ⟨yr,x,k,m⟩ := collect_iff.mp p
    obtain ⟨xr,_,l⟩ := rel_pair.mp m
    exact (s.2 _ yr).mpr ⟨x,k,xr,l⟩
  rintro rfl
  refine ⟨fun _ h => (collect_iff.mp h).1,?_⟩
  intro y yr
  constructor
  · intro p
    obtain ⟨_,x,k,m⟩ := collect_iff.mp p
    obtain ⟨xr,_,l⟩ := rel_pair.mp m
    exact ⟨x,k,xr,l⟩
  rintro ⟨x,k,xr,l⟩
  exact collect_iff.mpr ⟨yr,x,k,rel_pair.mpr ⟨xr,yr,l⟩⟩

def Final (N A H U V : ZFSet.{u}) :=
  (∀ x ∈ N, x ∈ U ↔ x ∈ prod A A) ∧ Simple U V ∧
    ∀ x ∈ U, ∀ y ∈ U, pair x y ∈ V ↔ Compare H x y

def finalTest (W : Space N) (A : Slot ctx a') (H : Slot ctx h') (U : Slot ctx u') (V : Slot ctx v') :
    Test ctx (fun i => Final N (a' i) (h' i) (u' i) (v' i)) :=
  (Test.and (Test.all (Test.iff (Test.mem Slot.new U.up) (Test.prod W A.up A.up Slot.new))) (Test.and (Test.Simple W U V) (Test.every W U (Test.every W U.up (Test.iff (Test.edge W Slot.new.up Slot.new V.up.up) (compareTest W H.up.up Slot.new.up Slot.new))))))

theorem final_iff (W : Space N) (am : A ∈ N) (um : U ∈ N) :
    Final N A H U V ↔ U = prod A A ∧ V = decode A H := by
  constructor
  · rintro ⟨k,s,p⟩
    have eu : U = prod A A := by
      ext x
      exact ⟨fun h => (k _ (W.down um h)).mp h,
        fun h => (k _ (W.down (W.prod am am) h)).mpr h⟩
    subst U
    refine ⟨rfl,?_⟩
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := s.1 _ h
      exact rel_pair.mpr ⟨hx,hy,(p _ hx _ hy).mp h⟩
    intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (rel_sub h)
    exact (p _ hx _ hy).mpr (rel_pair.mp h).2.2
  rintro ⟨rfl,rfl⟩
  exact ⟨fun _ _ => Iff.rfl,decode_simple,fun _ hx _ hy =>
    ⟨fun h => (rel_pair.mp h).2.2,fun h => rel_pair.mpr ⟨hx,hy,h⟩⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
end
