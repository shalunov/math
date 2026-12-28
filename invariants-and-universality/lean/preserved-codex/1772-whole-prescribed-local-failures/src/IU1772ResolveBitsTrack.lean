import IU1772ResolveBitsExact
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def cross (C A T H f q : ZFSet.{u}) :=
  ∀ x ∈ H, ∀ y ∈ f, Decided C A T (pair x y) q

def track (N C A T H : ZFSet.{u}) :=
  pairSep (fun p q => split N p fun _ f => cross C A T H f q) C C

theorem track_mem (W : Space N) (Q : InternalForcing N) (tm : T ∈ N) (hm : H ∈ N) :
    track N Q.carrier Q.orderCode T H ∈ N := by
  have v := ((two Q.carrier_mem Q.order_mem).cons tm).cons hm
  exact relation W Q.carrier_mem Q.carrier_mem v _
    (splitTest W Slot.new.up (fun w _ f => cross Q.carrier Q.orderCode T H f w.1)
      (Test.every W (parameter v 0).up.up.up.up (Test.every W Slot.new.up
        (decideTest W (parameter v 2).up.up.up.up.up.up (parameter v 3).up.up.up.up.up.up
          (parameter v 1).up.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up Slot.new))))

variable (W : Space N) (Q : InternalForcing N)
local notation "Cq" => InternalForcing.carrier Q
local notation "Oq" => InternalForcing.orderCode Q

include W in
theorem all_now (hn : n ∈ N) (o : OrdinalSet n) (idx : Indexed N Cq) (cl : ClosedAt Q n)
    (tm : T ∈ N) (shape : Shaped Cq)
    (mono : ∀ p q : Q.Conditions, Q.le p q → ∀ y, Mark q.val y → Mark p.val y)
    (sm : ∀ a f, pair a f ∈ Cq → prod H f ∈ N ∧ SmallIn N n (prod H f))
    (p : Q.Conditions) :
    ∃ q, Q.le q p ∧ ∀ r, Q.le p r → pair r.val q.val ∈ track N Cq Oq T H := by
  obtain ⟨a,b,c,f,k⟩ := shape _ p.property
  obtain ⟨m,s⟩ := sm _ _ (k ▸ p.property : pair (pair a (pair b c)) f ∈ Cq)
  obtain ⟨q,l,e⟩ := decide_short W hn o idx cl tm m s p
  refine ⟨q,l,?_⟩
  intro r z
  obtain ⟨u,v,w,g,h⟩ := shape _ r.property
  have m' := W.down Q.carrier_mem r.property
  rw [h] at m'
  have tr : Transitive N := fun _ a _ b => W.down a b
  obtain ⟨um,gm⟩ := field_mem tr m'
  refine rel_pair.mpr ⟨r.property,q.property,?_⟩
  rw [h]
  refine split_iff.mpr ⟨um,gm,?_⟩
  intro x xh y yg
  have b := mono p r z y (by rw [h]; exact mark.mpr yg)
  rw [k] at b
  exact e _ (pair_mem_prod.mpr ⟨xh,mark.mp b⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.ResolveBits
end
