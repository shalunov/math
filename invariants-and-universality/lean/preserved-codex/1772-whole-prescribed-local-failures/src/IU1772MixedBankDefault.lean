import IU1772MixedBankTop
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
open Classical in
def initialValue (D S i : ZFSet.{u}) :=
  if i ∈ S then pair D vacant else pair i extendedPoint

def initialGraph (D U S : ZFSet.{u}) := pairSep (fun i x => x = initialValue D S i) D U

theorem initial_mem (W : Space M) (dm : D ∈ M) (um : U ∈ M) (sm : S ∈ M) :
    initialGraph D U S ∈ M := by
  have m := empty_mem W dm
  have l := W.pairing m m
  have a : vacant ∈ M := W.pairing l l
  have k : extendedPoint ∈ M := W.pairing (W.pairing a l) m
  have v := ((two a k).cons dm).cons sm
  have b := Test.mem Slot.new.up (parameter v 0).up.up
  apply relation W dm um v
  apply ((b.imp (Test.pairIs W (parameter v 1).up.up (parameter v 2).up.up Slot.new)).and
    (b.not.imp (Test.pairIs W Slot.new.up (parameter v 3).up.up Slot.new))).iff_of
  intro w _
  change ((w.2.1 ∈ S → w.1 = pair D vacant) ∧ (w.2.1 ∉ S → w.1 = pair w.2.1 extendedPoint)) ↔
    w.1 = initialValue D S w.2.1
  by_cases h : w.2.1 ∈ S <;> simp [initialValue,h]

def MaximalAt (U A R i x : ZFSet.{u}) :=
  x ∈ fiber U A i ∧ ∀ y ∈ fiber U A i, AtLe R i y x

theorem max_link {P : InternalForcing M} (l : Link U A R i j P) (m : Greatest P x) :
    MaximalAt U A R i (pair j x) := by
  refine ⟨(l.1 _).mpr ⟨x,m.1,rfl⟩,?_⟩
  intro y h
  obtain ⟨c,k,rfl⟩ := (l.1 y).mp h
  exact (l.2 c k x m.1).mpr (m.2 c k)

theorem initial_top (b₀ : Bank M D U A R) (sm : S ∈ M)
    (maxi : ∀ i ∈ D, MaximalAt U A R i (initialValue D S i)) :
    Greatest b₀.forcing (initialGraph D U S) := by
  have m : Valid M D U A (initialGraph D U S) := by
    refine ⟨initial_mem b₀.space b₀.dom b₀.res sm,⟨rel_sub,?_⟩,?_⟩
    · intro i hi
      exact ⟨_,rel_pair.mpr ⟨hi,(fiber_iff.mp (maxi i hi).1).1,rfl⟩,fun _ h => (rel_pair.mp h).2.2⟩
    intro x h
    obtain ⟨i,hi,y,_,rfl,e⟩ := mem_pairSep.mp h
    rw [e]
    exact (fiber_iff.mp (maxi i hi).1).2
  refine ⟨b₀.carrier_read.mpr m,?_⟩
  intro p h
  have v := b₀.carrier_read.mp h
  refine b₀.order_read.mpr ⟨v,m,?_⟩
  intro i hi a ha c _ f g
  rw [(rel_pair.mp g).2.2]
  exact (maxi i hi).2 a (fiber_iff.mpr ⟨ha,v.2.2 f⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
