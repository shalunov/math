import M3Universal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {T V K S I F : ZFSet.{u}}

/- F maps each index to the actual pair consisting of its occupied
rows and their payload relation. The two tiers will share I. -/
def AtTier (M F p d r : ZFSet.{u}) :=
  ∃ y ∈ M, pair p y ∈ F ∧ y = pair d r

structure RowFamily (M T V K I F : ZFSet.{u}) : Prop where
  index : I ∈ M
  map : F ∈ M
  total : ∀ p ∈ I, ∃ d ∈ M, ∃ r ∈ M, AtTier M F p d r ∧ Tier M T V K d r
  unique : ∀ {p d r d' r'}, AtTier M F p d r → AtTier M F p d' r' → d = d' ∧ r = r'
  direct : ∀ p ∈ I, ∀ q ∈ I, ∀ {d r d' r'}, AtTier M F p d r → AtTier M F q d' r' →
    ∃ u ∈ I, ∃ e ∈ M, ∃ t ∈ M, AtTier M F u e t ∧ Locks V e t d r ∧ Locks V e t d' r'

def Occurs (M F p i : ZFSet.{u}) :=
  ∃ d ∈ M, ∃ r ∈ M, AtTier M F p d r ∧ i ∈ d
def HoldsPoint (M F i p x : ZFSet.{u}) :=
  ∃ d ∈ M, ∃ r ∈ M, AtTier M F p d r ∧ pair i x ∈ r
def AllRows (M T I F : ZFSet.{u}) :=
  ZFSet.sep (fun i => ∃ p ∈ M, p ∈ I ∧ Occurs M F p i) T
def AllPoints (M T V I F : ZFSet.{u}) :=
  relation T V (fun i x => ∃ p ∈ M, p ∈ I ∧ HoldsPoint M F i p x)

variable (h : RowFamily M T V K I F)
include h
theorem RowFamily.get {p d r} (u : p ∈ I) (v : AtTier M F p d r) :
    Tier M T V K d r := by
  obtain ⟨_,_,_,_,w,k⟩ := h.total _ u
  obtain ⟨rfl,rfl⟩ := h.unique w v
  exact k

include B
theorem RowFamily.rows_in (ht : T ∈ M) : AllRows M T I F ∈ M := by
  have fm := h.map
  have im := h.index
  apply B.sep ht
  unfold Occurs AtTier
  internal_def

theorem RowFamily.points_in (ht : T ∈ M) (hv : V ∈ M) : AllPoints M T V I F ∈ M := by
  have fm := h.map
  have im := h.index
  apply B.rel ht hv
  unfold HoldsPoint AtTier
  internal_def

omit h in
theorem StepBound.reduce (v : StepBound M S K) {D} (dm : D ∈ M)
    (k : Small M K D) : Below M D S := by
  obtain ⟨i,j,f,m,l⟩ := k
  exact B.compose dm v.base.mem ⟨f,m,l⟩ (B.short v.next v.base.mem v.mem j)

theorem RowFamily.rows_small (v : StepBound M S K) (t : Ranked M T)
    (k : Below M I S) : Small M K (AllRows M T I F) := by
  have fm := h.map
  have im := h.index
  have m : relation I T (Occurs M F) ∈ M := B.rel im t.1 (by unfold Occurs AtTier; internal_def)
  have r := v.base.rank v.base.mem (B.idBound v.base.mem)
  refine ⟨S,v.next.1,v.base.union B t.1 im m (Ranked.mul B t r) k ?_
    (h.rows_in B t.1) (fun _ a => (mem_sep.mp a).1) ?_⟩
  · intro p u
    obtain ⟨D,dm,R,_,w,l⟩ := h.total p u
    refine ⟨D,dm,l.1,v.reduce B dm l.2.1,?_⟩
    intro i _ t
    obtain ⟨_,_,_,_,_,_,w',e⟩ := rel_mem.mp t
    exact (h.unique w' w).1 ▸ e
  intro i u
  obtain ⟨j,_,_,l,r⟩ := mem_sep.mp u
  exact ⟨_,l,rel_mem.mpr ⟨l,j,r⟩⟩

end IU1634.Internal
