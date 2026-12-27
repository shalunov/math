import IU611MartinOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Use dependent choice only on an actual set of Baire reals.
Any nonempty subfamily of a real image is itself such an image. -/

def Family (M : Sets.{u}) (d a : M.obj) :=
  ∀ f, M.mem f a → Rep M d f

def Minimum (M : Sets.{u}) [ZF M] (a f : M.obj) :=
  M.mem f a ∧ ∀ g, M.mem g a → ¬ Below M g f

theorem descending (dc : DCR M) (hc : Cantor M c) (small : RealImage M c a)
    (ne : a ≠ M.empty) (none : ¬ ∃ f, Minimum M a f) :
    ∃ s, M.Map s M.omega a ∧
      ∀ n, M.mem n M.omega → Below M (M.app s (M.succ n)) (M.app s n) := by
  obtain ⟨p,m,o⟩ := small.total ne
  let R := fun x y => ∃ f g, M.atPair p x f ∧ M.atPair p y g ∧ Below M g f
  have dr : DefRel M R := by
    apply D.binary;unfold R;repeat' first | apply belowD | foStep
  obtain ⟨r,k,e⟩ := binarySet c dr
  have eq (x y) (hx : M.mem x c) (hy : M.mem y c) :
      M.atPair r x y ↔ Below M (M.app p y) (M.app p x) := by
    rw [e x y hx hy]
    constructor
    · rintro ⟨_,_,u,v,h⟩
      rwa [(val (graph m) u).2,(val (graph m) v).2] at h
    exact fun h => ⟨_,_,(m.2 _ hx).2,(m.2 _ hy).2,h⟩
  have serial (x) (hx : M.mem x c) : ∃ y, M.mem y c ∧ M.atPair r x y := by
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨_,(m.2 _ hx).1,fun g hg l => ?_⟩
    obtain ⟨y,hy,rfl⟩ := o _ hg
    exact no ⟨_,hy,(eq x y hx hy).mpr l⟩
  obtain ⟨x,hx⟩ := cantorPoint hc
  obtain ⟨t,mt,_,step⟩ := dc c r (fun _ => cantorBaire hc) k serial x hx
  obtain ⟨s,ms,v⟩ := compose mt m
  refine ⟨_,ms,fun i hi => ?_⟩
  have h := z.infinity.1.2 _ hi
  rw [v _ h,v _ hi]
  exact (eq _ _ (mt.2 _ hi).1 (mt.2 _ h).1).mp (step i hi)

theorem minimumOfRealImage (ad : AD M) (dc : DCR M) (hc : Cantor M c)
    (hd : Degrees M d) (family : Family M d a) (small : RealImage M c a)
    (ne : a ≠ M.empty) : ∃ f, Minimum M a f := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,m,u⟩ := descending dc hc small ne no
  exact noDescending ad hd (graph m) (fun _ h => family _ (m.2 _ h).1) u

/-- An actual full product with arbitrary ordinal codomain. -/
def ProductOf (M : Sets.{u}) (d k p : M.obj) :=
  M.Ordinal k ∧ ∀ f, M.mem f p ↔ M.Map f d k

theorem productOf (d : M.obj) (o : M.Ordinal k) : ∃ p, ProductOf M d k p := by
  obtain ⟨_,h⟩ := powerMaps d k
  exact ⟨_,o,h⟩

omit z in
theorem ProductOf.family (h : ProductOf M d k p) : Family M d p :=
  fun _ e => repOfMap h.1 ((h.2 _).mp e)

omit z in
theorem Family.sub (h : Family M d p) (l : M.sub a p) : Family M d a :=
  fun _ e => h _ (l _ e)

end IU611.Martin
