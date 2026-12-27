import IU611Projection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Flip (M : Sets.{u}) (o : Bool) (p x y : M.obj) :=
  if o then M.atPair p y x else M.atPair p x y

variable {o : Bool}

theorem flipD {p x y : α → M.obj} (hp : E.V p) (hx : E.V x) (hy : E.V y) :
    L.D E (fun i => Flip M o (p i) (x i) (y i)) := by
  cases o <;> simp [Flip] <;> repeat' foStep

theorem flipPure {E : Frame M α} {p x y : α → M.obj} (hp : Var E p) (hx : Var E x) (hy : Var E y) :
    Pure E (fun i => Flip M o (p i) (x i) (y i)) := by
  cases o <;> simp [Flip] <;> repeat' pureStep

omit z in
theorem Flip.sub (h : Flip M o p x y) (e : M.sub p q) : Flip M o q x y := by
  cases o <;> exact e _ h

omit z in
theorem Flip.rev (h : Flip M o p x y) : Flip M (!o) p y x := by cases o <;> exact h

def Partners (M : Sets.{u}) [ZF M] (c r u p b : M.obj) :=
  ∀ t, M.mem t b ↔ ∃ x y, t = M.ordered x y ∧ M.mem x p ∧ M.mem y p ∧ Twin M c r u x y

theorem partnersExist (hc : Cantor M c) (op : OD M u u p) (od : OD M u u r) :
    ∃ b, Partners M c r u p b ∧ OD M u u b := by
  obtain ⟨v,prod⟩ := productExists p p
  obtain ⟨b,bh⟩ := separate v (P:=fun t =>
    ∃ x y, t = M.ordered x y ∧ M.mem x p ∧ M.mem y p ∧ Twin M c r u x y)
    (by unfold Twin Invariant;repeat' first | apply L.D.relativeOD | foStep)
  have h : Partners M c r u p b := fun _ => (bh _).trans (and_iff_right_of_imp
    fun ⟨_,_,e,x,y,_⟩ => (prod _).mpr ⟨_,_,x,y,e⟩)
  refine ⟨_,h,?_⟩
  apply odFromThree (orderedOD (cantorOD u hc) od) (leftOD u u) op
    (P:=fun k u p b => ∃ c r, k = M.ordered c r ∧ Partners M c r u p b)
  · intro α E K U P B hk hu hp hb
    unfold Partners Twin Invariant
    repeat' first | apply odD | pureStep
  intro w
  refine ⟨?_,fun e => ⟨_,_,rfl,e.symm ▸ h⟩⟩
  rintro ⟨_,_,e,k⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp e
  exact z.ext _ _ (fun _ => (k _).trans (h _).symm)

theorem Partners.pairs (h : Partners M c r u p b) : Pairs M c b := by
  intro i hi
  obtain ⟨_,_,e,_,_,x⟩ := (h _).mp hi
  exact ⟨_,_,x.1,x.2.1,e⟩

theorem Partners.edge (h : Partners M c r u p b) (k : M.atPair b x y) :
    M.mem x p ∧ M.mem y p ∧ Twin M c r u x y := by
  obtain ⟨_,_,e,m⟩ := (h _).mp k
  obtain ⟨rfl,rfl⟩ := orderedEq.mp e
  exact m

theorem twinReverse (e : EquivalenceOn M c r) (h : Twin M c r u x y) : Twin M c r u y x :=
  ⟨h.2.1,h.1,fun l => h.2.2.1 (e.2.2.1 _ _ h.2.1 h.1 l),
    fun _ a b => (h.2.2.2 _ a b).symm⟩

theorem Partners.orient (h : Partners M c r u p b) (e : EquivalenceOn M c r)
    (k : Flip M o b x y) : M.mem x p ∧ M.mem y p ∧ Twin M c r u x y := by
  cases o
  · exact h.edge k
  obtain ⟨a,b,l⟩ := h.edge (show M.atPair _ _ _ from k)
  exact ⟨b,a,twinReverse e l⟩

def Side (M : Sets.{u}) (o : Bool) (i a : M.obj) :=
  ∀ x, M.mem x a ↔ ∃ y, Flip M o i x y

end IU611.Fusion
