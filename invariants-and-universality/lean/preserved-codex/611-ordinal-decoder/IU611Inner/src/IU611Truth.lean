import IU611Stacks

/-! Set-sized proof tables for Tarski satisfaction. Each entry is a pair
of a formula code and its truth set of internal assignments. Derivability
is the least closure inside a witness table. No quantification over
external formula codes occurs in the class of definable sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k : M.obj}

def Node (M : Sets.{u}) (p tag i j : M.obj) :=
  ∃ u, u = M.ordered i j ∧ p = M.ordered tag u

def Atom (M : Sets.{u}) (b p v : M.obj) :=
  (p = M.empty ∧ v = M.empty) ∨
  ∃ i j, M.mem i M.omega ∧ M.mem j M.omega ∧
    ((Node M p M.empty i j ∧ ∀ s, M.mem s v ↔ M.mem s b ∧
      ∃ x, M.atPair s i x ∧ M.atPair s j x) ∨
     (Node M p M.one i j ∧ ∀ s, M.mem s v ↔ M.mem s b ∧
      ∃ x y, M.atPair s i x ∧ M.atPair s j y ∧ M.mem x y))

def Impl (M : Sets.{u}) (b p v q w k h : M.obj) :=
  Node M p M.two q k ∧ ∀ s, M.mem s v ↔ M.mem s b ∧ (M.mem s w → M.mem s h)

def ForallN (M : Sets.{u}) (a b p v q w : M.obj) :=
  Node M p (M.succ M.two) q q ∧ ∀ s, M.mem s v ↔ M.mem s b ∧
    ∀ x, M.mem x a → ∀ t, M.mem t b → Pushes M x s t → M.mem t w

def Step (M : Sets.{u}) (a b u p v : M.obj) :=
  Atom M b p v ∨
  (∃ q w k h, M.atPair u q w ∧ M.atPair u k h ∧ Impl M b p v q w k h) ∨
  (∃ q w, M.atPair u q w ∧ ForallN M a b p v q w)

def ClosedIn (M : Sets.{u}) (a b t u : M.obj) :=
  ∀ p v, M.atPair t p v → Step M a b u p v → M.atPair u p v

def Derives (M : Sets.{u}) (a b p v : M.obj) :=
  ∃ t, M.atPair t p v ∧ ∀ u, M.sub u t → ClosedIn M a b t u → M.atPair u p v

theorem D.node {p t i j : α → M.obj} (hp : E.V p) (ht : E.V t) (hi : E.V i) (hj : E.V j) :
    D E (fun x => Node M (p x) (t x) (i x) (j x)) := by unfold Node;fo

theorem D.atom {b p v : α → M.obj} (hb : E.V b) (hp : E.V p) (hv : E.V v) :
    D E (fun x => Atom M (b x) (p x) (v x)) := by
  unfold Atom
  repeat' first | apply D.node | stackStep

theorem D.impl {b p v q w k h : α → M.obj} (hb : E.V b) (hp : E.V p) (hv : E.V v)
    (hq : E.V q) (hw : E.V w) (hk : E.V k) (hh : E.V h) :
    D E (fun x => Impl M (b x) (p x) (v x) (q x) (w x) (k x) (h x)) := by
  unfold Impl
  repeat' first | apply D.node | stackStep

theorem D.forallN {a b p v q w : α → M.obj} (ha : E.V a) (hb : E.V b) (hp : E.V p)
    (hv : E.V v) (hq : E.V q) (hw : E.V w) :
    D E (fun x => ForallN M (a x) (b x) (p x) (v x) (q x) (w x)) := by
  unfold ForallN
  repeat' first | apply D.node | stackStep

theorem D.step {a b u p v : α → M.obj} (ha : E.V a) (hb : E.V b) (hu : E.V u)
    (hp : E.V p) (hv : E.V v) :
    D E (fun x => Step M (a x) (b x) (u x) (p x) (v x)) := by
  unfold Step
  repeat' first | apply D.atom | apply D.impl | apply D.forallN | stackStep

theorem D.derives {a b p v : α → M.obj} (ha : E.V a) (hb : E.V b)
    (hp : E.V p) (hv : E.V v) :
    D E (fun x => Derives M (a x) (b x) (p x) (v x)) := by
  unfold Derives ClosedIn
  repeat' first | apply D.step | stackStep

def join (M : Sets.{u}) (x y : M.obj) := M.sUnion (M.pair x y)
def adjoin (M : Sets.{u}) (x a : M.obj) := join M a (M.singleton x)

@[simp] theorem joinH : M.mem x (join M a b) ↔ M.mem x a ∨ M.mem x b := joinMem
@[simp] theorem adjoinH : M.mem x (adjoin M y a) ↔ M.mem x a ∨ x = y := by
  rw [adjoin,joinH,single]

omit z in
theorem stepMono (sub : M.sub c d) (s : Step M a b c p v) : Step M a b d p v := by
  rcases s with h|⟨q,w,k,h,hq,hk,hi⟩|⟨q,w,hq,ha⟩
  · exact .inl h
  · exact .inr (.inl ⟨q,w,k,h,sub _ hq,sub _ hk,hi⟩)
  exact .inr (.inr ⟨q,w,sub _ hq,ha⟩)

theorem subproof {u : M.obj} (hs : M.sub d t)
    (h : ∀ u, M.sub u d → ClosedIn M a b d u → M.atPair u p v)
    (cl : ClosedIn M a b t u) : M.atPair u p v := by
  obtain ⟨r,hr⟩ := separate d (P := fun i => M.mem i u) (by fo)
  have k : ClosedIn M a b d r := by
    intro q w hq hw
    exact (hr _).mpr ⟨hq,cl q w (hs _ hq) (stepMono (fun i hi => ((hr i).mp hi).2) hw)⟩
  exact ((hr _).mp (h _ (fun i hi => ((hr i).mp hi).1) k)).2

theorem derivesAtom (h : Atom M b p v) : Derives M a b p v := by
  have e : M.atPair (M.singleton (M.ordered p v)) p v := single.mpr rfl
  exact ⟨_,e,fun _ _ hu => hu _ _ e (.inl h)⟩

theorem derivesImpl (hq : Derives M a b q w) (hk : Derives M a b k h)
    (s : Impl M b p v q w k h) : Derives M a b p v := by
  obtain ⟨c,_,hc⟩ := hq
  obtain ⟨d,_,hd⟩ := hk
  let t := adjoin M (M.ordered p v) (join M c d)
  have e : M.atPair t p v := adjoinH.mpr (.inr rfl)
  refine ⟨t,e,fun u _ cl => cl _ _ e (.inr (.inl ⟨q,w,k,h,?_,?_,s⟩))⟩
  · exact subproof (fun _ hi => adjoinH.mpr (.inl (joinH.mpr (.inl hi)))) hc cl
  exact subproof (fun _ hi => adjoinH.mpr (.inl (joinH.mpr (.inr hi)))) hd cl

theorem derivesAll (hq : Derives M a b q w) (s : ForallN M a b p v q w) :
    Derives M a b p v := by
  obtain ⟨c,_,hc⟩ := hq
  let t := adjoin M (M.ordered p v) c
  have e : M.atPair t p v := adjoinH.mpr (.inr rfl)
  exact ⟨t,e,fun u _ cl => cl _ _ e
    (.inr (.inr ⟨q,w,subproof (fun _ hi => adjoinH.mpr (.inl hi)) hc cl,s⟩))⟩

end IU611.L
