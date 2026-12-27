import IU611Hull

/-! Relative ordinal definitions via satisfaction on V_β. Free coordinates
are the candidate, the two fixed parameters, and the internally finite
ordinal list. Unused entries repeat the first parameter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def Tail (M : Sets.{u}) (u n f s : M.obj) :=
  ∀ i, M.mem i M.omega → ((M.mem i n → ∀ y, M.atPair f i y → M.atPair s i y) ∧
    (¬ M.mem i n → M.atPair s i u))

def Realizes (M : Sets.{u}) (b v u a n f x : M.obj) :=
  ∃ s t w r, M.mem s b ∧ M.mem t b ∧ M.mem w b ∧ M.mem r b ∧
    Tail M u n f s ∧ Pushes M a s t ∧ Pushes M u t w ∧ Pushes M x w r ∧ M.mem r v

def DefinesAt (M : Sets.{u}) [ZF M] (u a i p n f x : M.obj) :=
  ∃ t b v, VStage M i t ∧ Stacks M t b ∧ Derives M t b p v ∧
    M.mem n M.omega ∧ OrdList M n f ∧ ∀ y, Realizes M b v u a n f y ↔ y = x

def RelativeOD (M : Sets.{u}) [ZF M] (u a x : M.obj) :=
  ∃ i p n f, DefinesAt M u a i p n f x

def Description (M : Sets.{u}) (i p n f q : M.obj) :=
  ∃ v w, v = M.ordered n f ∧ w = M.ordered p v ∧ q = M.ordered i w

def EvalOD (M : Sets.{u}) [ZF M] (u a j x : M.obj) :=
  ∃ q i p n f, Interpret M j q ∧ Description M i p n f q ∧ DefinesAt M u a i p n f x

theorem D.tail {u n f s : α → M.obj} (hu : E.V u) (hn : E.V n) (hf : E.V f) (hs : E.V s) :
    D E (fun z => Tail M (u z) (n z) (f z) (s z)) := by unfold Tail;fo

theorem D.realizes {b v u a n f x : α → M.obj} (hb : E.V b) (hv : E.V v) (hu : E.V u)
    (ha : E.V a) (hn : E.V n) (hf : E.V f) (hx : E.V x) :
    D E (fun z => Realizes M (b z) (v z) (u z) (a z) (n z) (f z) (x z)) := by
  unfold Realizes
  repeat' first | apply D.tail | stackStep

theorem D.definesAt {u a i p n f x : α → M.obj} (hu : E.V u) (ha : E.V a)
    (hi : E.V i) (hp : E.V p) (hn : E.V n) (hf : E.V f) (hx : E.V x) :
    D E (fun z => DefinesAt M (u z) (a z) (i z) (p z) (n z) (f z) (x z)) := by
  unfold DefinesAt
  repeat' first | apply D.realizes | apply D.ordList | apply D.vStage | apply D.derives | stackStep

theorem D.relativeOD {u a x : α → M.obj} (hu : E.V u) (ha : E.V a) (hx : E.V x) :
    D E (fun z => RelativeOD M (u z) (a z) (x z)) := by
  unfold RelativeOD
  repeat' first | apply D.definesAt | foStep

theorem D.evalOD {u a i x : α → M.obj} (hu : E.V u) (ha : E.V a) (hi : E.V i) (hx : E.V x) :
    D E (fun z => EvalOD M (u z) (a z) (i z) (x z)) := by
  unfold EvalOD Description
  repeat' first | apply D.definesAt | apply D.interpret | foStep

theorem DefinesAt.unique {u : M.obj} (h : DefinesAt M u a i p n f x)
    (k : DefinesAt M u a i p n f y) : x = y := by
  obtain ⟨_,_,_,l,s,t,_,_,e⟩ := h
  obtain ⟨_,_,_,r,w,v,_,_,g⟩ := k
  obtain rfl := l.unique r
  obtain rfl := z.ext _ _ (fun j => (s j).trans (w j).symm)
  obtain rfl := t.unique v
  exact (g x).mp ((e x).mpr rfl)

theorem EvalOD.functional {u : M.obj} (h : EvalOD M u a i x) (k : EvalOD M u a i y) : x = y := by
  obtain ⟨_,_,_,_,_,h,⟨_,_,rfl,rfl,rfl⟩,g⟩ := h
  obtain ⟨_,_,_,_,_,k,⟨_,_,rfl,rfl,rfl⟩,w⟩ := k
  obtain ⟨rfl,e⟩ := orderedEq.mp (h.unique k)
  obtain ⟨rfl,q⟩ := orderedEq.mp e
  obtain ⟨rfl,rfl⟩ := orderedEq.mp q
  exact g.unique w

theorem ordinalDecoding {u : M.obj} :
    RelativeOD M u a x ↔ ∃ i, M.Ordinal i ∧ EvalOD M u a i x := by
  constructor
  · rintro ⟨i,p,n,f,h⟩
    have coded : Expressible M (M.ordered i (M.ordered p (M.ordered n f))) := by
      obtain ⟨_,_,_,l,_,t,hn,hf,_⟩ := h
      exact (expressOrd l.1).ordered
        (t.express.ordered ((expressOrd (natOrdinal hn)).ordered (hf.express hn)))
    obtain ⟨_,oi,k⟩ := coded
    exact ⟨_,oi,_,_,_,_,_,k,⟨_,_,rfl,rfl,rfl⟩,h⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
  exact ⟨_,_,_,_,h⟩

end IU611.L
