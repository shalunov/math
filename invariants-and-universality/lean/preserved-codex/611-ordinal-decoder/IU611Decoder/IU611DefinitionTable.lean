import IU611RelativeDefinitions

/-! A parameter-free native decoder for relative definitions. Its root
is the internally constructed table of all definitions up to the least
sufficient bound. It does not designate an enumeration or choose a code. -/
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

variable {u : M.obj}

def Registers (M : Sets.{u}) (r i x : M.obj) :=
  M.atPair r i x ∧ ∀ y, M.atPair r i y → y = x

def reader (M : Sets.{u}) [z : ZF M] : Native.Decoder M where
  reads := Registers M
  definable := by
    intro A E a i x ha hi hx
    apply IU622.D.and (IU622.V.atPair (Native.pureZF z) ha hi hx)
    apply IU622.D.all
    exact (IU622.V.atPair (Native.pureZF z) ha.up hi.up (IU622.last E)).imp
      ((IU622.last E).eq hx.up)
  functional := fun _ _ _ _ k h => h.2 _ k.1

def SufficesTo (M : Sets.{u}) [ZF M] (u a t d : M.obj) :=
  ∀ x, M.mem x t → RelativeOD M u a x → ∃ i, M.mem i d ∧ EvalOD M u a i x

def IndexTable (M : Sets.{u}) [ZF M] (u a t r : M.obj) :=
  ∃ d, M.Ordinal d ∧ SufficesTo M u a t d ∧ (∀ j, M.mem j d → ¬ SufficesTo M u a t j) ∧
    ∀ w, M.mem w r ↔ ∃ i x, w = M.ordered i x ∧ M.mem i d ∧ M.mem x t ∧ EvalOD M u a i x

theorem D.sufficesTo {u a t d : α → M.obj} (hu : E.V u) (ha : E.V a)
    (ht : E.V t) (hd : E.V d) :
    D E (fun x => SufficesTo M (u x) (a x) (t x) (d x)) := by
  unfold SufficesTo
  repeat' first | apply D.relativeOD | apply D.evalOD | foStep

theorem D.indexTable {u a t r : α → M.obj} (hu : E.V u) (ha : E.V a)
    (ht : E.V t) (hr : E.V r) :
    D E (fun x => IndexTable M (u x) (a x) (t x) (r x)) := by
  unfold IndexTable
  repeat' first | apply D.sufficesTo | apply D.evalOD | foStep

theorem sufficientOrdinal (u a t : M.obj) : ∃ d, M.Ordinal d ∧ SufficesTo M u a t d := by
  obtain ⟨b,hb⟩ := separate t (P:=RelativeOD M u a)
    (by apply D.relativeOD <;> fo)
  have defn : DefRel M (fun x i => EvalOD M u a i x) := by
    apply D.binary;apply D.evalOD <;> fo
  obtain ⟨d,od,k⟩ := collect b defn (fun x hx => ordinalDecoding.mp ((hb _).mp hx).2)
  refine ⟨_,succOrdinal od,fun x hx o => ?_⟩
  obtain ⟨i,s,h,e⟩ := k _ ((hb _).mpr ⟨hx,o⟩)
  exact ⟨_,succMem.mpr (Or.symm (ordinalSub h.1 od s)),e⟩

theorem indexTableExists (u a t : M.obj) : ∃ r, IndexTable M u a t r := by
  obtain ⟨d,hd,k,l⟩ := leastOrd (P:=SufficesTo M u a t)
    (by apply D.sufficesTo <;> fo) (sufficientOrdinal u a t)
  let P := fun w => ∃ i x, w = M.ordered i x ∧ M.mem i d ∧ M.mem x t ∧ EvalOD M u a i x
  obtain ⟨r,e⟩ := separate (rect M d t) (P:=P)
    (by unfold P;repeat' first | apply D.evalOD | foStep)
  refine ⟨_,_,hd,k,l,fun w => (e w).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,rfl,hi,hx,_⟩
  exact rectMem hi hx

theorem IndexTable.unique (h : IndexTable M u a t r) (g : IndexTable M u a t s) : r = s := by
  obtain ⟨_,o,k,l,e⟩ := h
  obtain ⟨_,p,n,m,f⟩ := g
  obtain rfl := leastUnique o p k n l m
  exact z.ext _ _ (fun w => (e w).trans (f w).symm)

theorem IndexTable.exact (h : IndexTable M u a t r) (hx : M.mem x t) :
    RelativeOD M u a x ↔ ∃ i, M.Ordinal i ∧ (reader M).reads r i x := by
  obtain ⟨d,o,k,_,e⟩ := h
  have lookup (i w) (l : M.atPair r i w) : EvalOD M u a i w := by
    obtain ⟨_,_,p,_,_,g⟩ := (e _).mp l
    obtain ⟨rfl,rfl⟩ := orderedEq.mp p
    exact g
  constructor
  · intro od
    obtain ⟨_,hi,m⟩ := k x hx od
    exact ⟨_,memberOrd o hi,(e _).mpr ⟨_,_,rfl,hi,hx,m⟩,fun _ q => (lookup _ _ q).functional m⟩
  rintro ⟨i,hi,p⟩
  exact ordinalDecoding.mpr ⟨_,hi,lookup _ _ p.1⟩

end IU611.L
