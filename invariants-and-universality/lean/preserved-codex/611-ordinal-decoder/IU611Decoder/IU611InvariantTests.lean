import IU611NaturalUniverse

/-! Canonical OD invariant tests. No choice is used to index the family
and no separating family is assumed. Every parameter yields either an
actual separating family or two distinct classes with the same tests. -/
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

def Invariant (M : Sets.{u}) (c r a : M.obj) :=
  M.sub a c ∧ a ≠ M.empty ∧ ∀ x y, M.mem x c → M.mem y c → M.atPair r x y →
    (M.mem x a ↔ M.mem y a)

def Tests (M : Sets.{u}) [ZF M] (c r u t : M.obj) :=
  ∀ a, M.mem a t ↔ Invariant M c r a ∧ RelativeOD M u u a

def Twin (M : Sets.{u}) [ZF M] (c r u x y : M.obj) :=
  M.mem x c ∧ M.mem y c ∧ ¬ M.atPair r x y ∧
  ∀ a, Invariant M c r a → RelativeOD M u u a → (M.mem x a ↔ M.mem y a)

theorem testsExist (c r u : M.obj) : ∃ t, Tests M c r u t := by
  obtain ⟨t,h⟩ := separate (M.power c) (P:=fun a => Invariant M c r a ∧ RelativeOD M u u a)
    (by unfold Invariant;repeat' first | apply D.relativeOD | foStep)
  exact ⟨_,fun a => (h a).trans (and_iff_right_of_imp fun k => (z.power_spec ..).mpr k.1.1)⟩

theorem testEnumeration (h : Tests M c r u t) :
    ∃ d f, M.Ordinal d ∧ M.Map f d t ∧ M.Onto f d t := by
  obtain ⟨g,e⟩ := indexTableExists u u t
  obtain ⟨d,o,k,_,l⟩ := e
  obtain ⟨b,hb⟩ := separate d
    (P:=fun i => ∃ x, M.mem x t ∧ EvalOD M u u i x)
    (by repeat' first | apply D.evalOD | foStep)
  obtain ⟨v,hv,q⟩ := makeGraph (P:=EvalOD M u u)
    (by apply D.binary;apply D.evalOD <;> fo) (fun _ hi => ((hb _).mp hi).2)
    (fun _ _ _ _ _ _ m n => m.functional n)
  have onto : M.Onto v b t := by
    intro x hx
    obtain ⟨i,hi,p⟩ := k _ hx ((h _).mp hx).2
    have m := (hb _).mpr ⟨hi,_,hx,p⟩
    exact ⟨_,m,(q _ m).functional p⟩
  obtain ⟨a,w,oa,mw,inj,ow⟩ := rankSubset (b:=b) o (fun _ y => ((hb _).mp y).1)
  obtain ⟨p,hp,pv⟩ := makeGraph (P:=fun i y => ∃ x, M.atPair w x i ∧ M.atPair v x y)
    (a:=a) (b:=t) (by apply D.binary;fo) (by
      intro i hi
      obtain ⟨_,hx,rfl⟩ := ow _ hi
      exact ⟨_,(hv.2 _ hx).1,_,(mw.2 _ hx).2,(hv.2 _ hx).2⟩)
    (by
      rintro i _ y z _ _ ⟨_,r,l⟩ ⟨_,s,n⟩
      obtain rfl := inj _ _ (val (graph mw) r).1 (val (graph mw) s).1
        ((val (graph mw) r).2.symm.trans (val (graph mw) s).2)
      exact (val (graph hv) l).2.trans (val (graph hv) n).2.symm)
  refine ⟨_,_,oa,hp,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := onto _ hy
  obtain ⟨_,r,n⟩ := pv _ (mw.2 _ hx).1
  obtain rfl := inj _ _ hx (val (graph mw) r).1 (val (graph mw) r).2
  exact ⟨_,(mw.2 _ hx).1,(val (graph hv) n).2⟩

theorem invariantTests (c r u : M.obj) :
    (∃ d f, Separates M c r d f ∧ ∀ i, M.mem i d → RelativeOD M u u (M.app f i)) ∨
      ∃ x y, Twin M c r u x y := by
  by_cases bad : ∃ x y, Twin M c r u x y
  · exact .inr bad
  obtain ⟨t,h⟩ := testsExist c r u
  obtain ⟨d,f,o,m,p⟩ := testEnumeration h
  have e (i) (hi : M.mem i d) := (h _).mp (m.2 i hi).1
  refine .inl ⟨_,_,⟨o,⟨m.1,fun i hi => ⟨(z.power_spec ..).mpr (e _ hi).1.1,(m.2 _ hi).2⟩⟩,
    fun _ hi => (e _ hi).1.2.1,?_⟩,fun _ hi => (e _ hi).2⟩
  intro x y hx hy
  refine ⟨fun g i hi => (e _ hi).1.2.2 _ _ hx hy g,fun k => ?_⟩
  apply Classical.byContradiction
  intro ne
  apply bad
  refine ⟨_,_,hx,hy,ne,fun a l q => ?_⟩
  obtain ⟨_,hi,rfl⟩ := p _ ((h _).mpr ⟨l,q⟩)
  exact k _ hi

end IU611.L
