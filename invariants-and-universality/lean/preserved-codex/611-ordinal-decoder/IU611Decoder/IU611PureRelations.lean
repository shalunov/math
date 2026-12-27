import IU611PureBorel

/-! Real-coded binary relations and the collapse at a distinguished real. Only the actual ordinal-set parameter and logical variables are free. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} [z : ZF M]
variable {E : Frame M α}

def DescribesRelation (M : Sets.{u}) (u c r : M.obj) :=
  ∀ t, M.mem t r ↔ ∃ x y w, M.mem x c ∧ M.mem y c ∧ t = M.ordered x y ∧
    Zip M x y w ∧ AcceptFormula M u w

def AtRoot (M : Sets.{u}) (u a : M.obj) :=
  ∃ p q x c r f, Ordinals M p ∧ Tag M p q u ∧ Archive M q x ∧ Cantor M c ∧
    DescribesRelation M p c r ∧ Fold M c r f ∧ M.atPair f x a

theorem Pure.describesRelation {u c r : α → M.obj}
    (hu : Var E u) (hc : Var E c) (hr : Var E r) :
    Pure E (fun x => DescribesRelation M (u x) (c x) (r x)) := by
  unfold DescribesRelation
  repeat' first | apply Pure.zip | apply Pure.accept | pureStep

theorem Pure.atRoot {u a : α → M.obj} (hu : Var E u) (ha : Var E a) :
    Pure E (fun x => AtRoot M (u x) (a x)) := by
  unfold AtRoot Ordinals Cantor
  repeat' first | apply Pure.tag | apply Pure.archive | apply Pure.describesRelation
                | apply Pure.fold | pureStep

variable {c r u a b x y : M.obj}

theorem describesRelation (ad : ADPlus M) (hc : Cantor M c) (hr : Square M r c) :
    ∃ u, Ordinals M u ∧ DescribesRelation M u c r := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨a,ha⟩ := separate b
    (P:=fun w => ∃ x y, M.mem x c ∧ M.mem y c ∧ Zip M x y w ∧ M.atPair r x y)
    (by repeat' first | apply D.zip | foStep)
  obtain ⟨d,t,l,f,n,k⟩ := ad.borel a (fun _ hx => (hb _).mp ((ha _).mp hx).1)
  have code : CodeFor M a d t l f n := k
  obtain ⟨u,ou,g⟩ := treeParameterExists k.1
  refine ⟨_,ou,fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨_,_,hx,hy,rfl⟩ := hr _ hp
    obtain ⟨w,q⟩ := zipExists ((hc _).mp hx) ((hc _).mp hy)
    exact ⟨_,_,_,hx,hy,rfl,q,(code.formula g q.1).mpr
      ((ha _).mpr ⟨(hb _).mpr q.1,_,_,hx,hy,q,hp⟩)⟩
  rintro ⟨_,_,_,hx,hy,rfl,q,p⟩
  obtain ⟨_,_,_,i,j,l,h⟩ := (ha _).mp ((code.formula g q.1).mp p)
  obtain ⟨rfl,rfl⟩ := q.inj l ((hc _).mp hx) ((hc _).mp hy) ((hc _).mp i) ((hc _).mp j)
  exact h

theorem AtRoot.unique (h : AtRoot M u a) (k : AtRoot M u b) : a = b := by
  obtain ⟨_,_,_,_,_,_,o,t,r,c,p,f,e⟩ := h
  obtain ⟨_,_,_,_,_,_,o',t',r',c',p',f',e'⟩ := k
  obtain ⟨rfl,rfl⟩ := t.inj t' o r.1 o' r'.1
  obtain rfl := r.unique r'
  obtain rfl := z.ext _ _ (fun x => (c x).trans (c' x).symm)
  obtain rfl := z.ext _ _ (fun x => (p x).trans (p' x).symm)
  obtain rfl := foldUnique f.wf f f'
  exact (val f.1 e).2.trans (val f.1 e').2.symm

theorem AtRoot.od (h : AtRoot M u a) : RelativeOD M u u a := by
  have d : Pure (Frame.fixed M u) (AtRoot M u) :=
    Pure.atRoot (u:=fun _ => u) (a:=id) ⟨1,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
  exact reflectOD d (fun y => ⟨fun k => k.unique h,fun e => e.symm ▸ h⟩)

end IU611.L
