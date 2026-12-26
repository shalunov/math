import IU4102TowerRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

inductive Field
  | codes | relation | quotient

def Field.pick {A : Type u} : Field → A → A → A → A
  | .codes, c, _, _ => c
  | .relation, _, e, _ => e
  | .quotient, _, _, q => q

def StageField (F i v : V) (k : Field) : Prop :=
  ∃ x C E Q, val F i x ∧ rule x C E Q ∧ v = k.pick C E Q

def stageFieldF (F i v : Nat) (k : Field) : IU4102.F :=
  ex (ex (ex (ex (both (valF (F+4) (i+4) 3)
    (both (ruleF 3 2 1 0) (.eq (v+4) (k.pick 2 1 0)))))))

theorem stageFieldS (s : Nat → V) (F i v : Nat) (k : Field) :
    sat (stageFieldF F i v k) s ↔ StageField (s F) (s i) (s v) k := by
  cases k <;> simp only [stageFieldF,StageField,Field.pick,exS,andS,valS,ruleS,sat,push]

def StageHistory (F b : V) : Prop :=
  fam F (el b) ∧ ∀ i x, val F i x → ∃ c e q, rule x c e q

def Projection (F b P : V) (k : Field) : Prop :=
  fam P (el b) ∧ ∀ i v, val P i v ↔ i ∈ b ∧ StageField F i v k

def projectionF (F b P : Nat) (k : Field) : IU4102.F :=
  both (rankFamF b P) (.all (.all (iffF (valF (P+2) 1 0)
    (both (.mem 1 (b+2)) (stageFieldF (F+2) 1 0 k)))))

theorem projectionS (s : Nat → V) (F b P : Nat) (k : Field) :
    sat (projectionF F b P k) s ↔ Projection (s F) (s b) (s P) k := by
  simp only [projectionF,Projection,andS,rankFamS,sat,iffS,valS,stageFieldS,push]

theorem ruleInj {x A B C A' B' C' : V} (u : rule x A B C) (v : rule x A' B' C') :
    A = A' ∧ B = B' ∧ C = C' := by
  obtain ⟨r,br,ar⟩ := u
  obtain ⟨s,bs,as'⟩ := v
  obtain ⟨e,rfl⟩ := pairInj ar as'
  have h := pairInj br bs
  exact ⟨e,h.1,h.2⟩

theorem projectionExists (H : ZF V) {F b : V} (h : StageHistory F b) (k : Field) :
    ∃ P, Projection F b P k := by
  exact makeGraph (A := el b) (B := fun _ => True) H
    ⟨b,fun _ => Iff.rfl⟩ (fun i v => StageField F i v k)
    (ex (both (pairF 1 2 0) (stageFieldF 3 2 0 k)))
    (fun _ => F) (by intros; simp only [exS,andS,pairS,stageFieldS,push])
    (fun _ _ _ _ => trivial) (by
      intro i hi
      obtain ⟨x,hx⟩ := total h.1 hi
      obtain ⟨c,e,q,rx⟩ := h.2 i x hx
      refine ⟨k.pick c e q,fun v => ⟨?_,fun eq => ⟨x,c,e,q,hx,rx,eq⟩⟩⟩
      rintro ⟨x',c',e',q',hx',rx',eq⟩
      have e' := unique h.1 hx' hx
      subst x'
      obtain ⟨rfl,rfl,rfl⟩ := ruleInj rx rx'
      exact eq)

theorem graphValUnique (H : ZF V) {A B D : V → Prop} {f g : V}
    (hf : graph f A B) (hg : graph g A D) (e : ∀ i x, val f i x ↔ val g i x) :
    f = g := by
  apply ext H; intro p
  constructor
  · intro h
    obtain ⟨i,x,_,_,k⟩ := hf.1 p h
    obtain ⟨t,ht,kt⟩ := (e i x).mp ⟨p,h,k⟩
    exact (pairEq H kt k) ▸ ht
  · intro h
    obtain ⟨i,x,_,_,k⟩ := hg.1 p h
    obtain ⟨t,ht,kt⟩ := (e i x).mpr ⟨p,h,k⟩
    exact (pairEq H kt k) ▸ ht

theorem projectionUnique (H : ZF V) {F b P R : V} {k : Field}
    (p : Projection F b P k) (r : Projection F b R k) : P = R :=
  graphValUnique H p.1 r.1 fun i v => (p.2 i v).trans (r.2 i v).symm

/-- One actual tower stage, prior rows read from the actual earlier triple graph. -/
def TowerStep (w L i f x : V) : Prop :=
  ∃ C E c e q, Projection f i C .codes ∧ Projection f i E .relation ∧
    CodeSet w L C i c ∧ RelSet L E i c e ∧ QuotSet i c e q ∧ rule x c e q

def towerStepF (w L i f x : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <|
  both (projectionF (f+5) (i+5) 4 .codes) <|
  both (projectionF (f+5) (i+5) 3 .relation) <|
  both (codeSetF (w+5) (L+5) 4 (i+5) 2) <|
  both (relSetF (L+5) 3 (i+5) 2 1) <|
  both (quotSetF (i+5) 2 1 0) (ruleF (x+5) 2 1 0)

theorem towerStepS (s : Nat → V) (w L i f x : Nat) :
    sat (towerStepF w L i f x) s ↔ TowerStep (s w) (s L) (s i) (s f) (s x) := by
  simp only [towerStepF,TowerStep,exS,andS,projectionS,codeSetS,relSetS,quotSetS,ruleS,push]

def towerProgram : F := towerStepF 3 4 1 2 0

theorem towerProgramRead (s : Nat → V) (i f x : V) :
    FuncStep towerProgram s i f x ↔ TowerStep (s 0) (s 1) i f x := by
  simp only [FuncStep,towerProgram,towerStepS,push]

theorem towerHistory {w L i f : V} (h : RecGraph towerProgram (push w fun _ => L) i f) :
    StageHistory f i := by
  refine ⟨h.1,?_⟩
  intro j x jx
  obtain ⟨r,_,t⟩ := h.2 j x (typed h.1 jx).1 jx
  obtain ⟨C,E,c,e,q,_,_,_,_,_,rul⟩ := (towerProgramRead (push w fun _ => L) j r x).mp t
  exact ⟨c,e,q,rul⟩

theorem towerStepUnique (H : ZF V) {w a L i f : V} (hw : omega w)
    (lad : ladder w a L) (h : StageHistory f i) :
    ∃ x, ∀ y, TowerStep w L i f y ↔ y = x := by
  obtain ⟨C,pC⟩ := projectionExists H h .codes
  obtain ⟨E,pE⟩ := projectionExists H h .relation
  obtain ⟨c,cC⟩ := codeSetExists (C := C) (i := i) H hw lad
  obtain ⟨e,eE⟩ := relSetExists H L E i c
  obtain ⟨q,qQ⟩ := quotSetExists H i c e
  obtain ⟨z,zp⟩ := pairExists H e q
  obtain ⟨x,xp⟩ := pairExists H c z
  have w' : TowerStep w L i f x := ⟨C,E,c,e,q,pC,pE,cC,eE,qQ,z,zp,xp⟩
  refine ⟨x,fun y => ⟨?_,fun eq => eq.symm ▸ w'⟩⟩
  rintro ⟨C',E',c',e',q',pC',pE',cC',eE',qQ',z',zp',xp'⟩
  have eqC := projectionUnique H pC' pC
  have eqE := projectionUnique H pE' pE
  subst C'
  subst E'
  have ec := ext H (fun t => (cC' t).trans (cC t).symm)
  subst c'
  have ee := ext H (fun t => (eE' t).trans (eE t).symm)
  subst e'
  have eq := ext H (fun t => (qQ' t).trans (qQ t).symm)
  subst q'
  have ez := pairEq H zp' zp
  subst z'
  exact pairEq H xp' xp

theorem towerRecTotal (H : ZF V) {w a L b : V} (hw : omega w)
    (lad : ladder w a L) : RecTotal towerProgram (push w fun _ => L) b := by
  intro i f _ h
  obtain ⟨x,hx⟩ := towerStepUnique H hw lad (towerHistory h)
  exact ⟨x,fun y => (towerProgramRead (push w fun _ => L) i f y).trans (hx y)⟩

end IU4102.Native
