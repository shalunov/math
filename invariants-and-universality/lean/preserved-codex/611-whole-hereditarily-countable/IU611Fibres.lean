import IU611Levels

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

def Fibre (M : Sets.{u}) (p i d : M.obj) :=
  ∀ x, M.mem x d ↔ ∃ f, M.mem f p ∧ M.atPair f i x

def Joint (M : Sets.{u}) (p i j d : M.obj) :=
  ∀ t, M.mem t d ↔ ∃ f x y, M.mem f p ∧ M.atPair f i x ∧ M.atPair f j y ∧ t = M.ordered x y

theorem fibreExists (h : Stage M r a u n p) (hn : M.mem n M.omega) (hi : M.sub i n)
    (co : Conditions M u a s) : ∃ d, M.mem d s ∧ Fibre M p i d := by
  obtain ⟨d,k⟩ := separate a (P:=fun x => ∃ f, M.mem f p ∧ M.atPair f i x) (by repeat' foStep)
  have l : Fibre M p i d := fun x => (k _).trans (and_iff_right_of_imp
    fun ⟨_,m,e⟩ => (h.2.2 _ m).real e)
  obtain ⟨_,v,_⟩ := z.foundation _ h.1
  have e := (l _).mpr ⟨_,v,((h.2.2 _ v).entry hi).2⟩
  refine ⟨d,(co _).mpr ⟨fun _ w => ((k _).mp w).1,fun q => z.empty_spec _ (q ▸ e),?_⟩,l⟩
  apply odFromTwo h.2.1 (finiteOD u hn hi) (P:=Fibre M)
  · intro α E P I D hp hi hd;unfold Fibre;repeat' pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (l i).symm),fun eq => eq.symm ▸ l⟩

theorem jointExists (h : Stage M r a u n p) (hn : M.mem n M.omega)
    (hi : M.sub i n) (hj : M.sub j n) (prod : Product M a a b) (co : Conditions M u b t) :
    ∃ d, M.mem d t ∧ Joint M p i j d := by
  obtain ⟨d,k⟩ := separate b (P:=fun w => ∃ f x y,
    M.mem f p ∧ M.atPair f i x ∧ M.atPair f j y ∧ w = M.ordered x y) (by repeat' foStep)
  have l : Joint M p i j d := fun w => (k _).trans (and_iff_right_of_imp
    fun ⟨_,_,_,m,e,v,w⟩ => (prod _).mpr ⟨_,_,(h.2.2 _ m).real e,(h.2.2 _ m).real v,w⟩)
  obtain ⟨_,v,_⟩ := z.foundation _ h.1
  have e := (l _).mpr ⟨_,_,_,v,((h.2.2 _ v).entry hi).2,((h.2.2 _ v).entry hj).2,rfl⟩
  refine ⟨d,(co _).mpr ⟨fun _ w => ((k _).mp w).1,fun q => z.empty_spec _ (q ▸ e),?_⟩,l⟩
  apply odFromThree h.2.1 (finiteOD u hn hi) (finiteOD u hn hj) (P:=Joint M)
  · intro α E P I J D hp hi hj hd;unfold Joint;repeat' pureStep
  exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (l i).symm),fun eq => eq.symm ▸ l⟩

theorem restrictFibre (h : Stage M r a u n p) (hn : M.mem n M.omega)
    (hi : M.sub i n) (od : OD M u u d) (hf : M.mem f p)
    (fx : M.atPair f i x) (hx : M.mem x d) :
    ∃ q, Stage M r a u n q ∧ M.sub q p ∧ M.mem f q ∧
      ∀ g y, M.mem g q → M.atPair g i y → M.mem y d := by
  obtain ⟨q,k⟩ := separate p (P:=fun f => ∃ x, M.atPair f i x ∧ M.mem x d) (by repeat' foStep)
  have l := (k _).mpr ⟨hf,_,fx,hx⟩
  have sub : M.sub q p := fun _ v => ((k _).mp v).1
  refine ⟨q,h.restrict sub ?_ l,sub,l,?_⟩
  · apply odFromThree h.2.1 (finiteOD u hn hi) od
      (P:=fun p i d q => ∀ f, M.mem f q ↔ M.mem f p ∧ ∃ x, M.atPair f i x ∧ M.mem x d)
    · intro α E P I D Q hp hi hd hq;repeat' pureStep
    exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (k i).symm),fun eq => eq.symm ▸ k⟩
  intro g y m e
  obtain ⟨u,_,v,a⟩ := (k _).mp m
  have gr := graph (h.2.2 _ u).1
  rw [(val gr e).2,←(val gr v).2]
  exact a

def InsideJoint (M : Sets.{u}) (p i j v : M.obj) :=
  ∀ f x y, M.mem f p → M.atPair f i x → M.atPair f j y → M.atPair v x y

theorem restrictJoint (h : Stage M r a u n p) (hn : M.mem n M.omega)
    (hi : M.sub i n) (hj : M.sub j n) (od : OD M u u d) (hf : M.mem f p)
    (fx : M.atPair f i x) (fy : M.atPair f j y) (e : M.atPair d x y) :
    ∃ q, Stage M r a u n q ∧ M.sub q p ∧ InsideJoint M q i j d := by
  obtain ⟨q,k⟩ := separate p (P:=fun f => ∃ x y, M.atPair f i x ∧ M.atPair f j y ∧
    M.atPair d x y) (by repeat' foStep)
  have l := (k _).mpr ⟨hf,_,_,fx,fy,e⟩
  have sub : M.sub q p := fun _ v => ((k _).mp v).1
  refine ⟨q,h.restrict sub ?_ l,sub,?_⟩
  · apply odFromThree h.2.1 (orderedOD (finiteOD u hn hi) (finiteOD u hn hj)) od
      (P:=fun p w d q => ∃ i j, w = M.ordered i j ∧ ∀ f, M.mem f q ↔ M.mem f p ∧
        ∃ x y, M.atPair f i x ∧ M.atPair f j y ∧ M.atPair d x y)
    · intro α E P W D Q hp hw hd hq;repeat' pureStep
    intro v
    refine ⟨?_,fun eq => ⟨_,_,rfl,eq.symm ▸ k⟩⟩
    rintro ⟨_,_,e,w⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact z.ext _ _ (fun i => (w i).trans (k i).symm)
  intro g x y m vx vy
  obtain ⟨u,_,_,v,w,b⟩ := (k _).mp m
  have gr := graph (h.2.2 _ u).1
  rw [(val gr vx).2,(val gr vy).2,←(val gr v).2,←(val gr w).2]
  exact b

end IU611.Fusion
