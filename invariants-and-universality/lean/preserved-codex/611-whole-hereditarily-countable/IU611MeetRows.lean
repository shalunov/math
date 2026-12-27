import IU611RowSplit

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

def CrossHit (M : Sets.{u}) (n p q d : M.obj) :=
  ∀ i j, M.sub i n → M.sub j n →
    ∃ v, M.mem v d ∧ ∀ f g x y, M.mem f p → M.mem g q → M.atPair f i x →
      M.atPair g j y → M.atPair v x y

def JointHit (M : Sets.{u}) (n p d : M.obj) :=
  ∀ i j, M.sub i n → M.sub j n → ∃ v, M.mem v d ∧ InsideJoint M p i j v

theorem World.fork (k : World M c r a u s g b t) (hn : M.mem n M.omega)
    (dense : Dense M g d) (hp : Stage M r a u n p) :
    ∃ v w, Stage M r a u n v ∧ Stage M r a u n w ∧ M.sub v p ∧ M.sub w p ∧
      RowLink M r v w ∧ CrossHit M n v w d := by
  obtain ⟨v,st⟩ := stagesExist (M:=M) r a u n
  obtain ⟨h,l⟩ := splitsExist r v
  obtain ⟨b',pr⟩ := productExists p p
  obtain ⟨_,m,_⟩ := z.foundation p hp.1
  have top := (l _).mpr ⟨_,_,(st _).mpr hp,(st _).mpr hp,⟨_,_,m,m,(hp.2.2 _ m).2⟩,pr⟩
  obtain ⟨_,hq,sub,w⟩ := finiteSquare hn
    (P:=fun i j q => ∃ y, M.mem y d ∧ Projects M q i j y)
    (by intro α E I J Q i j q;unfold Projects;repeat' foStep)
    (fun _ _ _ _ _ _ _ _ h ⟨_,a,b⟩ => ⟨_,a,fun _ _ _ _ m => b _ _ _ _ (h _ m)⟩)
    (fun _ _ _ i j => k.refineSplit hn st l dense i j) top
  obtain ⟨p',q',m,n',c,prod⟩ := (l _).mp hq
  have d' := c
  obtain ⟨_,_,e,f,_⟩ := d'
  obtain ⟨ps,qs⟩ := unproduct pr prod sub e f
  refine ⟨_,_,(st _).mp m,(st _).mp n',ps,qs,c,?_⟩
  intro i j hi hj
  obtain ⟨_,v,r⟩ := w _ _ hi hj
  exact ⟨_,v,fun _ _ _ _ a b => r _ _ _ _ ((productPair prod).mpr ⟨a,b⟩)⟩

theorem World.makeJoint (k : World M c r a u s g b t) (hn : M.mem n M.omega)
    (dense : Dense M t d) (hp : Stage M r a u n p) :
    ∃ q, Stage M r a u n q ∧ M.sub q p ∧ JointHit M n q d := by
  obtain ⟨v,st⟩ := stagesExist (M:=M) r a u n
  have step (i j w) (hi : M.sub i n) (hj : M.sub j n) (hw : M.mem w v) :
      ∃ q, M.mem q v ∧ M.sub q w ∧ ∃ x, M.mem x d ∧ InsideJoint M q i j x := by
    have s := (st _).mp hw
    obtain ⟨_,u,l⟩ := jointExists s hn hi hj k.prod k.pair
    obtain ⟨x,m,sub⟩ := dense.2 _ u
    obtain ⟨_,k',od⟩ := (k.pair _).mp (dense.1 _ m)
    obtain ⟨_,e,_⟩ := z.foundation x k'
    obtain ⟨_,_,_,p,f,g,rfl⟩ := (l _).mp (sub _ e)
    obtain ⟨_,h,t,b⟩ := restrictJoint s hn hi hj od p f g e
    exact ⟨_,(st _).mpr h,t,_,m,b⟩
  obtain ⟨_,l,m,e⟩ := finiteSquare hn
    (P:=fun i j w => ∃ x, M.mem x d ∧ InsideJoint M w i j x)
    (by intro α E I J W i j w;unfold InsideJoint;repeat' foStep)
    (fun _ _ _ _ _ _ _ _ h ⟨_,a,b⟩ => ⟨_,a,fun _ _ _ m => b _ _ _ (h _ m)⟩)
    step ((st _).mpr hp)
  exact ⟨_,(st _).mp l,m,e⟩

end IU611.Fusion
