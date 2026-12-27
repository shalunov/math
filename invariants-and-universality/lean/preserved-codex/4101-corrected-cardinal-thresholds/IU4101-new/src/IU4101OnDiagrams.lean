import IU4101BinarySelector
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- The same real coordinate plan, bank and address layout are used for
every pair of heights and every codomain. -/
structure Scene (w a L C E Q X B R D J z o I F₀ : V) : Prop where
  space : Raw w a L C E Q X B R
  boxes : RawOpen w a X B D J z o I
  charts : Bank w a J z o L C F₀

theorem sceneExists (H : ZF V) {w a : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q X B R D J z o I F₀, Scene w a L C E Q X B R D J z o I F₀ := by
  obtain ⟨L,C,E,Q,X,B,R,r⟩ := makeRaw H hw ad ha cnt
  obtain ⟨D,J,z,o,I,m⟩ := makeOpen H hw ad r
  obtain ⟨F₀,bank⟩ := bankExists H ha pa m.grid r.lad r.tw r.dom
  exact ⟨L,C,E,Q,X,B,R,D,J,z,o,I,F₀,r,m,bank⟩

theorem coordinates {w a L C E Q X B R D J z o I F₀ : V}
    (s : Scene w a L C E Q X B R D J z o I F₀) :
    (∃ W P A G K M U, Computed w a L W P C E A G K M X U R) ∧
    ∃ H₀ S l u v t, HasCoords w X B H₀ S l u v t := by
  obtain ⟨W,P,A,G,K,M,U,_,p,g,h,c,_⟩ := s.space.layout
  obtain ⟨H₀,S,l,u,v,t,_,b⟩ := s.space.coords
  exact ⟨⟨W,P,A,G,K,M,U,s.space.raw,p,g,h,c⟩,H₀,S,l,u,v,t,b⟩

def CutRelation (X Q C E R b c p S : V) :=
  graph p (el X) (row Q c) ∧ FullRelation X C c S ∧
  (∀ x y, val S x y ↔ ∃ A, val p x A ∧ y ∈ A) ∧
  ∀ x y u v, val S x u → val S y v → (meet R b x y ↔ rel E c u v)

def Chart (w C c F₀ J z o f Y T : V) :=
  val F₀ c f ∧ Iso C z c f ∧ (∀ y, y ∈ Y ↔ row C c y) ∧
  Basic w Y T ∧ Shows w J z o f T

def Circuit (w X D R b C E c T : V) :=
  ∃ g A N M, Reduction w X D R b C E c T g ∧
    Matrix w A ∧ Matrix w N ∧ Matrix w M ∧ Founded w A ∧
    OnCode w D T g A N M ∧ ¬ Defect w X D R b C E c T A N M

/-- The local inputs are needed only on this exact total relation and
the selected dense core. The result retains the composite graph. -/
theorem composeLocal (H : ZF V) {w X Q C E R b c p S Y T D U s r : V}
    (rel' : CutRelation X Q C E R b c p S) (car : ∀ y, y ∈ Y ↔ row C c y)
    (basic : Basic w Y T) (gs : graph s (el U) (row C c)) (cs : ContinuousOn w D T s)
    (select' : ∀ x y, val s x y → val S x y)
    (gr : graph r (el X) (el U)) (br : Borel w D D r)
    (pres : ∀ x y u v, val r x u → val r y v → (meet R b x y ↔ meet R b u v)) :
    ∃ g A N M, (∀ x z, val g x z ↔ ∃ u, val r x u ∧ val s u z) ∧
      Reduction w X D R b C E c T g ∧ Matrix w A ∧ Matrix w N ∧ Matrix w M ∧
      Founded w A ∧ OnCode w D T g A N M ∧ ¬ Defect w X D R b C E c T A N M := by
  obtain ⟨g,gg,e⟩ := chain H gr gs
  have bg := borelPost H br cs (fun x z => (e x z).mp)
  have red : Reduction w X D R b C E c T g := by
    refine ⟨gg,bg,?_⟩
    intro x y u v k l
    obtain ⟨d,xd,du⟩ := (e x u).mp k
    obtain ⟨t,yt,tv⟩ := (e y v).mp l
    exact (pres x y d t xd yt).trans
      (rel'.2.2.2 d t u v (select' d u du) (select' t v tv))
  obtain ⟨A,N,M,ma,mn,mm,wf,on⟩ := bg
  exact ⟨g,A,N,M,e,red,ma,mn,mm,wf,on,noDefect H ma mn wf car basic red on⟩

def Obstruction (w X D R b C E Q c F₀ J z o : V) :=
  ¬ void c ∧ ∃ p S f Y T, CutRelation X Q C E R b c p S ∧ Chart w C c F₀ J z o f Y T ∧
    ((∃ U, RealRelation w X U ∧ Encodes S f U ∧ ¬ BitChoice w X D U) ∨
     (∃ U s, Core w X D U ∧ graph s (el U) (row C c) ∧ ContinuousOn w D T s ∧
       (∀ x y, val s x y → val S x y) ∧ ¬ RangeInto w X D R b U) ∨
     Circuit w X D R b C E c T)

theorem rawObstruction (H : ZF V) {w a L C E Q X B R D J z o I F₀ b c : V}
    (hw : omega w) (ha : ord a) (s : Scene w a L C E Q X B R D J z o I F₀)
    (ba : le b a) (cb : c ∈ b) (rev : emb (row Q b) (row Q c)) :
    Obstruction w X D R b C E Q c F₀ J z o := by
  have ca := subOfLe ha ba _ cb
  have pa : ¬ void a := fun v => v c ca
  have r := s.space
  have grid := s.boxes.grid
  have base (x : V) := zeroCode (x := x) r.tw (.inl (emptyBelow H grid.zero ha pa)) grid.zero
  obtain ⟨p,S,k⟩ := rawRelation H hw ha r ba cb rev
  obtain ⟨f,v⟩ := total s.charts.1 ca
  have iso := bankIso s.charts v
  obtain ⟨Y,car⟩ := rowSet r.tw.1 (.inl ca)
  obtain ⟨T,bt,sh⟩ := testsExist H grid iso car base
  refine ⟨nonzeroTarget H hw ha r.lad r.tw ba cb rev,p,S,f,Y,T,k,⟨v,iso,car,bt,sh⟩,?_⟩
  by_cases sel : Selects w X D C c T S
  · obtain ⟨U,l,core,gl,cl,into⟩ := sel
    by_cases ran : RangeInto w X D R b U
    · obtain ⟨t,gt,br,pr⟩ := ran
      obtain ⟨g,A,N,M,_,u⟩ := composeLocal H k car bt gl cl into gt br pr
      exact .inr (.inr ⟨g,A,N,M,u⟩)
    exact .inr (.inl ⟨U,l,core,gl,cl,into,ran⟩)
  obtain ⟨U,full,enc⟩ := encodeRelation H iso base k.2.1
  exact .inl ⟨U,full,enc,fun choose => sel (decodeChoice H grid iso sh enc choose)⟩
end IU4101.Charts
