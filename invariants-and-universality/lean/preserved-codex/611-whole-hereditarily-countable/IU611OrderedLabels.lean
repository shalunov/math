import IU611PureLocal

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

variable {Δ : Frame M α}

theorem pureLabel {p u y d i : α → M.obj} (hp : Var Δ p) (hu : Var Δ u)
    (hy : Var Δ y) (hd : Var Δ d) (hi : Var Δ i) :
    L.Pure Δ (fun w => Label M (p w) (u w) (y w) (d w) (i w)) := by
  unfold Label;repeat' first | apply pureSeed | apply pureRead | pureStep

theorem pureChosen {p u y d i : α → M.obj} (hp : Var Δ p) (hu : Var Δ u)
    (hy : Var Δ y) (hd : Var Δ d) (hi : Var Δ i) :
    L.Pure Δ (fun w => Chosen M (p w) (u w) (y w) (d w) (i w)) := by
  unfold Chosen;repeat' first | apply pureLabel | pureStep

theorem pureBefore {p u x y : α → M.obj} (hp : Var Δ p) (hu : Var Δ u)
    (hx : Var Δ x) (hy : Var Δ y) :
    L.Pure Δ (fun w => Before M (p w) (u w) (x w) (y w)) := by
  unfold Before Ahead;repeat' first | apply pureSeed | apply pureInner | apply pureChosen | pureStep

def Winner (M : Sets.{u}) [ZF M] (p u a x : M.obj) :=
  M.mem x a ∧ ∀ y, M.mem y a → ¬ Before M p u y x

theorem winnerExists (ad : ADPlus M) (hc : Cantor M c)
    (p : M.obj) (hu : Ordinals M u) (small : RealImage M c a) (ne : a ≠ M.empty) :
    ∃ x, Winner M p u a x := by
  obtain ⟨d,hd⟩ := degreesExist M
  obtain ⟨b,fam,sm,v⟩ := rankRange p u d small
  obtain ⟨y,my,_⟩ := z.foundation _ ne
  obtain ⟨g,hg⟩ := rankingExists p u d y
  have mb := (v _).mpr ⟨_,my,hg⟩
  obtain ⟨f,mf,l⟩ := minimumOfRealImage ad.ad ad.dc hc hd fam sm (fun e => z.empty_spec _ (e ▸ mb))
  obtain ⟨x,hx,k⟩ := (v _).mp mf
  refine ⟨x,hx,?_⟩
  intro y hy w
  obtain ⟨r,h⟩ := rankingExists p u d y
  exact l _ ((v _).mpr ⟨_,hy,h⟩) ((aheadIff hd h k).mp ((beforeIff hu).mp w))

theorem winnerUnique (ad : AD M) (g : GraphOn M p c) (hu : Ordinals M u)
    (all : ∀ x, M.mem x a → Large M (fun v => ∃ i, Label M p u x v i))
    (mx : Winner M p u a x) (my : Winner M p u a y) : x = y := by
  obtain ⟨d,hd⟩ := degreesExist M
  obtain ⟨_,m⟩ := rankingExists p u d x
  obtain ⟨_,n⟩ := rankingExists p u d y
  rcases Martin.compare ad hd m.rep n.rep with h|h|h
  · exact rankEqual g m n (all _ mx.1) (all _ my.1) h
  · exact False.elim (my.2 _ mx.1 ((beforeIff hu).mpr ((aheadIff hd m n).mpr h)))
  exact False.elim (mx.2 _ my.1 ((beforeIff hu).mpr ((aheadIff hd n m).mpr h)))

end IU611.Fusion
