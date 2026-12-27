import IU611FlatPositive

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

theorem Stage.enlarge (s : Stage M r p u n t) (le : M.sub p a) : Stage M r a u n t := by
  refine ⟨s.1,s.2.1,?_⟩
  intro f hf
  obtain ⟨m,e⟩ := s.2.2 f hf
  exact ⟨⟨m.1,fun x hx => ⟨le _ (m.2 x hx).1,(m.2 x hx).2⟩⟩,e⟩

theorem initialSquare (seq : Sequence J R A U h d e) (ini : M.app h M.empty = J.up L')
    (st : Stage N R P U N.empty L') (sq : Product N P P I) (x y : M.obj) :
    Follow J false h x y M.empty I := by
  have get {f i b} (m : M.mem f (J.up L')) (e : M.atPair f i b) : M.mem b (J.up P) := by
    obtain ⟨_,hf,rfl⟩ := (J.members _ _).mp m
    have mf := (st.2.2 _ hf).1
    obtain ⟨_,l,u⟩ := (J.members _ _).mp e
    obtain ⟨_,j,rfl⟩ := mf.1 _ l
    rw [J.ordered] at u
    rw [← (orderedEq.mp u).2]
    exact (J.members _ _).mpr ⟨_,(mf.2 _ j).1,rfl⟩
  refine ⟨_,z.infinity.1.1,subRefl _,?_⟩
  rintro b c ⟨_,_,_,_,_,_,_,atp,m,n,_,h,k⟩
  rw [(val seq.graph atp).2,ini] at m n
  exact (productPair (productUp J sq)).mpr ⟨get m h,get n k⟩

end IU611.Fusion
