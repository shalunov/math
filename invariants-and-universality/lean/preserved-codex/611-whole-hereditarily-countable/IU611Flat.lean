import IU611RelativeCode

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

structure Flat (M : Sets.{u}) [ZF M] (c u a s v g : M.obj) : Prop where
  hc : Cantor M c
  inside : M.sub a c
  cond : Conditions M u a s
  prod : Product M c c v
  grid : Grid M v s g

variable (k0 : Flat M c u a s v g) {o : Bool}
include k0

theorem Flat.nonempty (m : M.mem p s) : ∃ x, M.mem x p := by
  obtain ⟨_,l,_⟩ := z.foundation _ ((k0.cond _).mp m).2.1
  exact ⟨_,l⟩

theorem Flat.inC (m : M.mem p s) : M.sub p c := within k0.inside k0.cond m

theorem Flat.live : Live M c g := by
  intro w m
  obtain ⟨_,_,h,k,⟨_,_,l,m,_⟩,p⟩ := (k0.grid _).mp m
  exact ⟨_,_,k0.inC h _ l,k0.inC k _ m,(productPair p).mpr ⟨l,m⟩⟩

theorem Flat.pairs (m : M.mem w g) : M.sub w v := by
  obtain ⟨_,_,h,l,_,p⟩ := (k0.grid _).mp m
  exact productSub p k0.prod (k0.inC h) (k0.inC l)

theorem Flat.gridAt (mp : M.mem p s) (mq : M.mem q s) (prod : Product M p q w) :
    M.mem w g := by
  obtain ⟨_,h⟩ := k0.nonempty mp
  obtain ⟨_,l⟩ := k0.nonempty mq
  exact (k0.grid _).mpr ⟨_,_,mp,mq,⟨_,_,h,l,
    (productPair k0.prod).mpr ⟨k0.inC mp _ h,k0.inC mq _ l⟩⟩,prod⟩

theorem Flat.triAt (tri : Trio M v g s h) (mi : M.mem i g) (mj : M.mem j s)
    (prod : Product M i j w) : M.mem w h := by
  obtain ⟨x,y,m,_,e⟩ := k0.live _ mi
  obtain ⟨_,l⟩ := k0.nonempty mj
  exact (tri _).mpr ⟨_,_,mi,mj,⟨x,y,_,e,l,(productPair k0.prod).mpr
    ⟨m,k0.inC mj _ l⟩⟩,prod⟩

theorem Flat.trio (prod : Product M v c t) :
    ∃ h, Trio M v g s h ∧ M.sub h (M.power t) := by
  let P := fun w => ∃ i j, M.mem i g ∧ M.mem j s ∧ Contact M false v i j ∧ Product M i j w
  obtain ⟨h,e⟩ := separate (M.power t) (P:=P)
    (by unfold P Contact Product;repeat' first | apply flipD | foStep)
  refine ⟨h,fun _ => (e _).trans (and_iff_right_of_imp ?_),fun _ m => ((e _).mp m).1⟩
  rintro ⟨_,_,hi,hj,_,p⟩
  exact (z.power_spec ..).mpr (productSub p prod (k0.pairs hi) (k0.inC hj))

theorem Flat.vertical (tri : Trio M v g s h) : Projection M h g (PairLe M) := by
  refine ⟨by apply L.D.binary;unfold PairLe;repeat' foStep,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ _ _ s r _ _ m => s _ (r _ _ m)
  · exact fun _ _ _ _ _ _ s r _ _ m => r _ _ (s _ m)
  · intro w hw
    obtain ⟨_,_,hi,_,⟨_,_,_,_,j,_⟩,p⟩ := (tri _).mp hw
    exact ⟨_,hi,fun _ _ e => ((productPair p).mp e).1,
      fun _ _ l _ m => l _ _ ((productPair p).mpr ⟨m,j⟩)⟩
  intro w d hw dense
  obtain ⟨i,j,hi,hj,_,p⟩ := (tri _).mp hw
  obtain ⟨l,hl,r⟩ := dense.2 _ hi
  obtain ⟨_,q⟩ := productExists l j
  exact ⟨_,_,k0.triAt tri (dense.1 _ hl) hj q,productSub q p r (subRefl _),hl,
    fun _ _ m => ((productPair q).mp m).1⟩

end IU611.Fusion
