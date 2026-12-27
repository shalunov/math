import IU611Nested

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

def space (M : Sets.{u}) (o : Bool) (g t : M.obj) := if o then t else g

def StageImage (M : Sets.{u}) (o : Bool) (p i j q : M.obj) :=
  ∀ t, M.mem t q ↔ ∃ f g a b, M.mem f p ∧ M.mem g p ∧ Same M o f g ∧
    M.atPair f i a ∧ M.atPair g j b ∧ t = M.ordered a b

theorem stageImageExists (k : World M c r a u s g b t) (o : Bool)
    (hn : M.mem n M.omega) (hp : Stage M r a u n p)
    (hi : M.sub i n) (hj : M.sub j n) :
    ∃ q, M.mem q (space M o g t) ∧ StageImage M o p i j q := by
  cases o
  · obtain ⟨l,hl,w⟩ := fibreExists hp hn hi k.single
    obtain ⟨d,hd,v⟩ := fibreExists hp hn hj k.single
    obtain ⟨q,m⟩ := productExists l d
    obtain ⟨f,hf,_⟩ := z.foundation _ hp.1
    have row := hp.2.2 _ hf
    have ti := (row.entry hi).2
    have tj := (row.entry hj).2
    have link : Link M r l d := ⟨_,_,(w _).mpr ⟨_,hf,ti⟩,(v _).mpr ⟨_,hf,tj⟩,row.2 _ _ _ _ ti tj⟩
    refine ⟨_,(k.grid _).mpr ⟨_,_,hl,hd,link,m⟩,?_⟩
    intro y
    rw [m]
    constructor
    · rintro ⟨a,b,u,l,rfl⟩
      obtain ⟨f,hf,e⟩ := (w _).mp u
      obtain ⟨g,hg,j⟩ := (v _).mp l
      exact ⟨_,_,_,_,hf,hg,rfl,e,j,rfl⟩
    rintro ⟨f,g,a,b,hf,hg,_,i,j,rfl⟩
    exact ⟨_,_,(w _).mpr ⟨_,hf,i⟩,(v _).mpr ⟨_,hg,j⟩,rfl⟩
  obtain ⟨q,m,v⟩ := jointExists hp hn hi hj k.prod k.pair
  refine ⟨q,m,?_⟩
  intro y
  rw [v]
  constructor
  · rintro ⟨f,a,b,hf,i,j,rfl⟩
    exact ⟨_,_,_,_,hf,hf,rfl,i,j,rfl⟩
  rintro ⟨f,g,a,b,hf,_,l,i,j,rfl⟩
  change f = g at l
  subst g
  exact ⟨_,_,_,hf,i,j,rfl⟩

variable {o : Bool}

theorem imageUp (J : Inclusion N M) (r : StageImage N o P I K Q) :
    StageImage M o (J.up P) (J.up I) (J.up K) (J.up Q) := by
  intro w
  rw [J.members]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨f,g,a,b,t,u,s,i,j,rfl⟩ := (r _).mp h
    refine ⟨_,_,_,_,J.mem.mpr t,J.mem.mpr u,?_,J.edge.mpr i,J.edge.mpr j,J.ordered⟩
    cases o
    · exact rfl
    exact congrArg J.up (show f = g from s)
  rintro ⟨f,g,a,b,t,u,s,i,j,rfl⟩
  obtain ⟨f,hf,rfl⟩ := (J.members _ _).mp t
  obtain ⟨g,hg,rfl⟩ := (J.members _ _).mp u
  obtain ⟨a,rfl,ii⟩ := edgeSource J _ _ i
  obtain ⟨b,rfl,jj⟩ := edgeSource J _ _ j
  refine ⟨_,(r _).mpr ⟨_,_,_,_,hf,hg,?_,ii,jj,rfl⟩,J.ordered⟩
  cases o
  · exact rfl
  exact J.injective (show J.up f = J.up g from s)

end IU611.Fusion
