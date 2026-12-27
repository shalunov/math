import IU611MoveUp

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

def Bank (M : Sets.{u}) [ZF M] (r a u b v : M.obj) :=
  (∀ n p, M.mem n M.omega → Stage M r a u n p → M.mem p b) ∧
  ∀ n p, M.mem n M.omega → M.mem p b → (M.atPair v n p ↔ Stage M r a u n p)

theorem stageBank (k : World N C R A U S G B' T) (cl : LocalClosure J C) :
    ∃ b v, SmallUp J b ∧ Bank N R A U b v := by
  obtain ⟨w,prod⟩ := productExists (N.power N.omega) A
  have su : SmallUp J N.omega := by
    unfold SmallUp;rw [J.omega];exact subsetInj (subRefl _)
  have sa := SmallUp.sub J cl.1 k.inside
  have sw : SmallUp J w := pairSmall (cl.2.1 _ su) sa (productUp J prod)
  let b := N.power (N.power w)
  obtain ⟨v,h⟩ := edges N.omega b (R:=fun n p => Stage N R A U n p)
    (by apply L.D.binary;apply stageD <;> repeat' foStep)
  refine ⟨b,v,cl.2.1 _ (cl.2.1 _ sw),?_,h⟩
  intro n p hn st
  apply (zn.power_spec ..).mpr
  intro f hf
  apply (zn.power_spec ..).mpr
  have m := (st.2.2 _ hf).1
  intro t ht
  obtain ⟨i,hi,rfl⟩ := m.1 _ ht
  have sub := (zn.power_spec ..).mp hi
  exact (prod _).mpr ⟨_,_,(zn.power_spec ..).mpr (fun _ l => omegaTrans N _ hn _ (sub _ l)),
    (m.2 _ hi).1,rfl⟩

def Move (M : Sets.{u}) (v d e n p q : M.obj) :=
  M.atPair v n p → ∃ i a b, i = M.succ n ∧ M.atPair d i a ∧ M.atPair e i b ∧
    M.atPair v i q ∧ Pass M n p q ∧ Crosses M n q a ∧ JointHit M i q b

theorem moveDef (v d e : M.obj) : DefRel M (Timed M (Move M v d e)) := by
  apply L.D.binary
  unfold Timed Move Pass Crosses JointHit InsideJoint
  repeat' first | apply addedEdgeD | foStep

theorem moveExists (k : World N C R A U S G B' T) (od : OD N U U R)
    {B : N.obj} (bank : Bank N R A U B V) (full : ∀ i, N.mem i N.omega → FullAt J i)
    (gd : AllDense N G D) (td : AllDense N T H)
    (d : M.Map f M.omega (J.up D)) (e : M.Map g M.omega (J.up H))
    (hn : M.mem n M.omega) (hp : M.mem p (J.up B)) :
    ∃ q, M.mem q (J.up B) ∧ Move M (J.up V) f g n p q := by
  by_cases v : M.atPair (J.up V) n p
  · rw [←J.omega] at hn
    obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hn
    obtain ⟨m,hm,rfl⟩ := (J.members _ _).mp hp
    have a := (bank.2 _ _ hi hm).mp (J.edge.mp v)
    have si := zn.infinity.1.2 _ hi
    have sj : M.mem (J.up (N.succ i)) M.omega := J.omega ▸ J.mem.mpr si
    obtain ⟨x,hx,dx⟩ := (J.members _ _).mp (d.2 _ sj).1
    obtain ⟨y,hy,ey⟩ := (J.members _ _).mp (e.2 _ sj).1
    obtain ⟨q,t,w,o,l⟩ := k.next hi od ((gd _).mp hx) ((td _).mp hy) a
    have hq := bank.1 _ _ si t
    have cs := crossesUp o (full _ hi)
    have js := jointUp l (full _ si)
    rw [dx] at cs
    rw [ey] at js
    exact ⟨_,J.mem.mpr hq,fun _ => ⟨_,_,_,J.succ,(d.2 _ sj).2,(e.2 _ sj).2,
      J.edge.mpr ((bank.2 _ _ si hq).mpr t),nextUp w (full _ hi),cs,js⟩⟩
  exact ⟨_,hp,fun h => False.elim (v h)⟩

end IU611.Fusion
