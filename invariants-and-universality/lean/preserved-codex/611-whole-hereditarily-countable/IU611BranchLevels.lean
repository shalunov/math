import IU611StageBank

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

structure Sequence (J : Inclusion N M) [ZF N] (r a u : N.obj) (h d e : M.obj) : Prop where
  graph : GraphOn M h M.omega
  levels : ∀ n, N.mem n N.omega → ∃ p, Stage N r a u n p ∧ J.up p = M.app h (J.up n)
  pass : ∀ n, M.mem n M.omega → Pass M n (M.app h n) (M.app h (M.succ n))
  cross : ∀ n, M.mem n M.omega → Crosses M n (M.app h (M.succ n)) (M.app d (M.succ n))
  joint : ∀ n, M.mem n M.omega → JointHit M (M.succ n) (M.app h (M.succ n)) (M.app e (M.succ n))

theorem sequenceFrom (dc : DCR M) (hc : Cantor M c) (k : World N C R A U S G B' T)
    (od : OD N U U R) (hp : Stage N R A U N.empty P)
    (cl : LocalClosure J C) (full : ∀ i, N.mem i N.omega → FullAt J i)
    (gd : AllDense N G D) (td : AllDense N T H)
    (d : M.Map f M.omega (J.up D)) (e : M.Map g M.omega (J.up H)) :
    ∃ h, M.app h M.empty = J.up P ∧ Sequence J R A U h f g := by
  obtain ⟨B,V,sm,b⟩ := stageBank k cl
  have m := b.1 _ _ zn.infinity.1.1 hp
  obtain ⟨h,mh,init,w⟩ := dcTimed dc hc (atMostTrans sm (omegaSmall M))
    (moveDef (J.up V) f g) (J.mem.mpr m)
    (fun _ _ hn hp => moveExists k od b full gd td d e hn hp)
  have all : ∀ n, M.mem n M.omega → M.atPair (J.up V) n (M.app h n) := by
    have q : ∀ n, M.mem n M.omega → ∀ p, M.atPair h n p → M.atPair (J.up V) n p := by
      refine induct (P:=fun n => ∀ p, M.atPair h n p → M.atPair (J.up V) n p) ?_ ?_ ?_
      · apply L.D.unary;repeat' foStep
      · intro t y
        rw [(val (IU611.graph mh) y).2,init,←J.empty]
        exact J.edge.mpr ((b.2 _ _ zn.infinity.1.1 m).mpr hp)
      intro i hi ih t y
      obtain ⟨_,_,_,rfl,_,_,k,_⟩ := w i hi (ih _ (mh.2 _ hi).2)
      rw [(val (IU611.graph mh) y).2]
      exact k
    exact fun _ hi => q _ hi _ (mh.2 _ hi).2
  have step (n) (hn : M.mem n M.omega) :
      Pass M n (M.app h n) (M.app h (M.succ n)) ∧
      Crosses M n (M.app h (M.succ n)) (M.app f (M.succ n)) ∧
      JointHit M (M.succ n) (M.app h (M.succ n)) (M.app g (M.succ n)) := by
    obtain ⟨_,_,_,rfl,x,y,_,l⟩ := w n hn (all _ hn)
    rwa [(val (IU611.graph d) x).2,(val (IU611.graph e) y).2] at l
  refine ⟨h,init,IU611.graph mh,?_,fun _ m => (step _ m).1,fun _ m => (step _ m).2.1,
    fun _ m => (step _ m).2.2⟩
  intro n hn
  have x : M.mem (J.up n) M.omega := J.omega ▸ J.mem.mpr hn
  obtain ⟨p,mp,l⟩ := (J.members _ _).mp (mh.2 _ x).1
  have e := all _ x
  rw [←l] at e
  exact ⟨p,(b.2 _ _ hn mp).mp (J.edge.mp e),l⟩

theorem sequenceExists (dc : DCR M) (hc : Cantor M c) (k : World N C R A U S G B' T)
    (od : OD N U U R) (oa : OD N U U A) (hx : N.mem X A)
    (cl : LocalClosure J C) (full : ∀ i, N.mem i N.omega → FullAt J i)
    (gd : AllDense N G D) (td : AllDense N T H)
    (d : M.Map f M.omega (J.up D)) (e : M.Map g M.omega (J.up H)) :
    ∃ h, Sequence J R A U h f g := by
  obtain ⟨p,hp⟩ := startingStage k.eqv k.inside oa hx
  obtain ⟨h,_,s⟩ := sequenceFrom dc hc k od hp cl full gd td d e
  exact ⟨_,s⟩

theorem Sequence.row (seq : Sequence J R A U h d e)
    (full : ∀ i, N.mem i N.omega → FullAt J i)
    (hn : M.mem n M.omega) (hf : M.mem f (M.app h n)) :
    M.Map f (M.power n) (J.up A) := by
  rw [←J.omega] at hn
  obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp hn
  obtain ⟨p,hp,m⟩ := seq.levels i hi
  rw [←m] at hf
  obtain ⟨_,u,rfl⟩ := (J.members _ _).mp hf
  have t := J.mapUp (hp.2.2 _ u).1
  have v : J.up (N.power i) = M.power (J.up i) := by
    apply z.ext
    intro x
    rw [J.members,z.power_spec]
    constructor
    · rintro ⟨_,k,rfl⟩
      exact J.sub.mpr ((zn.power_spec ..).mp k)
    intro s
    obtain ⟨_,b,rfl⟩ := full i hi _ s
    exact ⟨_,(zn.power_spec ..).mpr b,rfl⟩
  rwa [v] at t

end IU611.Fusion
