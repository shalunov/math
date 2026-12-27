import IU611RankLabels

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

open IU823FO

theorem joinLift (J : Inclusion N M) (x y : Tape N) :
    liftTape J (IU823FO.join x y) = IU823FO.join (liftTape J x) (liftTape J y) := by
  let a := liftTape J (IU823FO.join x y)
  let b := IU823FO.join (liftTape J x) (liftTape J y)
  have bits (i : Numbers M) : bit a i = bit b i := by
    obtain ⟨j,rfl|rfl⟩ := parity i
    · obtain ⟨k,rfl⟩ := liftSurj J j
      unfold ev
      rw [(join_spec _ _ _).1,←plusUp,←bitUp, (join_spec _ _ _).1,bitUp]
    obtain ⟨k,rfl⟩ := liftSurj J j
    unfold ev
    rw [(join_spec _ _ _).2,←plusUp,←liftSucc,←bitUp,(join_spec _ _ _).2,bitUp]
  apply IU823FO.Real.ext
  apply z.ext
  intro t
  by_cases h : M.mem t M.omega
  · let i : Numbers M := ⟨_,h⟩
    exact (bitMem a i).trans ((not_congr (iff_of_eq (congrArg (· = 0) (bits i)))).trans (bitMem b i).symm)
  exact iff_of_false (fun m => h (a.sub _ m)) (fun m => h (b.sub _ m))

variable {o v' : Tape M}

theorem joinedInner (ht : M.isTrans t) (a : Inner M t o.v) (b : Inner M t v'.v) :
    Inner M t (IU823FO.join o v').v := by
  let N := model ht
  haveI : ZF N := modelZF _
  let J := inc ht
  let r : Tape N := ⟨⟨o.v,a⟩,J.sub.mp o.sub⟩
  let s : Tape N := ⟨⟨v'.v,b⟩,J.sub.mp v'.sub⟩
  have l : liftTape J r = o := IU823FO.Real.ext rfl
  have q : liftTape J s = v' := IU823FO.Real.ext rfl
  have k : Inner M t (liftTape J (IU823FO.join r s)).v := (IU823FO.join r s).v.property
  rwa [joinLift,l,q] at k

theorem joinedHierarchy (hu : Ordinals M u) (s : Seed M u v'.v a)
    (p : Inner M a o.v) (q : Seed M u (degree (IU823FO.join o v')) b) :
    Inner M a = Inner M b := by
  have j := joinedInner s.2.1 p s.degree
  have ub := degreeInside s.2.1 j
  have va := lowerTape (join_r o v') q
  have l := embedSeed s.2.1 s.param ub hu (tcDegInside s.2.1 ub (degOrd _)) q
  have r := embedSeed q.2.1 q.param va hu (tcOrdInside q.2.1 va (tapeOrd _)) s
  exact funext fun _ => propext ⟨embedInner q.2.1 r,embedInner s.2.1 l⟩

end IU611.Fusion
