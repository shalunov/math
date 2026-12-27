import IU4102ObserverReply
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



def ReplyTurn (J T b z i h x : V) : Prop :=
  ¬ (i ∈ T ↔ b = z) ∧ TraceAgrees J h x

def replyTurnF (J T b z i h x : Nat) : F :=
  both (.imp (iffF (.mem i T) (.eq b z)) .bot) (traceAgreesF J h x)

theorem replyTurnS (s : Nat → V) (J T b z i h x : Nat) :
    sat (replyTurnF J T b z i h x) s ↔
      ReplyTurn (s J) (s T) (s b) (s z) (s i) (s h) (s x) := by
  simp only [replyTurnF,ReplyTurn,sat,iffS,andS,Not,traceAgreesS]

def TraceMove (w J T b z S x i h m : V) : Prop :=
  (ReplyTurn J T b z i h x ∧ LeastReply w J S x i h m) ∨
    (¬ ReplyTurn J T b z i h x) ∧ val S h m

def traceMoveF (w J T b z S x i h m : Nat) : F :=
  alt (both (replyTurnF J T b z i h x) (leastReplyF w J S x i h m))
    (both (.imp (replyTurnF J T b z i h x) .bot) (valF S h m))

theorem traceMoveS (s : Nat → V) (w J T b z S x i h m : Nat) :
    sat (traceMoveF w J T b z S x i h m) s ↔
      TraceMove (s w) (s J) (s T) (s b) (s z) (s S) (s x) (s i) (s h) (s m) := by
  simp only [traceMoveF,TraceMove,orS,andS,sat,replyTurnS,leastReplyS,valS,Not]

variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

theorem responseRun (H : ZF V) (hw : omega w) (gs : strategy w s)
    (gen : ReplyDomain w J s x) (T b z : V) :
    ∃ r, maps r w w ∧ obey w T s r (b = z) ∧
      ∀ i h m, i ∈ w → past r i h → val r i m →
        ReplyTurn J T b z i h x → ReplyFits w J s x i h m := by
  have ow := omegaOrd H hw
  obtain ⟨r,gr,run⟩ := play (b := w) H ow (TraceMove w J T b z s x)
    (traceMoveF 3 4 5 6 7 8 9 2 1 0) (push w (push J (push T (push b (push z (push s fun _ => x))))))
    (by intros; simp only [traceMoveS,push])
    (by
      intro i iw h gh
      by_cases turn : ReplyTurn J T b z i h x
      · obtain ⟨m,mw,em⟩ := leastReplyExists H hw (gen i h iw gh turn.2)
        refine ⟨m,mw,fun l lw => ?_⟩
        simp only [TraceMove,turn,true_and,not_true,false_and,or_false,em l lw]
      · obtain ⟨m,hm⟩ := total gs (show history w h from ⟨i,iw,gh⟩)
        refine ⟨m,(typed gs hm).2,fun l _ => ?_⟩
        simp only [TraceMove,turn,false_and,not_false_eq_true,true_and,false_or]
        exact ⟨fun hl => unique gs hl hm,fun e => e.symm ▸ hm⟩)
  refine ⟨r,gr,?_,?_⟩
  · intro i iw turn h gh hr y hy
    obtain ⟨m,im⟩ := total gr iw
    rcases run i iw h (pastEq H gr gh hr) m im with ⟨o,_⟩|⟨_,hm⟩
    · exact (o.1 turn).elim
    · exact (unique gs hm hy) ▸ im
  · intro i h m iw ph im turn
    exact ((run i iw h ph m im).resolve_right (fun t => t.1 turn)).2.1

theorem extendPastMove (H : ZF V) (gr : maps r w w) (ph : past r i h)
    (iw : i ∈ w) (hw : omega w) (im : val r i m) (ij : succ i j)
    (pj : past r j p) : appendAt h i m p := by
  obtain ⟨a,ha⟩ := appendExists H h i m
  have gh := pastMaps gr ((omegaOrd H hw).1 i iw) ph
  have ga := appendMaps H gh ij (typed gr im).2 ha
  have ar : sub a r := by
    intro u ua
    rcases (ha u).mp ua with uh|ue
    · exact pastSub ph u uh
    · obtain ⟨v,vr,ve⟩ := im
      exact (pairEq H ve ue) ▸ vr
  exact (pastUnique H (pastEq H gr ga ar) pj) ▸ ha


end IU4102.Native
