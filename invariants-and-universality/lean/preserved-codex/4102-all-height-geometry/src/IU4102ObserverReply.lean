import IU4102ObserverTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]



def ReplyFits (w J s x i h m : V) : Prop :=
  m ∈ w ∧ ∃ p j u r, appendAt h i m p ∧ succ i j ∧ val s p u ∧
    appendAt p j u r ∧ TraceAgrees J r x

def replyFitsF (w J s x i h m : Nat) : F :=
  both (.mem m w) (ex (ex (ex (ex (
    both (appendAtF (h+4) (i+4) (m+4) 3) (both (succF (i+4) 2) (both (valF (s+4) 3 1)
      (both (appendAtF 3 2 1 0) (traceAgreesF (J+4) 0 (x+4))))))))))

theorem replyFitsS (env : Nat → V) (w J s x i h m : Nat) :
    sat (replyFitsF w J s x i h m) env ↔
      ReplyFits (env w) (env J) (env s) (env x) (env i) (env h) (env m) := by
  simp only [replyFitsF,ReplyFits,sat,andS,exS,appendAtS,succS,valS,traceAgreesS,push]

def ReplyDomain (w J s x : V) : Prop :=
  ∀ i h, i ∈ w → maps h i w → TraceAgrees J h x → ∃ m, ReplyFits w J s x i h m

def replyDomainF (w J s x : Nat) : F :=
  .all (.all (.imp (.mem 1 (w+2)) (.imp (mapsF 0 1 (w+2))
    (.imp (traceAgreesF (J+2) 0 (x+2)) (ex (replyFitsF (w+3) (J+3) (s+3) (x+3) 2 1 0))))))

theorem replyDomainS (env : Nat → V) (w J s x : Nat) :
    sat (replyDomainF w J s x) env ↔
      ReplyDomain (env w) (env J) (env s) (env x) := by
  simp only [replyDomainF,ReplyDomain,sat,mapsS,traceAgreesS,exS,replyFitsS,push]

def LeastReply (w J s x i h m : V) : Prop :=
  ReplyFits w J s x i h m ∧ ∀ l, l ∈ m → ¬ ReplyFits w J s x i h l

def leastReplyF (w J s x i h m : Nat) : F :=
  both (replyFitsF w J s x i h m) (.all (.imp (.mem 0 (m+1))
    (.imp (replyFitsF (w+1) (J+1) (s+1) (x+1) (i+1) (h+1) 0) .bot)))

theorem leastReplyS (env : Nat → V) (w J s x i h m : Nat) :
    sat (leastReplyF w J s x i h m) env ↔
      LeastReply (env w) (env J) (env s) (env x) (env i) (env h) (env m) := by
  simp only [leastReplyF,LeastReply,sat,andS,replyFitsS,Not,push]

variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}


theorem leastReplyExists (H : ZF V) (hw : omega w)
    (someM : ∃ m, ReplyFits w J s x i h m) :
    ∃ m, m ∈ w ∧ ∀ l, l ∈ w → (LeastReply w J s x i h l ↔ l = m) := by
  obtain ⟨D,t⟩ := sep H w (ReplyFits w J s x i h) (replyFitsF 1 2 3 4 5 6 0)
    (push w (push J (push s (push x (push i fun _ => h)))))
    (by intro; simp only [replyFitsS,push])
  obtain ⟨l,hl⟩ := someM
  obtain ⟨m,mD,mn⟩ := H.2.1 D (fun no => no l ((t l).mpr ⟨hl.1,hl⟩))
  obtain ⟨mw,fit⟩ := (t m).mp mD
  have least : LeastReply w J s x i h m := ⟨fit,fun k km e => mn k km ((t k).mpr ⟨e.1,e⟩)⟩
  refine ⟨m,mw,fun l lw => ⟨?_,fun e => e.symm ▸ least⟩⟩
  intro least'
  rcases compareOrd H (ordMember (omegaOrd H hw) lw) (ordMember (omegaOrd H hw) mw)
    with (lm|eq)|ml
  · exact (least.2 l lm least'.1).elim
  · exact eq
  · exact (least'.2 m ml fit).elim


end IU4102.Native
