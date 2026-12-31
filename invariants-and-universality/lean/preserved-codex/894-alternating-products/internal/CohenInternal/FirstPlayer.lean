import CohenInternal.Intersects
import J821Greedy
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

variable {s₀ : Fn M}

def turnI (s : Fn M) (j u : N M) := s (cp j (lo u))
def waiting (s : Fn M) (j u : N M) := put (hi u) (turnI s j u)
def promptI (s : Fn M) (j u : N M) := cp (cp j (cp (lo u) 0)) (waiting s j u)
def replyI (s : Fn M) (a : Real M) (j u : N M) := cp (firstFit (onI s) a (promptI s j u)) 0
def playStep (s : Fn M) (a : Real M) (j u : N M) :=
  cp (cp (lo u) (cp (turnI s j u) (replyI s a j u)))
    (put (waiting s j u) (lo (replyI s a j u)))
def playState (s : Fn M) (a : Real M) := iter (cp 0 0) (playStep s a)
def firstMove (s : Fn M) (a : Real M) (j : N M) := turnI s j (playState s a j)
def replyMove (s : Fn M) (a : Real M) (j : N M) := replyI s a j (playState s a j)

theorem insideI (h : Inside s₀) : Inside (onI s₀) := by
  obtain ⟨_,rfl⟩ := h.repr
  apply graph_exists
  unfold onI
  fd

theorem turnD (h : Inside s₀) (j : Num C I) (u : Num C J) :
    Num C (fun t => turnI s₀ (I t) (J t)) := (FnV.fixed h).call (j.cp u.lo)

theorem waitingD (h : Inside s₀) (j : Num C I) (u : Num C J) :
    Num C (fun t => waiting s₀ (I t) (J t)) := u.hi.put (turnD h j u)

theorem replyD (h : Inside s₀) (a : Real M) (j : Num C I) (u : Num C J) :
    Num C (fun t => replyI s₀ a (I t) (J t)) :=
  (firstFitD (insideI h) (RV.const a)
    ((j.cp (u.lo.cp (Num.const _))).cp (waitingD h j u))).cp (Num.const _)

theorem play_step (h : Inside s₀) (a : Real M) : Step (playStep s₀ a) :=
  fun j u => (u.lo.cp ((turnD h j u).cp (replyD h a j u))).cp
    ((waitingD h j u).put (replyD h a j u).lo)

theorem playStateD (h : Inside s₀) (a : Real M) (i : Num C I) :
    Num C (fun t => playState s₀ a (I t)) :=
  Num.iter (s:=fun _ => playStep s₀ a) (Num.const _) i
    (play_step h a (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem play0 (h : Inside s₀) (a : Real M) : playState s₀ a 0 = cp 0 0 :=
  iter_zero _ (play_step h _)

theorem playS (h : Inside s₀) (a : Real M) (i : N M) :
    playState s₀ a (S i) = cp (cp (lo (playState s₀ a i))
      (cp (firstMove s₀ a i) (replyMove s₀ a i)))
      (put (put (hi (playState s₀ a i)) (firstMove s₀ a i)) (lo (replyMove s₀ a i))) :=
  iter_succ _ (play_step h _) _

theorem first_inside (h : Inside s₀) (a : Real M) : Inside (firstMove s₀ a) :=
  graph_exists (turnD h (Num.norm (V.root M)) (playStateD h a (Num.norm (V.root M))))

theorem reply_inside (h : Inside s₀) (a : Real M) : Inside (replyMove s₀ a) :=
  graph_exists (replyD h a (Num.norm (V.root M)) (playStateD h a (Num.norm (V.root M))))

theorem following (h : Inside s₀) (a : Real M) :
    PlaysI s₀ (firstMove s₀ a) (replyMove s₀ a) := by
  intro n
  have g := hist_calc (c:=fun j => lo (playState s₀ a j))
    (first_inside h a) (reply_inside h a)
    (graph_exists (playStateD h a (Num.norm (V.root _))).lo)
    (by rw [play0 h,lo_cp]) (fun j => by rw [playS h,lo_cp]) n
  rw [g];rfl

end CohenWords.Internal
