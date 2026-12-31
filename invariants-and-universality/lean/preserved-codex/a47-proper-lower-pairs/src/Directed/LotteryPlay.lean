import Directed.LotteryGame
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}

def menu (f : Fn M) (i s : N M) := f (cp i (lo s))

def reply (f : Fn M) (x : Real M) (i s : N M) :=
  draw (menu f i s) (Exit.tail x (hi s))

def evolve (f : Fn M) (x : Real M) (i s : N M) :=
  cp (cp (lo s) (cp (menu f i s) (reply f x i s))) (plus (hi s) (lo (menu f i s)))

def state (f : Fn M) (x : Real M) := iter (cp 0 0) (evolve f x)
def ask (f : Fn M) (x : Real M) (i : N M) := menu f i (state f x i)
def answer (f : Fn M) (x : Real M) (i : N M) := reply f x i (state f x i)

theorem menuD (h : Inside f) (i : Num A p) (a : Num A q) :
    Num A (fun z => menu f (p z) (q z)) := (FnV.fixed h).call (i.cp a.lo)

theorem replyD (h : Inside f) (t : RV A x) (i : Num A p) (a : Num A q) :
    Num A (fun z => reply f (x z) (p z) (q z)) :=
  drawD (menuD h i a) (Exit.tailD t a.hi)

theorem evolveD (h : Inside f) (t : RV A x) (i : Num A p) (a : Num A q) :
    Num A (fun z => evolve f (x z) (p z) (q z)) :=
  let m := menuD h i a
  (a.lo.cp (m.cp (replyD h t i a))).cp (a.hi.add m.lo)

theorem stateD (h : Inside f) (t : RV A x) (i : Num A p) :
    Num A (fun z => state f (x z) (p z)) :=
  Num.iter (s:=fun z => evolve f (x z)) (Num.const _) i
    (evolveD h t.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem askD (h : Inside f) (t : RV A x) : FnV A (fun z => ask f (x z)) :=
  let i := Num.norm (V.last A)
  menuD h i (stateD h t.up i)

theorem answerD (h : Inside f) (t : RV A x) : FnV A (fun z => answer f (x z)) :=
  let i := Num.norm (V.last A)
  replyD h t.up i (stateD h t.up i)

theorem evolves (h : Inside f) (X : Real M) : Step (evolve f X) :=
  fun i a => evolveD h (RV.const _) i a

theorem initial (h : Inside f) (X : Real M) : state f X 0 = cp 0 0 :=
  iter_zero _ (evolves h X)

theorem advance (h : Inside f) (X : Real M) (i) :
    state f X (S i) = evolve f X i (state f X i) := iter_succ _ (evolves h X) _

theorem ask_in (h : Inside f) (X : Real M) : Inside (ask f X) :=
  (askD (A:=base M) h (RV.const X)).internal M.empty

theorem answer_in (h : Inside f) (X : Real M) : Inside (answer f X) :=
  (answerD (A:=base M) h (RV.const X)).internal M.empty

theorem plays (h : Inside f) (X : Real M) : PlaysI f (ask f X) (answer f X) := by
  have w : Inside (fun i => lo (state f X i)) :=
    graph_exists (stateD h (RV.const _) (Num.norm (V.root M))).lo
  have u : lo (state f X 0) = 0 := by rw [initial h,lo_cp]
  have e (i) : lo (state f X (S i)) = cp (lo (state f X i)) (cp (ask f X i) (answer f X i)) := by
    rw [advance h,evolve,lo_cp]
    rfl
  intro n
  rw [hist_calc (ask_in h X) (answer_in h X) w u e]
  rfl

theorem supports (f : Fn M) (X : Real M) (i) : offered (ask f X i) (answer f X i) :=
  ⟨_,rfl⟩

end Game

end Observation

end Directed
