import Inverse.Actual
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {u₀ : Γ → N M}

theorem onI_in (u : Inside f) : Inside (onI f) := by
  let z := Num.norm (V.root M)
  let p := FnV.fixed (A:=base M) u
  exact graph_exists (p.call (z.lo.lo.s.cp (z.lo.hi.lo.cp
    ((p.call (z.lo.lo.cp z.lo.hi.lo)).cp (z.hi.cp z.lo.hi.hi)))))

def firstAt (f : Fn M) (n w : N M) := f (cp n (lo w))
def firstKey (f : Fn M) (n w : N M) :=
  cp (cp n (cp (lo w) 0)) (IU823FO.put (hi w) (firstAt f n w))
def replyAt (f : Fn M) (X : Real M) (n w : N M) :=
  cp (firstFit (onI f) X (firstKey f n w)) 0
def respond (f : Fn M) (X : Real M) (n w : N M) :=
  cp (cp (lo w) (cp (firstAt f n w) (replyAt f X n w)))
    (IU823FO.put (IU823FO.put (hi w) (firstAt f n w)) (lo (replyAt f X n w)))
def positionAt (f : Fn M) (X : Real M) := iter (cp 0 0) (respond f X)
def offerAt (f : Fn M) (X : Real M) (n : N M) := firstAt f n (positionAt f X n)
def acceptAt (f : Fn M) (X : Real M) (n : N M) := replyAt f X n (positionAt f X n)

theorem replyAtD (u : Inside f) (v : RV A x) (a : Num A p) (b : Num A q) :
    Num A (fun z => replyAt f (x z) (p z) (q z)) :=
  (firstFitD (onI_in u) v ((a.cp (b.lo.cp (Num.const _))).cp
    (b.hi.put ((FnV.fixed u).call (a.cp b.lo))))).cp (Num.const _)

theorem respondD (u : Inside f) (v : RV A x) (a : Num A p) (b : Num A q) :
    Num A (fun z => respond f (x z) (p z) (q z)) :=
  let k := (FnV.fixed u).call (a.cp b.lo)
  let l := replyAtD u v a b
  (b.lo.cp (k.cp l)).cp ((b.hi.put k).put l.lo)

theorem respondStep (u : Inside f) (X : Real M) : Step (respond f X) :=
  fun a b => respondD u (RV.const X) a b

theorem positionD (u : Inside f) (v : RV A x) (a : Num A p) :
    Num A (fun z => positionAt f (x z) (p z)) :=
  Num.iter (s:=fun z => respond f (x z)) (Num.const _) a
    (respondD u v.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem offer_in (u : Inside f) (X : Real M) : Inside (offerAt f X) :=
  let a := Num.norm (V.root M)
  graph_exists ((FnV.fixed u).call (a.cp (positionD u (RV.const X) a).lo))

theorem accept_in (u : Inside f) (X : Real M) : Inside (acceptAt f X) :=
  let a := Num.norm (V.root M)
  graph_exists (replyAtD u (RV.const X) a (positionD u (RV.const X) a))

theorem positionHist (u : Inside f) (X : Real M) (n : N M) :
    history (offerAt f X) (acceptAt f X) n = lo (positionAt f X n) := by
  apply hist_calc (c:=fun i => lo (positionAt f X i)) (offer_in u X) (accept_in u X)
  · exact graph_exists (positionD u (RV.const X) (Num.norm (V.root M))).lo
  · rw [positionAt,iter_zero _ (respondStep u _),lo_cp]
  intro i
  rw [positionAt,iter_succ _ (respondStep u _),respond,lo_cp]
  rfl

theorem positionWord (u : Inside f) (X : Real M) (n : N M) :
    IU823FO.word (offerAt f X) (acceptAt f X) n = hi (positionAt f X n) := by
  apply word_calc (c:=fun i => hi (positionAt f X i)) (offer_in u X) (accept_in u X)
  · exact graph_exists (positionD u (RV.const X) (Num.norm (V.root M))).hi
  · rw [positionAt,iter_zero _ (respondStep u _),hi_cp]
  intro i
  rw [positionAt,iter_succ _ (respondStep u _),respond,hi_cp]
  rfl

end Inverse
