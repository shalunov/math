import MartinLR.Transfer.AddressBound
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}

def encodeRule (n : N M) (f : Fn M) := cp n (tab (S n) f)
def decodeRule (w i : N M) := look (hi w) (if i<lo w then i else lo w)

theorem encodePC {F : N M → Fn M} (n : Computes o a) (v : Test.PC2 o F) :
    Computes o (fun i => encodeRule (a i) (F i)) :=
  n.pair (Computes.tab (r:=F) n.succ v)

theorem decodeRulePC (n : Computes o a) : Test.PC2 o (fun i => decodeRule (a i)) :=
  let b := n.ap ident.left
  b.right.look ((Check.lt ident.right b.left).choose ident.right b.left)

theorem read_rule (h : Inside f) (g : ∀ i, n≤i → f i=f n) :
    decodeRule (encodeRule n f)=f := by
  funext i
  simp only [decodeRule,encodeRule,lo_cp,hi_cp]
  rcases total n i with t|t
  · rw [ite_eq_right (nlt t),look_tab h (IU823FO.next _),g _ t]
  rw [ite_eq_left t,look_tab h (IU823FO.trans t (IU823FO.next _))]

theorem array_late (t : Mesh.count n h≤i) :
    array n h i=array n h (Mesh.count n h) := by
  have v : Register.Fits n h i=Register.Fits n h (Mesh.count n h) := by
    funext d
    have u := Mesh.size n (sample d) h
    exact propext (iff_of_false (fun p => nlt t (p.2 ▸ u)) (fun p => ne_of_lt u p.2))
  rw [array,array,Register.word,Register.word,v]

theorem rule_eq (a : Inside g) (k c q l z s i u : N M) (T : Real M) :
    decodeRule (encodeRule (cards J O g k c q l z s i) (function J O g k c q l z s i u T))=
      function J O g k c q l z s i u T := by
  apply read_rule (functionIn J O a _ _ _ _ _ _ _ _ _)
  intro r t
  rw [function,function,Register.put,Register.put,cards,sizeAt,array_late (n:=span J O.width k) (h:=tally (slice J g k c q l z s i) (span J O.width k)) t]

def details (q r h j i u v y : N M) := cp q (cp r (cp h (cp j (cp i (cp u (cp v y))))))
def record (U P n d θ a w : N M) := cp U (cp P (cp n (cp d (cp θ (cp a w)))))
def region (z : N M) := decode (lo z)
def earlierRows (z : N M) := decode (lo (hi z))
def width (z : N M) := lo (hi (hi z))
def factor (z : N M) := lo (hi (hi (hi z)))
def threshold (z : N M) := lo (hi (hi (hi (hi z))))
def rule (z : N M) := decodeRule (lo (hi (hi (hi (hi (hi z))))))
def info (z : N M) := hi (hi (hi (hi (hi (hi z)))))
def sampled (w : N M) := lo (hi (hi (hi (hi (hi w)))))
def prevLen (w : N M) := lo (hi (hi (hi (hi (hi (hi w))))))
def nextLen (w : N M) := hi (hi (hi (hi (hi (hi (hi w))))))

def data (k c x t j l z s i r : N M) (T : Real M) :=
  let q := lo x
  let a := branch J k c x t
  let u := pick J O k c q l z s i r T
  let m := L J O k c q l z
  record (mask (ceiling J k) (slice J a k c q l z s i))
    (mask (ceiling J k) (priorArea J a k c q l z s i))
    (span J O.width k) (Rates.invDelta (plan c q).s)
    (choice J O a k c q l z s i u T)
    (encodeRule (cards J O a k c q l z s i) (function J O a k c q l z s i u T))
    (details q (Walk.exponent c) (Walk.height c) j i u (m (midAt s i)) (m (midAt s (S i))))

end Slots
end Book
end Visits
end MartinLR.Transfer
