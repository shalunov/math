import Edge.Rigid.Radix
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}

abbrev alphabet (M : Model.{u}) := letters M

def Located (k m d r : N M) (f : Fn M) :=
  numeral (letters M) f m = Letter.pack d (numeral (letters M) f k) r

def tailAt (B : Real M) (i j : N M) (u v : Fn M) :=
  Directed.Product.conditional (letters M) B v i j u

def mismatch (B : Real M) (n t i : N M) (u v : Fn M) :=
  Directed.Product.answer (letters M).project B (Directed.past u (turn (letters M) u i v) n) n ≠ t

def Trace (B : Real M) (n t i j k m d P Q x y z : N M) (R Z : Real M) :=
  let u := Directed.Product.expand (letters M) R
  let v := Directed.Product.expand (letters M) Z
  mismatch B n t i u v ∧
  numeral (letters M) u k = P ∧ numeral (letters M) v k = Q ∧
  Located k m d x u ∧ Located k m d y v ∧ Located k m d z (tailAt B i j u v)

def Aligned (B : Real M) (n t i j k m d P Q : N M) (T : N M → N M → N M) :=
  ∀ x y, x < d → y < d → T x y < d ∧ ∃ R Z, Trace B n t i j k m d P Q x y (T x y) R Z

theorem tail_in (a : Inside u) (b : Inside v) (B : Real M) (i j : N M) :
    Inside (tailAt B i j u v) :=
  turn_inside a (translated_in _ B a (turn_inside a b _ i)) _ j

theorem tail_range (a : Range (letters M) u) (b : Range (letters M) v) (B : Real M) (i j : N M) :
    Range (letters M) (tailAt B i j u v) :=
  fun k => turn_bound _ _ _ _ _ (translate_range B a
    (x₀:=turn (letters M) u i v) (fun k => turn_bound _ _ _ _ _ (b k)) k)

theorem inactive (a : Inside u) (b : Inside v) (h : mismatch B n t i u v) :
    Directed.ask (triple (letters M).project B u (turn (letters M) u i v)) n ≠ t := by
  unfold mismatch at h
  rwa [answer_ask (letters M).projectPC a (turn_inside a b _ i) B (refl _)] at h

theorem peel_rank {g : Arithmetic M} (a : Inside f) (p : Range g f) (l : k < m)
    (w : volume g m = volume g (S k)*d) (z : r < g.size k*d)
    (h : numeral g f m = Letter.pack (g.size k*d) (numeral g f k) r) :
    ∃ s, s < d ∧ r = Letter.pack d (f k) s ∧
      numeral g f m = Letter.pack d (numeral g f (S k)) s := by
  obtain ⟨s,v,t⟩ := slice_rank a p (Sle.mpr l) w
  refine ⟨s,v,?_,t⟩
  have x := h.symm.trans t
  rw [numeral_step g a] at x
  change Letter.pack _ _ _ = Letter.pack d (Letter.pack (g.size k) (numeral g f k) (f k)) s at x
  rw [reassoc] at x
  exact (pack_inj z (packed (p k) v) x).2

theorem peel (a : Inside f) (p : Range (letters M) f) (l : k < m)
    (w : volume (letters M) m = volume (letters M) (S k)*d)
    (x' : x < (letters M).size k) (r' : r < d)
    (h : Located k m ((letters M).size k*d) (Letter.pack d x r) f) :
    f k = x ∧ Located (S k) m d r f := by
  obtain ⟨s,b,c,v⟩ := peel_rank a p l w (packed x' r') h
  obtain ⟨t,g⟩ := pack_inj r' b c
  exact ⟨t.symm,g.symm ▸ v⟩

theorem display_eq (B : Real M) (u v : Fn M) (i j k : N M) :
    tailAt B i j u v k =
      display B u (turn (letters M) u i v) i j k (u k) (v k) := rfl

end Edge.Rigid
