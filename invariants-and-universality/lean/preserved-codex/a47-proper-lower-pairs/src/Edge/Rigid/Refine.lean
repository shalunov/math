import Edge.Rigid.Trace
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

variable {u' v' : Fn M}

theorem display_same (B : Real M) (a : Inside u) (b : Inside v)
    (c : Inside u') (e : Inside v') (p : SamePrefix k u u') (w : SamePrefix k v v') (i j : N M) :
    display B u (turn (letters M) u i v) i j k =
      display B u' (turn (letters M) u' i v') i j k := by
  have l : SamePrefix k (turn (letters M) u i v) (turn (letters M) u' i v') :=
    fun _ t => (turn_step a c _ _ (shorter p (.inr t)) v v').mpr (w _ t)
  have f := past_same a (turn_inside a b _ i) c (turn_inside c e _ i) p l
  funext x y
  unfold display entry spinDigit
  rw [past_same a a c c p p,f]

theorem numeral_prefix {R' : Real M} {g : Arithmetic M}
    (p : numeral g (Directed.Product.expand g R) k = numeral g (Directed.Product.expand g R') k) :
    SamePrefix k (Directed.Product.expand g R) (Directed.Product.expand g R') :=
  numeral_inj (expand_inside g R) (expand_inside g R') (fun _ _ => expand_range _ _ _)
    (fun _ _ => expand_range _ _ _) p

theorem advance_trace {s : N M} {R' Z' : Real M} {r' : N M}
    (l : k < m) (w : volume (letters M) m = volume (letters M) (S k)*d)
    (x' : x < (letters M).size k) (y' : y < (letters M).size k) (a : r < d) (b : s < d)
    (z' : z < (letters M).size k*d)
    (c : Trace B n t i j k m ((letters M).size k*d) P Q (Letter.pack d x r) (Letter.pack d y s) z R Z)
    (h : Trace B n t i j k m ((letters M).size k*d) P Q 0 0 r' R' Z') :
    let u := Directed.Product.expand (letters M) R'
    let v := Directed.Product.expand (letters M) Z'
    z = Letter.pack d (display B u (turn (letters M) u i v) i j k x y) (Letter.offset d z) ∧
    Trace B n t i j (S k) m d (Letter.pack ((letters M).size k) P x)
      (Letter.pack ((letters M).size k) Q y) r s (Letter.offset d z) R Z := by
  let g := letters M
  let u := Directed.Product.expand g R
  let v := Directed.Product.expand g Z
  have U := expand_inside g R
  have V := expand_inside g Z
  have A := expand_range g R
  have D₀ := expand_range g Z
  obtain ⟨m₀,p,q,t₁,t₂,t₃⟩ := c
  obtain ⟨e,f⟩ := peel U A l w x' a t₁
  obtain ⟨e',f'⟩ := peel V D₀ l w y' b t₂
  obtain ⟨w₀,l₀,t₀,v₀⟩ := peel_rank (tail_in U V B i j) (tail_range A D₀ B i j) l w z' t₃
  have E : Letter.offset d z = w₀ := by rw [t₀,(split_pack l₀ _).2]
  have h₁ := numeral_prefix (p.trans h.2.1.symm)
  have h₂ := numeral_prefix (q.trans h.2.2.1.symm)
  rw [display_eq,display_same B U V (expand_inside _ _) (expand_inside _ _) h₁ h₂,e,e'] at t₀
  dsimp only
  rw [E]
  exact ⟨t₀,m₀,by rw [numeral_step _ U,p,e];rfl,
    by rw [numeral_step _ V,q,e'];rfl,f,f',v₀⟩

theorem Aligned.descend
    (l : k < m) (w : volume (letters M) m = volume (letters M) (S k)*d) (a : 0 < d)
    (c : Aligned B n t i j k m ((letters M).size k*d) P Q T) :
    ∃ u v : Fn M, Inside u ∧ Inside v ∧
      Directed.ask (triple (letters M).project B u v) n ≠ t ∧
      Refines ((letters M).size k) d T (display B u v i j k) ∧
      ∀ x y, x < (letters M).size k → y < (letters M).size k →
        Aligned B n t i j (S k) m d (Letter.pack ((letters M).size k) P x)
          (Letter.pack ((letters M).size k) Q y) (subMap d T x y) := by
  have b : 0 < (letters M).size k*d := tll ((letters M).pos k) (Directed.Product.grow a _)
  obtain ⟨_,R,Z,h⟩ := c 0 0 b b
  refine ⟨_,_,expand_inside _ R,turn_inside (expand_inside _ R) (expand_inside _ Z) _ i,
    inactive (expand_inside _ R) (expand_inside _ Z) h.1,?_,?_⟩
  · intro x y r s p q y' z'
    obtain ⟨g,R',Z',d'⟩ := c _ _ (packed p y') (packed q z')
    exact (advance_trace l w p q y' z' g d' h).1
  intro x y p q r s y' z'
  obtain ⟨g,R',Z',d'⟩ := c _ _ (packed p y') (packed q z')
  exact ⟨offI a _,R',Z',(advance_trace l w p q y' z' g d' h).2⟩

end Edge.Rigid
