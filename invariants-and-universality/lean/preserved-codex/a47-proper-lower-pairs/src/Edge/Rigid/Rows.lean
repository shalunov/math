import Edge.Rigid.Alternating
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

open Alt
variable {op : N M → N M → N M}

theorem packD (n : N M) (a : Num A p) (b : Num A p') :
    Num A (fun z => Letter.pack n (p z) (p' z)) :=
  (timesD a (Num.const n)).add b

theorem split_cross (p : i < n) (v : j < n) (x y : N M) :
    crossOp q n op (Letter.pack n x i) (Letter.pack n y j) =
      Letter.pack n (cyc q x y) (op i j) := by
  rw [crossOp,(split_pack p x).1,(split_pack p x).2,(split_pack v y).1,(split_pack v y).2]

theorem cross_zero (a : Prime q) (b : PrimeRow.six M < q) (v : 1 < n)
    (p : Prime r) (h : r ≠ q)
    (c : Character (times r (order n)) q (crossOp r (order n) (mul n)) f)
    (m : i < times r (order n)) : f i = 0 := by
  obtain ⟨y,u,_,e⟩ := units v
  have z := llt (zle _) p.1
  obtain ⟨X,Y⟩ := unpack_bound (order_pos v) m
  let s := order n
  let g := fun j => f (Letter.pack s j y)
  have G : Inside g := graph_exists ((FnV.fixed c.inside).call
    (packD s (Num.norm (V.root M)) (Num.const _)))
  have gx : f (Letter.pack s (block s i) y) = 0 := by
    apply distinct_cyclic a p h G (fun _ t => c.bound (packed t u)) _ X
    intro j k l t
    have d := c.add (packed l u) (packed t u)
    rw [split_cross u u,(e _ u).1] at d
    exact d
  let w := fun j => f (Letter.pack s 0 j)
  have W : Character s q (mul n) w := by
    refine ⟨graph_exists ((FnV.fixed c.inside).call
      (packD s (Num.const _) (Num.norm (V.root M)))),fun t => c.bound (packed z t),?_⟩
    intro j k l t
    have d := c.add (packed z l) (packed z t)
    rw [split_cross l t,cyc_zero z] at d
    exact d
  have wy := alternating_zero a b v W Y
  have k := c.add (packed X u) (packed z Y)
  rw [split_cross u Y,cyc_zero X,(e _ Y).1,
    show Letter.pack s (block s i) (Letter.offset s i) = i from (split_spec (order_pos v) i).2,
    gx,show f (Letter.pack s 0 (Letter.offset s i)) = 0 from wy,cyc_zero (llt (zle _) a.1)] at k
  exact k

theorem cross_assoc (v : 1 < n) (a : x < times r (order n))
    (b : y < times r (order n)) (c : z < times r (order n)) :
    let op := crossOp r (order n) (mul n)
    op (op x y) z = op x (op y z) := by
  obtain ⟨p,h⟩ := unpack_bound (order_pos v) a
  obtain ⟨l,m⟩ := unpack_bound (order_pos v) b
  obtain ⟨u,w⟩ := unpack_bound (order_pos v) c
  have f := (mul_spec v h m).1
  have g := (mul_spec v m w).1
  dsimp only [crossOp]
  rw [(split_pack f _).1,(split_pack f _).2,(split_pack g _).1,(split_pack g _).2,
    cyc_assoc p l u,mul_assoc v h m w]

structure Row (n q : N M) (op : N M → N M → N M) : Prop where
  pos : 0 < n
  latin : Latin n op
  assoc : ∀ {x y z}, x < n → y < n → z < n → op (op x y) z = op x (op y z)
  rigid : ∀ {f : Fn M}, Character n q op f → ∀ {i}, i < n → f i = 0

theorem minus_row (q₀ : N M) (v : 1 < n) : Row (order n) (sequence q₀) (mul n) :=
  ⟨order_pos v,mul_latin v,mul_assoc v,
    fun {_} c {_} l => alternating_zero (seq_prime _) (seq_gt _) v c l⟩

theorem plus_row (q₀ : N M) (h : r ≠ q₀) :
    Row (times (sequence r) (Tower.width r)) (sequence q₀)
      (crossOp (sequence r) (Tower.width r) (mul (IU823FO.pred (sequence r)))) :=
  ⟨tll (llt (zle _) (seq_prime _).1) (grow (Tower.width_pos _) _),
    cross_latin _ (Tower.width_pos _) (mul_latin (Tower.smaller _)),
    cross_assoc (Tower.smaller _),
    fun {_} c {_} l => cross_zero (seq_prime _) (seq_gt _) (Tower.smaller _) (seq_prime _)
      (fun t => h (sequence_injective t)) c l⟩

end Edge.Rigid
