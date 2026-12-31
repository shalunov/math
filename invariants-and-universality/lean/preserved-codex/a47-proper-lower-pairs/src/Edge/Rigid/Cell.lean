import Edge.Rigid.Tree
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
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

variable {R' Z' : Real M}

def rankAt (k : N M) (R : Real M) := Directed.Product.part R (volume (letters M) k)

def draws (R : Real M) := Directed.Product.expand (letters M) R

theorem draws_num (R : Real M) (k : N M) : numeral (letters M) (draws R) k = rankAt k R :=
  expand_numeral _ _ _

theorem draws_same (e : rankAt k R = rankAt k R') : SamePrefix k (draws R) (draws R') :=
  numeral_prefix ((draws_num R k).trans (e.trans (draws_num R' k).symm))

theorem rank_bound (k : N M) (R : Real M) : rankAt k R < volume (letters M) k :=
  part_range R (volume_pos _ _)

theorem miss_cell (l : n ≤ k) (p : rankAt k R = rankAt k R') (q : rankAt k Z = rankAt k Z')
    (z : mismatch B n t i (draws R) (draws Z)) : mismatch B n t i (draws R') (draws Z') := by
  let g := letters M
  have p₀ := shorter (draws_same p) l
  have q₀ := shorter (draws_same q) l
  have a := expand_inside g R
  have b := expand_inside g R'
  have s : SamePrefix n (turn g (draws R) i (draws Z)) (turn g (draws R') i (draws Z')) :=
    fun _ t => (turn_step a b g i (shorter p₀ (.inr t)) _ _).mpr (q₀ _ t)
  have v := past_same a (turn_inside a (expand_inside g Z) _ i)
    b (turn_inside b (expand_inside g Z') _ i) p₀ s
  exact fun y => z ((congrArg (fun r => Directed.Product.answer g.project B r n) v).trans y)

theorem tail_same (B : Real M) (i j : N M) (p : rankAt k R = rankAt k R')
    (q : rankAt k Z = rankAt k Z') :
    SamePrefix k (tailAt B i j (draws R) (draws Z)) (tailAt B i j (draws R') (draws Z')) := by
  intro x l
  have u := draws_same p
  have v := draws_same q
  have g := display_same B (expand_inside _ R) (expand_inside _ Z)
    (expand_inside _ R') (expand_inside _ Z') (shorter u (.inr l)) (shorter v (.inr l)) i j
  unfold draws at u v ⊢
  rw [display_eq,display_eq,g,u _ l,v _ l]

theorem cell_member (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (z : x < d) (R : Real M) :
    ∃ R', rankAt k R' = rankAt k R ∧ Located k m d x (draws R') := by
  let g := letters M
  have a : Letter.pack d (rankAt k R) x < volume g m := by
    rw [w]
    exact packed (rank_bound _ _) z
  obtain ⟨Y,b⟩ := part_onto a
  obtain ⟨s,t,r⟩ := slice_rank (expand_inside g Y) (expand_range g Y) l w
  have e : numeral g (draws Y) m = Letter.pack d (rankAt k R) x := (draws_num Y m).trans b
  obtain ⟨p,q⟩ := pack_inj t z (r.symm.trans e)
  exact ⟨Y,(draws_num _ _).symm.trans p,q ▸ r⟩

theorem tail_member (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (B R Z : Real M) (i j : N M) :
    ∃ z, z < d ∧ Located k m d z (tailAt B i j (draws R) (draws Z)) :=
  slice_rank (tail_in (expand_inside _ _) (expand_inside _ _) _ _ _)
    (tail_range (expand_range _ _) (expand_range _ _) _ _ _) l w

end Edge.Rigid
