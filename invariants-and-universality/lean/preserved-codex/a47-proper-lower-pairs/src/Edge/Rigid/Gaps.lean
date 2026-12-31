import Edge.Rigid.Offset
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

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

theorem get_located (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (u : x < d) (r : rankAt m R = Letter.pack d P x) :
    rankAt k R = P ∧ Located k m d x (draws R) := by
  obtain ⟨v,b,z⟩ := slice_rank (expand_inside (letters M) R) (expand_range _ R) l w
  obtain ⟨e,f⟩ := pack_inj b u (z.symm.trans ((draws_num _ _).trans r))
  exact ⟨(draws_num _ _).symm.trans e,f ▸ z⟩

namespace Task
variable (T : Task M)

def occupied (r s m x y : N M) :=
  ∃ R Z, rankAt m R = x ∧ rankAt m Z = y ∧ T.kept r s R Z

def gap (r s m x y : N M) :=
  if T.occupied r s m x y then 0 else (1 : N M)

def holes (r s m d P Q x y : N M) := T.gap r s m (Letter.pack d P x) (Letter.pack d Q y)

def neg (r s m d P x i : N M) :=
  invAt T.prime (T.value .label r s m (Letter.pack d P x) i)

theorem gap_matrix (r s m : N M) : Matrix (T.gap r s m) := by
  intro Γ A X Y x y
  apply Num.cond _ (Num.const _) (Num.const _)
  apply D.exR
  apply D.exR
  let R := (RV.view (V.last A)).up
  let Z := RV.view (V.last A.up)
  exact ((Directed.Product.partD R (Num.const _)).eq x.up.up).and
    (((Directed.Product.partD Z (Num.const _)).eq y.up.up).and
      (T.keptD r (Num.const _) R Z))

theorem holes_mat (r s m d P Q : N M) : Matrix (T.holes r s m d P Q) :=
  fun x y => T.gap_matrix r s m (packD _ (Num.const P) x) (packD _ (Num.const Q) y)

theorem neg_mat (r s m d P : N M) : Matrix (T.neg r s m d P) :=
  fun x i => invAtD _ (T.values .label r s m (packD _ (Num.const _) x) i)

theorem gap_zero {x y r s m : N M} (a : T.gap r s m x y = 0) :
    T.occupied r s m x y := by
  apply Classical.byContradiction
  intro b
  rw [gap,ite_eq_right b] at a
  exact nlt (.inl a) (next 0)

theorem correct (l : k ≤ m) (w : volume (letters M) m = volume (letters M) k*d)
    (u : T.n ≤ k) (e : s ≤ m) (v : accommodates (letters M) m s) (r : N M) (R Z : Real M) :
    Fault (channel T.B T.n T.t T.i T.j k m d (rankAt k R) (rankAt k Z))
      (child d (T.value .left r s m) (rankAt k Z))
      (child d (T.value .right r s m) (T.key .right k R Z))
      (T.neg r s m d (rankAt k R)) d r T.prime (T.holes r s m d (rankAt k R) (rankAt k Z)) := by
  intro x y a b h i p
  obtain ⟨R',Z',f,g,z,o,Y,U,V,c⟩ := T.gap_zero h
  obtain ⟨f',f₁⟩ := get_located l w a f
  obtain ⟨g',g₁⟩ := get_located l w b g
  have h₀ := channel_on_cell l w u o T.j a b f₁ g₁
  have h₁ := numeral_same (letters M) (tail_in (expand_inside _ _) (expand_inside _ _) _ _ _)
    (tail_in (expand_inside _ _) (expand_inside _ _) _ _ _) (tail_same T.B T.i T.j f' g')
  change T.key .right m R' Z' = Letter.pack d _ _ at h₀
  unfold draws at h₀
  rw [f',g',h₁] at h₀
  have y₀ := on_good e v z c p
  rw [f,g,h₀] at y₀
  exact y₀
end Task
end Edge.Rigid
