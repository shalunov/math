import Edge.Rigid.Density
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

open Directed
variable {h c₀ : N M}

def addressAt (A : Real M) (h c x : N M) := Letter.pack c (Cubical.rank A h) x

theorem address_strip (A : Real M) (h c : N M) : Strip c (pow h*c) (addressAt A h c) :=
  strip (Cubical.rank_bound A h) c

theorem address_agree (a : NonDyadic R) (w : volume (letters M) m = pow h*d)
    (b : x < d) (e : rankAt m R = addressAt X h d x) : Agree X R h := by
  have t := blockAgree a w b e
  apply agreeCyl
  rw [←Cubical.rank_inj t]
  exact own _ _

theorem rank_strip (X : Real M) (w : volume (letters M) m = pow h*d) :
    Strip d (volume (letters M) m) (addressAt X h d) :=
  w.symm ▸ address_strip _ _ _

theorem drop_pow (h b x y : N M) (a : pow (plus b (ev h)) * x ≤ 4*((pow h*y)*(pow h*y))) :
    pow b * x ≤ 4*(y*y) := by
  rw [show pow (plus b (ev h)) = pow (ev h)*pow b by
    rw [←mul_eq,power_left];exact stretch_assoc 1 b _,evpow] at a
  apply cancel_factor (pow_pos h)
  apply cancel_factor (pow_pos h)
  exact ll (.inl (by grind only)) (ll a (.inl (by grind only)))

namespace Task
variable (T : Task M)

def failure (X : Real M) (h r s : N M) (Y : Real M) :=
  ¬(NonDyadic (fstTape Y) ∧ NonDyadic (sndTape Y)) ∨
    (Agree X Y (ev h) ∧ ¬ T.kept r s (fstTape Y) (sndTape Y))

theorem dense (ad : AD M) (p : ¬AE (fun X => ¬T.event X)) (b : N M) :
    ∃ X h, ∀ r, ∃ s, Thin (T.failure X h r s) (plus b (ev h)) := by
  obtain ⟨X,h,e⟩ := even_dense ad T.eventR p (S (S b))
  refine ⟨X,h,fun r => ?_⟩
  rw [sp,sp] at e
  obtain ⟨s,z⟩ := T.sustained ad r (S (S (plus b (ev h))))
  refine ⟨s,(((both_nd ad) _).either (e.either z)).sub ?_⟩
  rintro Y (t|⟨u,v⟩)
  · exact .inl t
  by_cases a : T.event Y
  · exact .inr (.inr fun w => v (w a))
  exact .inr (.inl ⟨u,a⟩)

theorem tiny (p : Thin (T.failure X h r s) (plus n (ev h)))
    (w : volume (letters M) m = pow h*d) :
    pow n * totalMat d d (T.holes r s m d (Cubical.rank (fstTape X) h)
      (Cubical.rank (sndTape X) h)) ≤ 4*(d*d) := by
  let u := Cubical.rank (fstTape X) h
  let v := Cubical.rank (sndTape X) h
  apply drop_pow
  rw [←w]
  apply pair_price_count (volume_pos _ _) (rank_strip (fstTape X) w) (rank_strip (sndTape X) w)
    (T.holes_mat r s m d u v) _ p
  · intro x y a b g Y e f
    by_cases t : NonDyadic (fstTape Y) ∧ NonDyadic (sndTape Y)
    · right
      have z := Energy.join_agree (address_agree t.1 w a e) (address_agree t.2 w b f)
      rw [reassemble,reassemble] at z
      refine ⟨z,fun h₀ => ?_⟩
      have b₀ : T.occupied r s m (Letter.pack d u x) (Letter.pack d v y) :=
        ⟨_,_,e,f,h₀⟩
      rw [holes,gap,ite_eq_left b₀] at g
      exact ir _ g
    exact .inl t
  intro x y
  unfold holes gap
  split
  · exact zle _
  exact refl _
end Task
end Edge.Rigid
