import Edge.Rigid.Forced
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

namespace Task
variable (T : Task M)

theorem trial_small (h : clean T.e T.P T.α T.k Y) (a : T.k ≤ S n) (s : N M) :
    Thin (fun X => ¬ NonDyadic X ∨ LeastPredecessor.Internal.trial T.e T.P Y (T.α (S n)) s X) n := by
  have b := ((random_ae (blank M)).mono (fun _ g => random_nondyadic g)) (S n)
  exact b.either (clopen_thin (trialR _ _ _ _ _) (trialL _ _ _ _ _)
    ((total _ _).resolve_right (h (S n) a s)))

theorem group_trial {x' : N M} (l : s ≤ m) (b : accommodates (letters M) m s)
    (h : 0 < T.group r s m d P Q i x) (p : 0 < T.group r s m d P Q i x')
    {U₀ V₀ : Real M} (t : rankAt m R = Letter.pack d P x) (a : NonDyadic R)
    (u : T.scopedAt r s R Z Y U₀ V₀)
    (z : rankAt m X = Letter.pack d P x') (v : NonDyadic X) :
    writes T.e (join T.P X) s r Y := by
  obtain ⟨c,R',Z',Y',U',V',w,g,q⟩ := T.represented p
  have e := (cohort_read h).1
  have j : SamePrefix r (T.value .label r s m (rankAt m R'))
      (T.value .label r s m (rankAt m R)) := by
    rw [w,t]
    intro p j
    exact invAt_inj (T.bounded _ _ _ _ _ _) (T.bounded _ _ _ _ _ _)
      ((c p j).symm.trans (e p j))
  have y := label_agrees l b g q a u j
  have f := LeastPredecessor.Internal.weave (same T.P s) (sameBits g v b (w.trans z.symm))
  have y₀ := q.2.1.localize f
  have y₁ : writes T.e (join T.P X) s r Y' :=
    fun j t => y₀ j (IU823FO.trans t (ltS.mpr (cpL _ _)))
  exact y₁.change y

theorem impossible (l : s ≤ m) (b : accommodates (letters M) m s)
    (w : volume (letters M) m = volume (letters M) k*d) (u : P < volume (letters M) k)
    (p : 4*volume (letters M) k ≤ pow n) (h : T.k ≤ S n)
    (a : d < 2*sigma d (T.group (T.α (S n)) s m d P Q i)) : False := by
  let r := T.α (S n)
  obtain ⟨x,_,g⟩ := T.one_member a
  obtain ⟨_,R,Z,Y,U,V,t,b₀,y⟩ := T.represented g
  have z := T.trial_small y.1.2.1 h s
  have e : Strip d (volume (letters M) m) (Letter.pack d P) := w.symm ▸ strip u d
  have f := count_price (volume_pos _ _) e (T.group_in r s m d P Q i)
    (cohort_bound _ _ _ _ _) z (by
      intro x' _ q X z'
      by_cases v : NonDyadic X
      · exact .inr (T.group_trial l b g q t b₀ y z' v)
      exact .inl v)
  rw [w] at f
  have c := ll (mul_rle p _) f
  apply nlt _ a
  apply cancel_factor (volume_pos (letters M) k)
  apply cancel_factor (Directed.PrefixGap.two_pos _)
  exact ll (.inl (by grind only)) (ll c (.inl (by grind only)))
end Task
end Edge.Rigid
