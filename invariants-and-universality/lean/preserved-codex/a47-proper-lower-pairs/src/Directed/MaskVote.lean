import Directed.MaskRays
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

open RR.Internal.Listing.Path
def thirdLoss (m : N M) := plus (ev m) m

theorem loss_bound (a : 0 < m) :
    thirdLoss m < five m ∧ plus (thirdLoss m) (five m) ≤ eight m := by
  have h : m < ev m := by
    have p := strictR m a
    rwa [p0] at p
  constructor
  · have u := strictR (ev m) h
    exact tll u (leP _ m)
  change plus (plus (ev m) m) (plus (ev (ev m)) m) ≤ plus (ev (ev m)) (ev (ev m))
  rw [comm (ev (ev m)) m,←add_assoc,add_assoc (ev m) m m]
  exact refl _

theorem reliable (a : 0 < m) (d : Region M D)
    (f : Few D (west M).act m) (u : D X) (v : D Y)
    {Z : N M → Prop} {P : Prop} (t : LocalPred M Z)
    (p : ∀ s, s < eight m → s ≠ e → D ((west M).act s X) →
      D ((west M).act s Y) → (Z s ↔ P)) :
    five m ≤ tally Z (eight m) ↔ P := by
  let A₀ := misses D (west M).act X
  let A₁ := misses D (west M).act Y
  let C := fun j => j = e
  let U := fun j => A₀ j ∨ C j
  have k (x) : LocalPred M (misses D (west M).act x) :=
    fun i => (d ((west M).actD i (RV.const x))).neg
  have c : LocalPred M C := fun i => i.eq (Num.const e)
  have l : LocalPred M U := fun i => (k X i).or (c i)
  have y : tally C (eight m) ≤ m :=
    ll ((tally_card c _).subset (Card.one (P:=C) (a:=e) fun _ => Iff.rfl) fun _ h => h.1)
      (Sle.mpr a)
  have h : plus (tally U (eight m)) (tally A₁ (eight m)) ≤ thirdLoss m :=
    sum_mono (ll (tally_union (k X) c l (fun _ _ z => z)) (sum_mono (f _ u) y)) (f _ v)
  apply tally_reliable l (k Y) t _ (llt h (loss_bound a).1)
    (ll (monoL _ h) (loss_bound a).2)
  intro j w b q
  exact p j w (fun z => b (.inr z)) (not_not.mp fun z => b (.inl z)) (not_not.mp q)

end MaskRead

end Directed
