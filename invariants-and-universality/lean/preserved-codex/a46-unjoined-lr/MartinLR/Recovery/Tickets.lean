import MartinLR.Recovery.Selector
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Listing.Lottery.Shift.Energy (tally_eq pointD)
open FirstJump.Internal.Shifted (pair_mass)

def Under (f : Fn M) (n p : N M) (z : Real M) :=
  address p (oddPart z) < f (address n (evenPart z))

theorem underR (a : Inside f) (n p : N M) : Region M (Under f n p) :=
  fun z => (addressD (Num.const _) (oddD z)).lt
    ((FnV.fixed a).call (addressD (Num.const _) (evenD z)))

theorem address_eq (u : Agree x y n) : address n x = address n y :=
  congrArg (FirstJump.Coding.Internal.slot n) (cyl_eq u)

theorem underL (f : Fn M) (l : n ≤ p) : Local (ev p) (Under f n p) := by
  intro x y h
  obtain ⟨e,b⟩ := split_agree h
  rw [Under,Under,address_eq (e.mono l),address_eq b]
  exact id

def rowEvent (f : Fn M) (n p : N M) (y x : Real M) :=
  address p y < f (address n x)

theorem rowR (a : Inside f) (n p : N M) (y : Real M) : Region M (rowEvent f n p y) :=
  fun x => (Num.const _).lt ((FnV.fixed a).call (addressD (Num.const _) x))

theorem rowL (f : Fn M) (n p : N M) (y : Real M) : Local n (rowEvent f n p y) := by
  intro x z e
  rw [rowEvent,rowEvent,address_eq e]
  exact id

def paid (f : Fn M) (n p i j : N M) :=
  ind (rowEvent f n p (point (list p) i)) (point (list n) j)

theorem paidD (a : Inside f) (n p : N M) : Matrix M (paid f n p) :=
  fun i j => Num.cond ((addressD (Num.const _) (pointD (list p) i)).lt
    ((FnV.fixed a).call (addressD (Num.const _) (pointD (list n) j))))
    (Num.const _) (Num.const _)

theorem column_bound (a : Inside f) (n p : N M) (u : j < pow n) :
    accum (fun i => paid f n p i j) (pow p) ≤ f j := by
  let G := fun i => rowEvent f n p (point (list p) i) (point (list n) j)
  have d : LocalPred M G := fun i => (addressD (Num.const _) (pointD (list p) i)).lt
    ((FnV.fixed a).call (Num.const _))
  change Listing.Lottery.sigma (pow p) (fun i => if G i then 1 else 0) ≤ _
  rw [tally_eq]
  apply (tally_card d _).subset (Listing.segment_card _)
  rintro i ⟨h,e⟩
  unfold G rowEvent at h
  rwa [address_point e,address_point u] at h

theorem entry_size (a : Inside f) (n k i : N M) :
    FirstJump.Internal.Shifted.rows true (Under f n (plus n k)) (plus n k)
      (point (list (plus n k)) i) =
      stretch (accum (paid f n (plus n k) i) (pow n)) k := by
  let p := plus n k
  let y := point (list p) i
  have e : part true (Under f n p) y = rowEvent f n p y := by
    funext x
    change Under f n p (join x y) = _
    rw [Under,odd_join,even_join]
    rfl
  have b : accum (paid f n p i) (pow n) = size (rowEvent f n p y) n :=
    ind_mass (list n) (rowR a n p y) (rowL f n p y)
  change size (part true (Under f n p) y) (plus n k) = stretch (accum (paid f n p i) _) k
  rw [e,size_scale (rowR a _ _ _) (rowL f _ _ _),b]
end MartinLR.Recovery.Hidden
