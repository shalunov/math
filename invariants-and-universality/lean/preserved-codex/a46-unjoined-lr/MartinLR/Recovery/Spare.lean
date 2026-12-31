import MartinLR.Recovery.Weighted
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

def liftIndex (k : N M) (h : Real M) (i : N M) :=
  address (depth k) (insert h (point (list (depth k)) i))

def spare (k i : N M) :=
  FirstJump.Coding.Internal.slot k
    (readWord (evenPart (point (list (depth k)) i)) k k)

theorem liftD (k : N M) (h : Real M) (i : Num A I) :
    Num A (fun z => liftIndex k h (I z)) :=
  addressD (Num.const _) (insertD (RV.const _) (pointD _ i))

theorem spareD (k : N M) (i : Num A I) : Num A (fun z => spare k (I z)) :=
  FirstJump.Coding.Internal.slotD (Num.const _)
    (FirstJump.Coding.Internal.wordD (evenD (pointD _ i)) (Num.const _) (Num.const _))

theorem lift_bucket (k : N M) (h : Real M) (i : N M) :
    bucket k (liftIndex k h i) = address k h := bucket_eq _ _ _ _

theorem addr_lt (k : N M) (x : Real M) : address k x < pow k :=
  (FirstJump.Coding.Internal.slot_spec (show Level k (Cyl x k) from ⟨_,rfl⟩)).1

theorem addr_agree (w : address k x = address k y) : Agree x y k := by
  have p (x : Real M) : word k (address k x) = Cyl x k :=
    (FirstJump.Coding.Internal.slot_spec (show Level k (Cyl x k) from ⟨_,rfl⟩)).2
  exact Triangle.same_code ((p x).symm.trans ((congrArg (word k) w).trans (p y)))

theorem spare_spec (k i : N M) : spare k i < pow k ∧
    word k (spare k i) = readWord (evenPart (point (list (depth k)) i)) k k := by
  apply FirstJump.Coding.Internal.slot_spec
  rw [word_eq]
  exact ⟨_,rfl⟩

theorem lift_inj {h : Real M} (u : i < pow (depth k)) (v : j < pow (depth k))
    (e : liftIndex k h i = liftIndex k h j) (t : spare k i = spare k j) : i = j := by
  obtain ⟨a,b⟩ := split_agree (addr_agree e)
  have w := (split_agree a).1
  unfold insert at w b
  rw [even_join,even_join,even_join,even_join] at w
  rw [odd_join,odd_join] at b
  have eq := (spare_spec k i).2.symm.trans
    ((congrArg (word k) t).trans (spare_spec k j).2)
  have q := inter_agree (prefix_eq w eq) b
  simp only [join_parts] at q
  exact (address_point u).symm.trans ((address_eq q).trans (address_point v))
end MartinLR.Recovery.Hidden
