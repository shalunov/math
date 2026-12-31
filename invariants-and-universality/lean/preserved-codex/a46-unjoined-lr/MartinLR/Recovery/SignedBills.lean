import MartinLR.Recovery.TicketMatch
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
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

def SignedBill (H : N M → Real M → N M → Fn M) (h : Real M) (d m k : N M)
    (z : Real M) :=
  address (plus (depth k) (width (strong H) d)) (oddPart z) <
    weights H d m (depth k) (address (depth k) (insert h (evenPart z)))

theorem signedBillD (a : GridDef H) (h : Real M) (d : Num A I)
    (m : Num A J) (k : Num A K) (z : RV A X) :
    D A (fun t => SignedBill H h (I t) (J t) (K t) (X t)) := by
  let w := ((FnV.fixed (strong_clock a).inside).call d).hi.lo
  exact (addressD ((depthD k).add w) (oddD z)).lt (weightD a d m (depthD k)
    (addressD (depthD k) (insertD (RV.const _) (evenD z))))

def DeltaBill (H : N M → Real M → N M → Fn M) (h : Real M) (d : N M) :=
  Recurrent (SignedBill H h d)

theorem deltaBillD (a : GridDef H) (h : Real M) : ChoiceDef M (DeltaBill H h) := by
  intro Γ A I X d z
  apply D.exN
  apply D.exN
  apply D.allN
  let m := (Num.norm (V.last A)).up.up
  let r := (Num.norm (V.last A.up)).up
  let k := Num.norm (V.last A.up.up)
  exact (r.le k).imp (signedBillD a h d.up.up.up m k z.up.up.up)

theorem deltaBill_price (ad : AD M) (a : GridDef H)
    (p : Controlled H d h) (e : S j ≤ d) : Thin (DeltaBill H h d) j := by
  let T := fun n z => ∀ k, n ≤ k → SignedBill H h d n k z
  have t : ChoiceDef M T := by
    intro Γ A I X n z
    apply D.allN
    let k := Num.norm (V.last A)
    exact (n.up.le k).imp (signedBillD a h (Num.const d) n.up k z.up)
  have v : nested T := fun u z b k l =>
    tll (b k (ll u l)) (weight_mono a _ _ _ u)
  have w (n : N M) : Thin (T n) (S j) := by
    obtain ⟨k,l,b⟩ := controlled_l1 a p n n
    have q := under_price (fiber_in (weights_in a d n (depth k)) k h) (leP ..)
      (ll (scale_order _ e) b)
    apply q.sub
    intro z u
    rw [Under,fiberWeights,lift_address]
    exact u k l
  apply (exhaustion ad t v w).sub
  rintro z ⟨m,r,g⟩
  exact ⟨plus m r,fun k b => tll (g k (ll (leQ ..) b)) (weight_mono a _ _ _ (leP ..))⟩

end MartinLR.Recovery.Hidden
