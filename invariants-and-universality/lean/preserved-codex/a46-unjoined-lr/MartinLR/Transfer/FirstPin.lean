import MartinLR.Transfer.Script

/-! Freeze the row of scheduling bits, then refresh a disjoint
array. This realizes the backwards averaging step on the graph itself. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}
open Mesh
variable {G : Real M → N M} {d θ μ s s' t' : N M} {L L' : Real M → Real M → Prop}
  {c : Coins r} {D E : Γ → N M}
variable {B B' R' O : Real M}
open BitOrder

namespace Sequence
variable {scale : Fn M} {V : N M → Move M} {J : Real M → N M → Move M}
open Move

def first (i : N M) := lo i=0
def pin (R X : Real M) := fill first R X
theorem firstD : LocalPred M (first (M:=M)) := fun i => i.lo.eq (Num.const _)

theorem pin_zero (R X : Real M) : lane 0 (pin R X)=lane 0 R := by
  apply Real.by_bit
  intro i
  rw [lane_bit,lane_bit,pin,fill_bit firstD,ite_eq_left (show first (cp (0:N M) i) from lo_cp _ _)]

theorem permute (K : Real M) (d : LocalPred M U) (u : ¬(U 0 ∧ 0<l)) (R B X : Real M) :
    pin R (replace K U l B X)=replace K U l B (pin R X) := by
  apply Real.by_bit
  intro i
  rw [pin,pin,fill_bit firstD,replace_bit K d,replace_bit K d,fill_bit firstD]
  by_cases t : first i
  · have w : ¬(U (lo i) ∧ lo i<l) := by rw [show lo i=0 from t]; exact u
    simp only [ite_eq_right w]
  simp only [ite_eq_right t]

def Pinned (K : Real M) (scale : Fn M) (V : N M → Move M) (R : Real M)
    (n : N M) (X Y : Real M) := Front K scale V n (pin R X) (pin R Y)

theorem frontD (r : RelD (Front K scale V)) (R : Real M) :
    RelD (Pinned K scale V R) :=
  fun i x y => r i (fillD firstD (RV.const _) x) (fillD firstD (RV.const _) y)

def Capacity (V : N M → Move M) (scale : Fn M) (n : N M) :=
  ∀ q, tally (fun i => (V i).group=q ∧ (V i).active) n ≤
    Rates.samples (scale q)*Rates.countTrials (scale q)

structure FiniteData (K : Real M) (scale : Fn M) (V : N M → Move M) (n b : N M) : Prop where
  sound : Sound K scale V
  order : Ordered V
  action : LocalPred M (fun i => (V i).active)
  group : Inside (fun i => (V i).group)
  formula : RelD (Front K scale V)
  width : ∀ i, i<n → (V i).active → (V i).span≤b
  count : Capacity V scale n

theorem conditional (v : Full K) (h : k≤c.width) (r : cp m (m+k)≤c.width)
    (w : Inside scale) (l : ∀ q, q+2≤4*scale q)
    (z : FiniteData K scale V n m) (R : Real M) :
    Estimate c k (Pinned K scale V R n) 1 2 := by
  apply Bill.schedule v h (frontD z.formula R) (fun _ => zero _ _ _ _)
    w z.group z.action l z.count
  · intro i _ d X Y p
    exact unused d p
  intro i y a
  have x := z.sound i a
  have b := z.width _ y a
  refine ⟨(V i).area,(V i).span,(V i).span,x.dom,ll (cpMono b (monoL _ b)) r,
    x.large,fun X Y e => ⟨_,(V i).threshold (pin R Y),(V i).sign=1,x.defined (pin R Y),?_⟩⟩
  intro T B p
  rw [Pinned,permute _ x.dom x.avoids,permute _ x.dom x.avoids]
  exact update v z.sound z.order a e p

def Section (K : Real M) (scale : Fn M) (J : Real M → N M → Move M)
    (n : N M) (X Y : Real M) := Front K scale (J Y) n X Y

theorem bound {P Q : Real M → Prop}
    (v : Full K) (r : FirstRow J) (w : Inside scale) (l : ∀ q, q+2≤4*scale q)
    (z : ∀ R, FiniteData K scale (J R) n m)
    (p : Region M P) (a : Local k P) (q : Region M Q) (b : Local k Q)
    (forced : ∀ X Y, Section K scale J n X Y → Q Y → P X) :
    IU821FO.size Q k*IU821FO.size Q k ≤ 2*(IU821FO.size P k*pow k) := by
  let u := k+cp m (m+k)
  let c : Coins (pow u) := ⟨u,Alphabet.listing M u,Alphabet.lists u⟩
  have h : k≤c.width := leP _ _
  have d : cp m (m+k)≤c.width := leQ _ _
  apply clopen _ h p a q b forced
  apply integrate (V:=fun R => Pinned K scale (J R) R n) h firstD
    (fun R => conditional v h d w l (z R) R)
  intro R X Y e
  change Section K scale J n (pin R X) (pin R Y)
  rw [Section,r _ _ (pin_zero R Y)]
  exact e

end Sequence
end Register
end MartinLR.Transfer
